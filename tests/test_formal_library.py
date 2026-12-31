"""Machine-checked invariants of the public Fugue Lean library.

Three layers of checks:
1. Pure source checks (run in every environment): complete import closure in
   `Fugue.lean`, no `sorry`/`admit` keywords outside comments/strings, and no
   custom `axiom` declarations or local path leaks.
2. `lake build` succeeds (skipped when Lean is not installed).
3. `#print axioms` output over every public theorem matches the frozen snapshot
   and only uses `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_LIB_DIR = REPO_ROOT / "Fugue"
ROOT_MODULE = REPO_ROOT / "Fugue.lean"
AUDIT_SCRIPT = REPO_ROOT / "scripts" / "AxiomAudit.lean"
SNAPSHOT_FILE = REPO_ROOT / "tests" / "axiom-surface.txt"
EXPECTED_MODULE_COUNT = 183
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def _comment_mask(text: str) -> str:
    """Replace comments with spaces while preserving strings and line breaks."""
    out: list[str] = []
    n = len(text)
    i = 0
    depth = 0
    while i < n:
        if i + 1 < n and text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if i + 1 < n and text[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
            continue
        if depth == 0 and i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        else:
            out.append(" ")
        i += 1
    return "".join(out)


def _lean_files() -> dict[str, Path]:
    result: dict[str, Path] = {}
    for p in sorted(LEAN_LIB_DIR.rglob("*.lean")):
        mod = "Fugue." + p.relative_to(LEAN_LIB_DIR).as_posix()[:-5].replace("/", ".")
        result[mod] = p
    return result


def test_library_module_count_and_root_import_closure():
    mods = _lean_files()
    assert len(mods) == EXPECTED_MODULE_COUNT
    root_code = _comment_mask(ROOT_MODULE.read_text(encoding="utf-8"))
    root_imports = set(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", root_code, re.M))
    assert root_imports == set(mods), (
        f"root import closure mismatch: missing={sorted(set(mods) - root_imports)[:5]}, "
        f"extra={sorted(root_imports - set(mods))[:5]}"
    )


def test_no_admitted_proofs_or_custom_axioms_in_code():
    sorry_kw = "sor" + "ry"
    admit_kw = "adm" + "it"
    axiom_kw = "axi" + "om"
    for mod, path in _lean_files().items():
        raw = path.read_text(encoding="utf-8")
        code = _comment_mask(raw)
        assert not re.search(rf"(?<![\w`]){sorry_kw}\b", code), f"{mod}: admitted placeholder"
        assert not re.search(rf"(?<![\w`]){admit_kw}\b", code), f"{mod}: admitted placeholder"
        assert not re.search(rf"^\s*{axiom_kw}\s+", code, re.M), f"{mod}: custom axiom declaration"


def test_no_local_paths_or_private_governance_markers():
    local_path_re = re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:[\\/]|/Users/|/home/[a-z0-9]+/")
    governance_tokens = [
        "knowledge" + ".md",
        "registry" + ".yaml",
        "questions" + ".md",
        "Fugue" + "Lab",
        "Camino" + "Papers",
        "v0-" + "history",
    ]
    id_re = re.compile(r"\bFUG-\d{3}\b")
    for p in [ROOT_MODULE, AUDIT_SCRIPT, *sorted(LEAN_LIB_DIR.rglob("*.lean"))]:
        text = p.read_text(encoding="utf-8")
        assert not local_path_re.search(text), f"{p.name}: local path leak"
        assert not id_re.search(text), f"{p.name}: internal direction id leak"
        for tok in governance_tokens:
            assert tok not in text, f"{p.name}: governance token leak ({tok})"


def _lake_invocation() -> tuple[list[str], dict[str, str]] | None:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    exe_name = "lake.exe" if os.name == "nt" else "lake"
    tc_bin: Path | None = None
    tc_file = REPO_ROOT / "lean-toolchain"
    if tc_file.exists():
        toolchain = tc_file.read_text(encoding="utf-8").strip()
        env.setdefault("ELAN_TOOLCHAIN", toolchain)
        tc_dir_name = toolchain.replace("/", "--").replace(":", "---")
        candidate = Path.home() / ".elan" / "toolchains" / tc_dir_name / "bin"
        if candidate.is_dir():
            tc_bin = candidate
    extra = ([str(tc_bin)] if tc_bin is not None else []) + [str(elan_bin)]
    env["PATH"] = os.pathsep.join(extra + [env.get("PATH", "")])
    lake_bin: str | None = None
    if tc_bin is not None and (tc_bin / exe_name).exists():
        lake_bin = str(tc_bin / exe_name)
    if lake_bin is None:
        lake_bin = shutil.which("lake", path=env["PATH"])
    if lake_bin is None and (elan_bin / exe_name).exists():
        lake_bin = str(elan_bin / exe_name)
    if lake_bin is None:
        return None
    return [lake_bin], env


def _normalize(text: str) -> list[str]:
    joined: list[str] = []
    for ln in text.splitlines():
        if ln.startswith(" ") and joined:
            joined[-1] += " " + ln.strip()
        elif ln.strip():
            joined.append(ln.rstrip())
    return [re.sub(r"  +", " ", ln) for ln in joined if ln.strip()]


@pytest.mark.skipif(_lake_invocation() is None, reason="Lean/lake toolchain not installed")
def test_lake_build_succeeds():
    inv = _lake_invocation()
    assert inv is not None
    cmd, env = inv
    proc = subprocess.run(
        [*cmd, "build"],
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=1800,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout[-4000:]}"


@pytest.mark.skipif(_lake_invocation() is None, reason="Lean/lake toolchain not installed")
def test_axiom_surface_matches_frozen_snapshot():
    assert SNAPSHOT_FILE.exists(), "frozen axiom snapshot missing"
    inv = _lake_invocation()
    assert inv is not None
    cmd, env = inv
    proc = subprocess.run(
        [*cmd, "env", "lean", "scripts/AxiomAudit.lean"],
        cwd=REPO_ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=900,
    )
    assert proc.returncode == 0, f"AxiomAudit.lean failed:\n{proc.stdout[-4000:]}"
    actual = _normalize(proc.stdout)
    expected = _normalize(SNAPSHOT_FILE.read_text(encoding="utf-8"))
    assert actual == expected, (
        "axiom surface differs from frozen snapshot: "
        f"only_expected={sorted(set(expected) - set(actual))[:5]}, "
        f"only_actual={sorted(set(actual) - set(expected))[:5]}"
    )

    requested = re.findall(
        r"^#print axioms\s+(\S+)\s*$",
        AUDIT_SCRIPT.read_text(encoding="utf-8"),
        re.M,
    )
    assert len(requested) == len(set(requested)), "duplicate entries in AxiomAudit.lean"
    assert len(actual) == len(requested), (
        f"expected {len(requested)} audited theorem lines, got {len(actual)}"
    )
    seen_names = set()
    for ln in actual:
        m = re.match(r"^'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$", ln)
        assert m is not None, f"unexpected #print axioms line format: {ln!r}"
        seen_names.add(m.group(1))
        ax_list = m.group(2) or ""
        axs = {a.strip() for a in ax_list.split(",") if a.strip()}
        assert axs <= ALLOWED_AXIOMS, f"{m.group(1)} uses forbidden axioms: {sorted(axs - ALLOWED_AXIOMS)}"
    assert seen_names == set(requested), "printed axiom lines do not cover all requested theorems"
