<p align="center">
  <img src="assets/fugue-wordmark.svg" width="640" alt="Fugue · Mathematics">
</p>

<p align="center"><strong>Algebraic automata theory and minimal realizations of finite observation systems, formalized in Lean 4.</strong></p>

<p align="center">
  <a href="https://github.com/CaminoLSY/Fugue-Mathematics/actions/workflows/ci.yml"><img src="https://github.com/CaminoLSY/Fugue-Mathematics/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache%202.0-2A7B6F?style=flat-square" alt="Apache-2.0 License"></a>
  <img src="https://img.shields.io/badge/Lean-4.34.0-1B365D?style=flat-square" alt="Lean 4.34.0">
</p>

This repository contains a self-contained Lean 4 library (with Mathlib) on transformation monoids, semantic kernels, residual quotients, canonical factors, and minimal linear realizations of finite observation systems, together with an exact finite-state Python verifier for calibration tasks.

Every declaration in the library is compiled without admitted placeholders (`sorry` / `admit`) and without `native_decide`. CI builds all modules, audits axioms against the standard Lean allowlist, checks a frozen `#print axioms` surface for every public theorem in the import closure, and runs the Python verifier tests.

## Main results

Quantifiers, typeclass assumptions, and readout maps below are stated informally; the linked `.lean` files are the exact statements.

| Result | Lean theorem(s) | Statement | Scope / hypotheses |
|---|---|---|---|
| Nine-point general-history bounds over `F_5` | [`exact_transformation_five_nine_dimension_bounds_twenty`](Fugue/Theorem/HistoricalUpperForbiddenExclusion.lean), [`exact_transformation_five_nine_lower_bound_twenty`](Fugue/Theorem/HistoricalUpperForbiddenExclusion.lean) | The minimal dimension `D` of an `ExactLinearStream` realizing full transformations on 9 points over `ZMod 5` with identity readout satisfies `20 ≤ D ≤ 41` (`20` and `41` are both proved in the interval theorem) | Alphabet `A` arbitrary; requires `Function.Surjective interpret` where `interpret : FreeMonoid A →* Function.End (Fin 9)` |
| Canonical dimension for 9 points and finite `5`-power extensions | [`canonical_transformation_five_nine_dimension_exact`](Fugue/Theorem/CanonicalTransformationCapacity.lean), [`canonical_transformation_five_extension_dimension_exact`](Fugue/Theorem/CanonicalTransformationCapacity.lean) | Canonical linear summary dimension for `End (Fin 9)` over `ZMod 5` is `41`; for a finite extension field `K` of `ZMod 5` and `n ≥ 2`, the dimension equals `(n - 1) * ceilDiv n (2 * dim_{F_5} K) + 1` | Canonical (`linearCyclic` / summary) realization, identity readout; extension formula assumes `2 ≤ n` |
| Strict separation between general-history and canonical realizations at `T_2 / F_3` | [`t2f3_exact_dimension_eq_two`](Fugue/Theorem/T2F3ExactLinearStream.lean), [`t2f3_linear_cyclic_dimension`](Fugue/Theorem/T2F3ExactLinearStream.lean), [`t2f3_strict_gap`](Fugue/Theorem/T2F3ExactLinearStream.lean) | General-history exact linear stream dimension is `2`, canonical linear cyclic dimension is `3`, and `2 < 3` | Full transformation monoid `Function.End (Fin 2)` over `ZMod 3` |
| Canonical factors of group-cover representations | [`linear_factor_descends`](Fugue/Theorem/GroupCoverCanonicalization.lean), [`coinvariants_exact_iff_stabilizer_eq`](Fugue/Theorem/GroupCoverCanonicalization.lean), [`project_eq_iff_invariant_functionals`](Fugue/Theorem/GroupCoverCanonicalization.lean) | Canonical linear images of a cyclic orbit factor uniquely through coinvariants of the semantic kernel `H`; the coinvariant quotient separates cosets iff the stabilizer of the projected initial state equals `H`; equality in coinvariants is agreement on all `H`-invariant linear functionals | Field `K`, group `G` with normal subgroup `H`, representation `ρ`; factorization descent assumes cyclicity of the orbit span |
| Norm criterion and modular obstructions | [`Fugue.CoinvariantNorm.projective_injective`](Fugue/Theorem/CoinvariantNorm.lean), [`Fugue.CoinvariantNorm.injective_iff_free_asModule`](Fugue/Theorem/PGroupCoinvariantNorm.lean), [`normOnCoinvariants_injective`](Fugue/Theorem/GroupCoverCanonicalization.lean) | Projective `K[G]`-modules make the induced norm map injective; for a finite `p`-group `G` and `CharP K p`, injectivity holds iff the representation module is `Module.Free` over `K[G]`; over coinvariants of a normal subgroup, the norm map is injective when `|H|` is nonzero in `K` | For `normOnCoinvariants_injective`: `H` normal and `(Fintype.card H : K) ≠ 0`; the `p`-group characterization does not assume finite generation |
| Boundary witnesses for realization assumptions | [`identityOnlyNine_exact_dimension_zero`](Fugue/Theorem/StreamBoundaryWitnesses.lean) | If the semantic interpretation on nine labels is identity-only (non-surjective), the exact linear stream dimension over the one-point semantic image can collapse to `0` | Documents why surjectivity of `interpret` matters for positive lower bounds |

Theorems named `exact_transformation_five_nine_lower_bound_fourteen`, `..._fifteen`, `..._eighteen`, `..._nineteen` and the corresponding interval theorems (in [`ExactTransformationHistoryFifteen.lean`](Fugue/Theorem/ExactTransformationHistoryFifteen.lean) and related modules) give the intermediate certified lower-bound steps used to reach `20`. Coordinate/linear stream transport, generator independence, and semigroup-quotient obstructions are also included in the `183` library modules.

## Verification in Lean 4

Toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.34.0`) and Mathlib is pinned to `v4.34.0` (`5ed2965...`) in `lake-manifest.json`.

```sh
# Optional: download prebuilt Mathlib oleans (strongly recommended for local builds)
lake exe cache get

# Compile all 183 library modules (root module imports every one)
lake build

# Print axiom dependencies for every public theorem in the library
lake env lean scripts/AxiomAudit.lean
```

Allowed axioms are only `propext`, `Classical.choice`, and `Quot.sound`. To run the machine-checked test gate (requires `pytest`; also runs `lake build` when `lake` is available):

```sh
python -m pip install pytest
pytest -q tests/
```

`tests/test_formal_library.py` checks three things:

1. Source hygiene: every `.lean` file under `Fugue/` is imported by `Fugue.lean`, and no code outside comments contains `sorry`, `admit`, or custom `axiom` declarations.
2. Axiom surface: `lake env lean scripts/AxiomAudit.lean` output matches the frozen `tests/axiom-surface.txt` entry for entry, and every listed axiom belongs to `{propext, Classical.choice, Quot.sound}`.
3. Build: `lake build` exits cleanly (skipped in Python-only environments without Lean).

## Exact finite computation (Python)

`python/exact_stream_validation.py` is a pure standard-library exact checker and exhaustive enumerator for finite-state linear streams. Unlike bounded-length simulation, `verify_candidate` checks exactness via reachable-state semantic labels, which is necessary and sufficient for all finite words.

For the two-generator calibration task `T_2 / F_3` (alphabet size `2`, generators = swap and constant-zero map on `{0, 1}`, generating all `4` maps on two points), running:

```sh
python python/exact_stream_validation.py
```

produces a deterministic JSON report:

- **Dimension 1**: all `27` candidates (`3` initial vectors × `3 × 3` update matrix pairs over `F_3`) are checked; **`0` valid candidates**.
- **Dimension 2**: all `59,049` candidates (`9` initial vectors × `81 × 81` update matrix pairs over `F_3`) are checked; **`96` valid candidates**, each with `6` reachable states and `4` distinct semantic transformations.

The search imposes no canonical-state condition (distinct reachable states may share a semantic value); a decoder exists iff the reachable-state closure has no semantic collision. This exhaustive finite enumeration corroborates the two-dimensional bound for the `Fin 2` generator alphabet, while the Lean theorems prove the `∀`-word statements over `Fin 2` (`t2f3_exact_dimension_eq_two = 2`, `t2f3_linear_cyclic_dimension = 3`, and `t2f3_strict_gap`). Python tests additionally cover basis-change invariance, state-collision detection, and decoder failure modes.

## Repository layout

- `Fugue.lean` — root module importing all library modules.
- `Fugue/Def/` — core definitions (streams, summaries, quotients, linear and affine realizations, observation semantics).
- `Fugue/Theorem/` — proved theorems (capacity laws, bounds, quotient criteria, modular norm results, boundary witnesses).
- `scripts/AxiomAudit.lean` — `#print axioms` surface over every public theorem in `Fugue.lean`.
- `python/exact_stream_validation.py` — exact finite-state linear stream checker and exhaustive `T_2 / F_3` enumerator.
- `tests/` — Python regression tests, formal-library invariants, and the frozen axiom surface (`axiom-surface.txt`).

## Scope and non-claims

- All lower and upper bounds are stated for the specific realization model (`ExactLinearStream` or `CanonicalTransformationSummary` / `linearCyclicDimension`), field, and readout map in the theorem signatures. General-history and canonical dimensions are different quantities and are never conflated.
- Surjectivity of the semantic interpretation is a genuine hypothesis on several lower bounds (see `identityOnlyNine_exact_dimension_zero` for the non-surjective boundary).
- The Python verifier checks finite candidate classes exhaustively by exact arithmetic over `ZMod p`; it is a computational cross-check and regression suite, not a substitute for the Lean proofs.
- No claim of literature priority or novelty is made here relative to algebraic automata theory or semigroup theory; the repository presents formalized statements and their machine-checked proofs.

## License

Apache-2.0 (see [LICENSE](LICENSE)), consistent with Lean 4 and Mathlib.
