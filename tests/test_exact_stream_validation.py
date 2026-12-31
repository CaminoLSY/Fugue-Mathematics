"""Regression tests for exact general-history linear stream validation.

The calibration task is `T_2 / F_3`: the Lean theorem
`t2f3_exact_dimension_eq_two` certifies that two dimensions are feasible and
one is impossible, while `t2f3_strict_gap` records that canonical linear
dimension is three. The checker here is intentionally small and exhaustive
so that separate failure modes (decoder error, state collision, basis-change
invariance, and search completeness) can be tested independently.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

MODULE_PATH = Path(__file__).resolve().parents[1] / "python" / "exact_stream_validation.py"


def _load_module():
    spec = importlib.util.spec_from_file_location("exact_stream_validation", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


es = _load_module()
T2F3 = es.TransformationTask(
    field=3,
    point_count=2,
    dimension=2,
    generators=((1, 0), (0, 0)),
)


def test_known_t2f3_two_dimensional_stream_passes_every_word_check():
    candidate = es.t2_f3_known_candidate()
    result = es.verify_candidate(T2F3, candidate)
    assert result.ok
    assert result.failure_kind is None
    assert result.reachable_states == 6
    assert es.generated_semigroup_size(T2F3.generators, 2) == 4
    # Four semantic states are reachable, with the two constant labels sharing
    # distinct preimages (the non-canonical part of the known witness).
    assert len(set(result.state_semantics.values())) == 4


def test_basis_change_preserves_feasibility_dimension_and_word_readouts():
    candidate = es.t2_f3_known_candidate()
    change = ((1, 1), (0, 1))
    changed = es.basis_change_candidate(candidate, change)
    base_result = es.verify_candidate(T2F3, candidate)
    changed_result = es.verify_candidate(T2F3, changed)
    assert base_result.ok and changed_result.ok
    assert changed.dimension == candidate.dimension
    assert changed_result.reachable_states == base_result.reachable_states
    for length in range(1, 5):
        for word in __import__("itertools").product(range(T2F3.letter_count), repeat=length):
            _, readout, expected = es.evaluate_word(T2F3, candidate, word)
            changed_state, changed_readout, changed_expected = es.evaluate_word(T2F3, changed, word)
            assert readout == changed_readout == expected
            assert changed_expected == expected
            assert changed_state == es.mat_vec(change, _, 3)


def test_identity_update_for_sigma_collides_with_two_distinct_histories():
    candidate = es.t2_f3_known_candidate()
    broken = es.replace_update(candidate, 0, ((1, 0), (0, 1)))
    result = es.verify_candidate(T2F3, broken)
    assert not result.ok
    assert result.failure_kind == "collision"
    assert result.failure_outputs == ((0, 1), (0, 1))
    assert result.failure_expected == ((0, 1), (1, 0))
    # One word is empty, the other uses the broken identity update. The two
    # concrete words replay to the same state and different semantics.
    first_word, second_word = result.failure_words
    first_state, first_decoded, first_expected = es.evaluate_word(T2F3, broken, first_word)
    second_state, second_decoded, second_expected = es.evaluate_word(T2F3, broken, second_word)
    assert first_state == second_state == result.failure_state
    assert first_decoded == result.failure_outputs[0]
    assert second_decoded == result.failure_outputs[1]
    assert first_expected == result.failure_expected[0]
    assert second_expected == result.failure_expected[1]
    assert first_expected != second_expected


def test_decoder_error_is_reported_with_shortest_discovering_word():
    candidate = es.t2_f3_known_candidate()

    def wrong_decoder(state):
        if state == (0, 2):
            return (1, 1)  # should be the zero map
        return candidate.decoder(state)

    bad = es.LinearStreamCandidate(
        field=candidate.field,
        point_count=candidate.point_count,
        dimension=candidate.dimension,
        initial=candidate.initial,
        updates=candidate.updates,
        decoder=wrong_decoder,
    )
    result = es.verify_candidate(T2F3, bad)
    assert not result.ok
    assert result.failure_kind == "decoder"
    assert len(result.failure_words) == 1
    state, decoded, expected = es.evaluate_word(T2F3, bad, result.failure_words[0])
    assert state == result.failure_state
    assert decoded == result.failure_outputs[0] != expected
    assert expected == (0, 0)


def test_noncanonical_history_is_allowed_by_general_history_validator():
    candidate = es.t2_f3_known_candidate()
    result = es.verify_candidate(T2F3, candidate)
    assert result.ok
    values = list(result.state_semantics.values())
    counts: dict[tuple[int, ...], int] = {}
    for value in values:
        counts[value] = counts.get(value, 0) + 1
    assert max(counts.values()) >= 2, "calibration witness must not be canonical"


def test_t2f3_search_dimension_one_has_no_valid_stream():
    result = es.search_t2_f3(1, stop_after_first=False)
    # One matrix per letter: 3, and one initial state: 3, so 3*3*3 = 27.
    assert result.checked_candidates == (3**1) * (3**1) * (3**1)
    assert result.valid_candidates_found == 0
    assert result.first_valid is None


def test_t2f3_search_dimension_two_finds_a_valid_noncanonical_stream():
    result = es.search_t2_f3(2)
    assert result.first_valid is not None
    assert result.valid_candidates_found >= 1
    assert result.checked_candidates <= (3**8) * (3**2)
    assert result.stopped_after_first
    verification = es.verify_candidate(T2F3, result.first_valid)
    assert verification.ok
    assert result.first_valid.dimension == 2
    assert len(set(verification.state_semantics.values())) == 4


def test_search_stop_after_first_is_observable_and_reproducible():
    first = es.search_t2_f3(2, stop_after_first=True)
    again = es.search_t2_f3(2, stop_after_first=True)
    assert first.checked_candidates == again.checked_candidates
    assert first.first_valid is not None and again.first_valid is not None
    assert first.first_valid.initial == again.first_valid.initial
    assert first.first_valid.updates == again.first_valid.updates
    assert first.first_valid.dimension == again.first_valid.dimension


def test_non_surjective_interpretation_is_not_confused_with_nine_point_lower_bound():
    # The identity-only interpretation on Fin 9 is not surjective and has a
    # zero-dimensional exact stream (mirrored by StreamBoundaryWitnesses.lean).
    # This test checks the importable validator rejects only malformed stream
    # dimensions and does not silently assume surjectivity.
    task = es.TransformationTask(
        field=5,
        point_count=9,
        dimension=0,
        generators=(tuple(range(9)),),
    )
    empty = ()
    candidate = es.LinearStreamCandidate(
        field=5,
        point_count=9,
        dimension=0,
        initial=empty,
        updates=(empty,),
        decoder=lambda state: tuple(range(9)),
    )
    result = es.verify_candidate(task, candidate)
    assert result.ok
    assert result.reachable_states == 1
    with pytest.raises(ValueError):
        es.normalize_matrix((), 5)


def test_calibration_report_matches_known_search_counts():
    report = es.calibration_report()
    assert report["task"]["semantics_generated"] == 4
    assert report["known_witness"] == {
        "ok": True,
        "reachable_states": 6,
        "distinct_semantics": 4,
    }
    assert report["dimension_1_search"] == {
        "checked_candidates": 27,
        "valid_candidates": 0,
    }
    assert report["dimension_2_search"] == {
        "checked_candidates": 59049,
        "valid_candidates": 96,
        "first_valid_ok": True,
        "first_valid_initial": [1, 2],
        "first_valid_reachable_states": 6,
        "valid_candidate_profiles": [
            {
                "reachable_states": 6,
                "distinct_semantics": 4,
                "count": 96,
            }
        ],
    }


def test_general_search_supports_no_generators_and_notes_the_calibration_task():
    task = es.TransformationTask(
        field=3,
        point_count=2,
        dimension=0,
        generators=(),
    )
    result = es.search_exact_streams(task, stop_after_first=False)
    assert result.checked_candidates == 1
    assert result.valid_candidates_found == 1
    assert result.first_valid is not None
    assert result.first_valid.initial == ()
    assert result.first_valid.updates == ()
    assert result.first_valid.decoder(()) == (0, 1)
    assert es.search_t2_f3(2, stop_after_first=False).task.generators == ((1, 0), (0, 0))


def test_invalid_fields_and_malformed_candidates_are_rejected_clearly():
    with pytest.raises(ValueError, match="prime"):
        es.TransformationTask(field=4, point_count=2, dimension=1, generators=((0, 1),))
    with pytest.raises(ValueError, match="point indices"):
        es.TransformationTask(field=3, point_count=2, dimension=1, generators=((0, 5),))

    candidate = es.LinearStreamCandidate(
        field=3,
        point_count=2,
        dimension=1,
        initial=(0,),
        updates=(((3,),),),
        decoder=lambda state: (0, 1),
    )
    with pytest.raises(ValueError, match="reduced modulo"):
        es.verify_candidate(
            es.TransformationTask(field=3, point_count=2, dimension=1, generators=((0, 1),)),
            candidate,
        )
    with pytest.raises(ValueError, match="callable"):
        es.verify_candidate(
            es.TransformationTask(field=3, point_count=2, dimension=1, generators=((0, 1),)),
            es.LinearStreamCandidate(
                field=3,
                point_count=2,
                dimension=1,
                initial=(0,),
                updates=(((1,),),),
                decoder=None,  # type: ignore[arg-type]
            ),
        )
