"""Exact finite-state validation and calibration for general-history linear streams.

This module deliberately uses only the Python standard library. It models the
single-initial-state exact linear stream of `ExactLinearStream` for the
full-transformation observation on a small finite field:

* a state is a vector in `F_p^dim`;
* each letter applies a linear update matrix to the current state;
* the decoder may be any function of the state, and histories with the same
  state must decode to the same full semantic transformation;
* exactness is required for every finite word, not for a bounded prefix.

Word order is chronological: `(a, b)` applies letter `a` first, then `b`.
Consequently the semantic transformation is updated by left composition at
each appended letter. This is the same action used by the explicit Lean stream
in `T2F3ExactLinearStream.lean`, after viewing its word lists in application
order.
"""

from __future__ import annotations

import json
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from itertools import product

State = tuple[int, ...]
Transformation = tuple[int, ...]
Word = tuple[int, ...]
Matrix = tuple[tuple[int, ...], ...]


def _is_prime(value: int) -> bool:
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    factor = 3
    while factor * factor <= value:
        if value % factor == 0:
            return False
        factor += 2
    return True


def _require_prime_field(field: int) -> None:
    if type(field) is not int or not _is_prime(field):
        raise ValueError("field must be a prime integer")


def _require_point_values(values: Sequence[int], point_count: int, label: str) -> None:
    for value in values:
        if type(value) is not int or not 0 <= value < point_count:
            raise ValueError(f"{label} values must be point indices")


@dataclass(frozen=True)
class TransformationTask:
    """A finite full-transformation task with `generators` as its letters."""

    field: int
    point_count: int
    dimension: int
    generators: tuple[Transformation, ...]

    def __post_init__(self) -> None:
        _require_prime_field(self.field)
        if type(self.point_count) is not int or self.point_count <= 0:
            raise ValueError("point_count must be a positive integer")
        if type(self.dimension) is not int or self.dimension < 0:
            raise ValueError("dimension must be a non-negative integer")
        normalized: list[Transformation] = []
        for generator in self.generators:
            if len(generator) != self.point_count:
                raise ValueError("generator has wrong point count")
            _require_point_values(generator, self.point_count, "generator")
            normalized.append(tuple(generator))
        object.__setattr__(self, "generators", tuple(normalized))

    @property
    def letter_count(self) -> int:
        return len(self.generators)

    def identity(self) -> Transformation:
        return tuple(range(self.point_count))


@dataclass(frozen=True)
class LinearStreamCandidate:
    """A candidate general-history stream with a callable decoder."""

    field: int
    point_count: int
    dimension: int
    initial: State
    updates: tuple[Matrix, ...]
    decoder: Callable[[State], Transformation]


@dataclass(frozen=True)
class VerificationResult:
    """Result of an exact all-words check.

    For a successful run, `state_semantics` gives the unique semantic value of
    every reachable state. For a failed run, `failure_words` contains one word
    for a decoder mismatch or two words for a state collision; the accompanying
    state and outputs identify the concrete failure.
    """

    ok: bool
    reachable_states: int
    failure_kind: str | None = None
    failure_words: tuple[Word, ...] = ()
    failure_state: State | None = None
    failure_outputs: tuple[Transformation, ...] = ()
    failure_expected: tuple[Transformation, ...] = ()
    state_semantics: dict[State, Transformation] | None = None
    initial_word_semantics: dict[State, Word] | None = None


@dataclass(frozen=True)
class SearchResult:
    """Summary of a complete search over the stated finite candidate class."""

    task: TransformationTask
    first_valid: LinearStreamCandidate | None
    checked_candidates: int
    valid_candidates_found: int
    stopped_after_first: bool
    valid_candidate_profiles: tuple[tuple[tuple[int, int], int], ...] = ()


def _as_tuple(value: Sequence[int | Sequence[int]]) -> tuple:
    return tuple(
        _as_tuple(item) if isinstance(item, Sequence) and not isinstance(item, str) else int(item)
        for item in value
    )


def normalize_matrix(matrix: Sequence[Sequence[int]], field: int) -> Matrix:
    _require_prime_field(field)
    rows = _as_tuple(matrix)
    if not rows or any(len(row) != len(rows) for row in rows):
        raise ValueError("matrix must be a non-empty square row list")
    return tuple(tuple(int(value) % field for value in row) for row in rows)


def normalize_vector(vector: Sequence[int], field: int) -> State:
    _require_prime_field(field)
    values = _as_tuple(vector)
    if not values:
        raise ValueError("vector must be non-empty")
    return tuple(int(value) % field for value in values)


def compose_semantics(outer: Transformation, inner: Transformation) -> Transformation:
    """Return `outer ∘ inner` on the finite point set."""
    if len(outer) != len(inner):
        raise ValueError("semantic transformations have incompatible point counts")
    return tuple(outer[inner_value] for inner_value in inner)


def generated_semigroup_size(generators: Sequence[Transformation], point_count: int) -> int:
    """Enumerate the monoid generated by `generators` on `point_count` points."""
    if type(point_count) is not int or point_count <= 0:
        raise ValueError("point_count must be a positive integer")
    normalized: list[Transformation] = []
    for generator in generators:
        if len(generator) != point_count:
            raise ValueError("generator has wrong point count")
        _require_point_values(generator, point_count, "generator")
        normalized.append(tuple(generator))
    identity = tuple(range(point_count))
    seen = {identity}
    frontier = [identity]
    while frontier:
        next_frontier = []
        for current in frontier:
            for generator in normalized:
                candidate = compose_semantics(generator, current)
                if candidate not in seen:
                    seen.add(candidate)
                    next_frontier.append(candidate)
        frontier = next_frontier
    return len(seen)


def mat_vec(matrix: Matrix, vector: State, field: int) -> State:
    if len(matrix) != len(vector):
        raise ValueError("matrix/vector dimension mismatch")
    return tuple(sum(row[j] * vector[j] for j in range(len(vector))) % field for row in matrix)


def mat_mul(left: Matrix, right: Matrix, field: int) -> Matrix:
    if len(left) != len(right) or any(len(row) != len(left) for row in right):
        raise ValueError("matrix dimensions do not compose")
    size = len(left)
    return tuple(
        tuple(sum(left[i][k] * right[k][j] for k in range(size)) % field for j in range(size))
        for i in range(size)
    )


def matrix_inverse_mod(matrix: Matrix, field: int) -> Matrix:
    """Invert a square matrix over a prime finite field by Gauss-Jordan."""
    _require_prime_field(field)
    size = len(matrix)
    if size == 0 or any(len(row) != size for row in matrix):
        raise ValueError("matrix must be non-empty and square")
    for row in matrix:
        for entry in row:
            if type(entry) is not int:
                raise ValueError("matrix entries must be integers")
    augmented = [
        [int(matrix[i][j]) % field for j in range(size)] + [1 if i == j else 0 for j in range(size)]
        for i in range(size)
    ]
    for column in range(size):
        pivot = next((row for row in range(column, size) if augmented[row][column]), None)
        if pivot is None:
            raise ValueError("matrix is singular over the stated field")
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        inverse = pow(augmented[column][column], -1, field)
        augmented[column] = [(value * inverse) % field for value in augmented[column]]
        for row in range(size):
            if row == column:
                continue
            factor = augmented[row][column]
            if factor:
                augmented[row] = [
                    (augmented[row][j] - factor * augmented[column][j]) % field
                    for j in range(2 * size)
                ]
    return tuple(tuple(row[size:]) for row in augmented)


def _validate_candidate(task: TransformationTask, candidate: LinearStreamCandidate) -> None:
    if candidate.field != task.field or candidate.point_count != task.point_count:
        raise ValueError("candidate field or point count does not match task")
    if candidate.dimension != task.dimension:
        raise ValueError("candidate dimension does not match task")
    if len(candidate.updates) != task.letter_count:
        raise ValueError("candidate update count does not match letter count")
    if len(candidate.initial) != candidate.dimension:
        raise ValueError("initial state has wrong dimension")
    if not isinstance(candidate.initial, tuple):
        raise ValueError("initial state must be a tuple")
    if not callable(candidate.decoder):
        raise ValueError("candidate decoder must be callable")
    initial = candidate.initial
    for entry in initial:
        if type(entry) is not int or not 0 <= entry < task.field:
            raise ValueError("initial entries must be reduced modulo the field")
    for matrix in candidate.updates:
        if len(matrix) != candidate.dimension or any(
            len(row) != candidate.dimension for row in matrix
        ):
            raise ValueError("update matrix has wrong dimension")
        for row in matrix:
            for entry in row:
                if type(entry) is not int or not 0 <= entry < task.field:
                    raise ValueError("matrix entries must be reduced modulo the field")


def verify_candidate(
    task: TransformationTask, candidate: LinearStreamCandidate
) -> VerificationResult:
    """Check exactness for every finite word by exhaustive reachable-state closure.

    The search tracks one unique semantic transformation per reachable state.
    It terminates because the state space `F_p^dim` is finite. A successful
    closure, together with matching decoder values on every reachable state, is
    equivalent to exactness on all finite words by induction on word length.
    """
    _validate_candidate(task, candidate)
    identity = task.identity()
    try:
        initial_output = candidate.decoder(candidate.initial)
    except Exception:  # decoder is an arbitrary user supplied function
        return VerificationResult(
            ok=False,
            reachable_states=1,
            failure_kind="decoder_exception",
            failure_words=((),),
            failure_state=candidate.initial,
            failure_outputs=(),
            failure_expected=(identity,),
        )
    if initial_output != identity:
        return VerificationResult(
            ok=False,
            reachable_states=1,
            failure_kind="decoder",
            failure_words=((),),
            failure_state=candidate.initial,
            failure_outputs=(initial_output,),
            failure_expected=(identity,),
        )

    labels: dict[State, Transformation] = {candidate.initial: identity}
    words: dict[State, Word] = {candidate.initial: ()}
    queue: deque[State] = deque([candidate.initial])
    while queue:
        state = queue.popleft()
        semantic = labels[state]
        word = words[state]
        for letter, update in enumerate(candidate.updates):
            next_state = mat_vec(update, state, task.field)
            next_semantic = compose_semantics(task.generators[letter], semantic)
            next_word = word + (letter,)
            if next_state in labels:
                if labels[next_state] != next_semantic:
                    return VerificationResult(
                        ok=False,
                        reachable_states=len(labels),
                        failure_kind="collision",
                        failure_words=(words[next_state], next_word),
                        failure_state=next_state,
                        # The decoder is a function of state, so both words
                        # receive the already established label. The two
                        # expected semantic values differ and expose the clash.
                        failure_outputs=(labels[next_state], labels[next_state]),
                        failure_expected=(labels[next_state], next_semantic),
                    )
                continue
            try:
                output = candidate.decoder(next_state)
            except Exception:
                return VerificationResult(
                    ok=False,
                    reachable_states=len(labels),
                    failure_kind="decoder_exception",
                    failure_words=(next_word,),
                    failure_state=next_state,
                    failure_outputs=(),
                    failure_expected=(next_semantic,),
                )
            if output != next_semantic:
                return VerificationResult(
                    ok=False,
                    reachable_states=len(labels),
                    failure_kind="decoder",
                    failure_words=(next_word,),
                    failure_state=next_state,
                    failure_outputs=(output,),
                    failure_expected=(next_semantic,),
                )
            labels[next_state] = next_semantic
            words[next_state] = next_word
            queue.append(next_state)
    return VerificationResult(
        ok=True,
        reachable_states=len(labels),
        state_semantics=dict(labels),
        initial_word_semantics=dict(words),
    )


def evaluate_word(
    task: TransformationTask, candidate: LinearStreamCandidate, word: Sequence[int]
) -> tuple[State, Transformation, Transformation]:
    """Return `(state, decoder(state), expected_semantic)` for a word."""
    _validate_candidate(task, candidate)
    state = candidate.initial
    semantic = task.identity()
    for letter in word:
        if type(letter) is not int or not 0 <= letter < task.letter_count:
            raise ValueError("word contains an unknown letter")
        state = mat_vec(candidate.updates[letter], state, task.field)
        semantic = compose_semantics(task.generators[letter], semantic)
    return state, candidate.decoder(state), semantic


def _dict_decoder(table: Mapping[State, Transformation]) -> Callable[[State], Transformation]:
    def decode(state: State) -> Transformation:
        return table[state]

    return decode


def _generated_semantics_table(
    task: TransformationTask,
) -> tuple[list[Transformation], tuple[tuple[int, ...], ...]]:
    """Return reachable semantics and left-composition transition indices."""
    generators = task.generators
    identity = task.identity()
    if not generators:
        return [identity], ((),)
    index: dict[Transformation, int] = {identity: 0}
    values: list[Transformation] = [identity]
    transitions: list[tuple[int, ...]] = []
    cursor = 0
    while cursor < len(values):
        semantic = values[cursor]
        row: list[int] = []
        for generator in generators:
            next_semantic = compose_semantics(generator, semantic)
            next_index = index.get(next_semantic)
            if next_index is None:
                next_index = len(values)
                index[next_semantic] = next_index
                values.append(next_semantic)
            row.append(next_index)
        transitions.append(tuple(row))
        cursor += 1
    return values, tuple(transitions)


def _enumerate_matrices(dimension: int, field: int) -> tuple[Matrix, ...]:
    return tuple(
        tuple(
            tuple(entries[index * dimension : (index + 1) * dimension])
            for index in range(dimension)
        )
        for entries in product(range(field), repeat=dimension * dimension)
    )


def search_exact_streams(
    task: TransformationTask,
    *,
    stop_after_first: bool = True,
) -> SearchResult:
    """Exhaustively search exact streams in the stated finite candidate class.

    Every `p^(dimension^2)` matrix is available as an update for each letter and
    every `p^dimension` vector as the initial state, where `p = task.field`.
    No canonical-state condition is imposed: two reachable states may carry the
    same semantic value. A decoder exists exactly when reachable-state closure
    has no semantic collision, because unreachable states are unconstrained.
    """
    dimension = task.dimension
    field = task.field
    matrices = _enumerate_matrices(dimension, field)
    states = tuple(product(range(field), repeat=dimension))
    state_index = {state: index for index, state in enumerate(states)}
    matrix_maps = tuple(
        tuple(state_index[mat_vec(matrix, state, field)] for state in states) for matrix in matrices
    )
    semantic_values, semantic_transitions = _generated_semantics_table(task)
    checked = 0
    valid = 0
    profiles: dict[tuple[int, int], int] = {}
    first_valid: LinearStreamCandidate | None = None
    for update_indices in product(range(len(matrices)), repeat=task.letter_count):
        updates = tuple(matrices[index] for index in update_indices)
        mapped_updates = tuple(matrix_maps[index] for index in update_indices)
        for initial_index, initial in enumerate(states):
            checked += 1
            labels: dict[int, int] = {initial_index: 0}
            queue: deque[int] = deque([initial_index])
            collision = False
            while queue and not collision:
                state_index_now = queue.popleft()
                semantic_index = labels[state_index_now]
                transitions = semantic_transitions[semantic_index]
                for letter, mapped in enumerate(mapped_updates):
                    next_index = mapped[state_index_now]
                    next_semantic_index = transitions[letter]
                    if next_index in labels:
                        if labels[next_index] != next_semantic_index:
                            collision = True
                            break
                        continue
                    labels[next_index] = next_semantic_index
                    queue.append(next_index)
            if collision:
                continue
            table = {states[index]: semantic_values[semantic] for index, semantic in labels.items()}
            candidate = LinearStreamCandidate(
                field=field,
                point_count=task.point_count,
                dimension=dimension,
                initial=initial,
                updates=updates,
                decoder=_dict_decoder(table),
            )
            verification = verify_candidate(task, candidate)
            if verification.ok:
                valid += 1
                distinct_semantics = len(set((verification.state_semantics or {}).values()))
                profile = (verification.reachable_states, distinct_semantics)
                profiles[profile] = profiles.get(profile, 0) + 1
                if first_valid is None:
                    first_valid = candidate
                    if stop_after_first:
                        return SearchResult(
                            task=task,
                            first_valid=first_valid,
                            checked_candidates=checked,
                            valid_candidates_found=valid,
                            stopped_after_first=True,
                            valid_candidate_profiles=tuple(sorted(profiles.items())),
                        )
    return SearchResult(
        task=task,
        first_valid=first_valid,
        checked_candidates=checked,
        valid_candidates_found=valid,
        stopped_after_first=False,
        valid_candidate_profiles=tuple(sorted(profiles.items())),
    )


def search_t2_f3(
    dimension: int = 2,
    *,
    stop_after_first: bool = True,
) -> SearchResult:
    """Exhaustively search the calibration task `T_2/F_3`."""
    task = TransformationTask(
        field=3,
        point_count=2,
        dimension=dimension,
        generators=((1, 0), (0, 0)),  # swap, then the constant-zero map
    )
    return search_exact_streams(task, stop_after_first=stop_after_first)


def basis_change_candidate(
    candidate: LinearStreamCandidate, change_matrix: Sequence[Sequence[int]]
) -> LinearStreamCandidate:
    """Transport a candidate by an invertible change of coordinates.

    The initial state and every update are conjugated by `P`; the decoder is
    read through `P^{-1}`. Thus feasibility, dimension and every word readout
    are preserved.
    """
    change = normalize_matrix(change_matrix, candidate.field)
    inverse = matrix_inverse_mod(change, candidate.field)
    new_initial = mat_vec(change, candidate.initial, candidate.field)
    new_updates = tuple(
        mat_mul(mat_mul(change, update, candidate.field), inverse, candidate.field)
        for update in candidate.updates
    )

    def new_decoder(state: State) -> Transformation:
        return candidate.decoder(mat_vec(inverse, state, candidate.field))

    return LinearStreamCandidate(
        field=candidate.field,
        point_count=candidate.point_count,
        dimension=candidate.dimension,
        initial=new_initial,
        updates=new_updates,
        decoder=new_decoder,
    )


def replace_update(
    candidate: LinearStreamCandidate, letter: int, replacement: Sequence[Sequence[int]]
) -> LinearStreamCandidate:
    """Return a candidate with one letter update changed and the decoder kept."""
    updates = list(candidate.updates)
    if not 0 <= letter < len(updates):
        raise ValueError("unknown letter")
    updates[letter] = normalize_matrix(replacement, candidate.field)
    return LinearStreamCandidate(
        field=candidate.field,
        point_count=candidate.point_count,
        dimension=candidate.dimension,
        initial=candidate.initial,
        updates=tuple(updates),
        decoder=candidate.decoder,
    )


def t2_f3_known_candidate() -> LinearStreamCandidate:
    """The explicit two-dimensional stream verified in `T2F3ExactLinearStream.lean`."""
    update0 = ((0, 1), (1, 0))
    update1 = ((0, 0), (1, 2))

    def decode(state: State) -> Transformation:
        v0, v1 = state
        if (v0, v1) == (1, 2):
            return (0, 1)
        if (v0, v1) == (2, 1):
            return (1, 0)
        if (v0, v1) in ((0, 2), (0, 1)):
            return (0, 0)
        if (v0, v1) in ((2, 0), (1, 0)):
            return (1, 1)
        return (0, 0)

    return LinearStreamCandidate(
        field=3,
        point_count=2,
        dimension=2,
        initial=(1, 2),
        updates=(update0, update1),
        decoder=decode,
    )


def calibration_report() -> dict[str, object]:
    """Return the reproducible `T_2/F_3` calibration summary used by the CLI."""
    task = TransformationTask(
        field=3,
        point_count=2,
        dimension=2,
        generators=((1, 0), (0, 0)),
    )
    known = t2_f3_known_candidate()
    known_result = verify_candidate(task, known)
    dim1 = search_t2_f3(1, stop_after_first=False)
    dim2 = search_t2_f3(2, stop_after_first=False)
    first = dim2.first_valid
    first_verification = verify_candidate(task, first) if first is not None else None
    return {
        "task": {
            "field": 3,
            "point_count": 2,
            "generators": [[1, 0], [0, 0]],
            "semantics_generated": generated_semigroup_size(task.generators, 2),
        },
        "known_witness": {
            "ok": known_result.ok,
            "reachable_states": known_result.reachable_states,
            "distinct_semantics": len(set((known_result.state_semantics or {}).values())),
        },
        "dimension_1_search": {
            "checked_candidates": dim1.checked_candidates,
            "valid_candidates": dim1.valid_candidates_found,
        },
        "dimension_2_search": {
            "checked_candidates": dim2.checked_candidates,
            "valid_candidates": dim2.valid_candidates_found,
            "first_valid_ok": bool(first_verification and first_verification.ok),
            "first_valid_initial": list(first.initial) if first is not None else None,
            "first_valid_reachable_states": (
                first_verification.reachable_states if first_verification is not None else None
            ),
            "valid_candidate_profiles": [
                {
                    "reachable_states": states,
                    "distinct_semantics": semantics,
                    "count": count,
                }
                for (states, semantics), count in dim2.valid_candidate_profiles
            ],
        },
    }


if __name__ == "__main__":
    print(json.dumps(calibration_report(), ensure_ascii=False, indent=2, sort_keys=True))
