/-
# CanonicalLinearStream: generator updates and canonical input histories

Only alphabet letters have primitive linear updates. Their products interpret
words as left compositions. Histories giving the same monoid element must
produce the same state; this is an explicit hypothesis, not a consequence of
exact output. For a generating interpretation this interface has exactly the
same feasible dimensions as CanonicalLinearSummary.
-/

import Fugue.Theorem.CanonicalLinearSummary
import Mathlib.Algebra.FreeMonoid.Basic

namespace Fugue

structure CanonicalLinearStream
    (A M K O : Type*) [Monoid M] [Field K]
    (interpret : FreeMonoid A →* M) (observe : M → O) (D : ℕ) where
  initial : Fin D → K
  step : A → Module.End K (Fin D → K)
  decode : (Fin D → K) → O
  exact_observation : ∀ w,
    decode ((FreeMonoid.lift step) w initial) = observe (interpret w)
  canonical_state : ∀ u v, interpret u = interpret v →
    (FreeMonoid.lift step) u initial = (FreeMonoid.lift step) v initial

namespace CanonicalLinearStream

variable {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O} {D : ℕ}
    (S : CanonicalLinearStream A M K O interpret observe D)

/-- Choosing a word for each monoid element does not assert equality of its
operators on unreachable vectors; canonicality controls the actual states. -/
noncomputable def toCanonicalLinearSummary (hgen : Function.Surjective interpret) :
    CanonicalLinearSummary M K O observe D := by
  classical
  let word : M → FreeMonoid A := Function.surjInv hgen
  have hword (a : M) : interpret (word a) = a := Function.surjInv_eq hgen a
  let action := FreeMonoid.lift S.step
  exact {
    encode := fun a => action (word a) S.initial
    update := fun a => action (word a)
    decode := S.decode
    exact_observation := fun a => by
      simpa only [action, hword] using S.exact_observation (word a)
    update_correct := fun a b => by
      have he := S.canonical_state (word a * word b) (word (a * b))
        (by rw [interpret.map_mul, hword, hword, hword])
      simpa only [action, map_mul, Module.End.mul_apply] using he }

end CanonicalLinearStream

namespace CanonicalLinearSummary

variable {A M K O : Type*} [Monoid M] [Field K]
    {observe : M → O} {D : ℕ}
    (S : CanonicalLinearSummary M K O observe D)

theorem word_update_initial
    (interpret : FreeMonoid A →* M) (w : FreeMonoid A) :
    (FreeMonoid.lift (fun a => S.update (interpret (FreeMonoid.of a)))) w
      (S.encode 1) = S.encode (interpret w) := by
  induction w using FreeMonoid.recOn with
  | one => simp
  | of_mul a w ih =>
      rw [map_mul, Module.End.mul_apply, FreeMonoid.lift_eval_of, ih,
        S.update_correct, interpret.map_mul]

def toCanonicalLinearStream (interpret : FreeMonoid A →* M) :
    CanonicalLinearStream A M K O interpret observe D where
  initial := S.encode 1
  step a := S.update (interpret (FreeMonoid.of a))
  decode := S.decode
  exact_observation w := by
    rw [S.word_update_initial interpret w]
    exact S.exact_observation _
  canonical_state u v huv := by
    rw [S.word_update_initial interpret u, S.word_update_initial interpret v, huv]

end CanonicalLinearSummary

theorem canonical_linear_stream_feasible_iff
    {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O}
    (hgen : Function.Surjective interpret) (D : ℕ) :
    Nonempty (CanonicalLinearStream A M K O interpret observe D) ↔
      Nonempty (CanonicalLinearSummary M K O observe D) :=
  ⟨fun h => h.map (fun S => S.toCanonicalLinearSummary hgen),
    fun h => h.map (fun S => S.toCanonicalLinearStream interpret)⟩

noncomputable def canonicalLinearStreamDimension
    (A M K O : Type*) [Monoid M] [Field K]
    (interpret : FreeMonoid A →* M) (observe : M → O) : WithTop ℕ :=
  minimumDimension (fun D => Nonempty (CanonicalLinearStream A M K O interpret observe D))

theorem canonical_linear_stream_dimension_eq
    {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O}
    (hgen : Function.Surjective interpret) (hobserve : Function.Injective observe) :
    canonicalLinearStreamDimension A M K O interpret observe = linearCyclicDimension M K := by
  change minimumDimension _ = _
  rw [minimumDimension_congr (canonical_linear_stream_feasible_iff hgen)]
  exact canonical_linear_summary_dimension_eq hobserve

end Fugue
