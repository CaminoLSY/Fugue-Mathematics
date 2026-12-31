/-
# StreamBoundaryWitnesses: model boundaries for the exact linear stream results

The nine-point lower bound is stated for a surjective word interpretation.
This module records two durable boundary witnesses: arbitrary linear coordinate
changes preserve exactness, while a non-surjective identity-only interpretation
has a zero-dimensional exact stream despite the same state set, coefficient field
and identity observation.
-/

import Fugue.Theorem.ExactLinearStream

namespace Fugue

local instance streamBoundaryPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Re-express an exact linear stream in linearly equivalent coordinates.
The initial state, every update and the decoder are transported together. -/
noncomputable def ExactLinearStream.transport
    {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O}
    {D E : ℕ} (S : ExactLinearStream A M K O interpret observe D)
    (e : (Fin D → K) ≃ₗ[K] (Fin E → K)) :
    ExactLinearStream A M K O interpret observe E where
  initial := e S.initial
  step a := e.toLinearMap ∘ₗ (S.step a).comp e.symm.toLinearMap
  decode := fun y => S.decode (e.symm y)
  exact_observation := by
    intro w
    have hstate : (FreeMonoid.lift
        (fun a : A => e.toLinearMap ∘ₗ (S.step a).comp e.symm.toLinearMap)) w
        (e S.initial) = e ((FreeMonoid.lift S.step) w S.initial) := by
      induction w using FreeMonoid.recOn with
      | one => rfl
      | of_mul a w ih =>
          rw [map_mul, FreeMonoid.lift_eval_of, map_mul, FreeMonoid.lift_eval_of]
          change e (S.step a (e.symm ((FreeMonoid.lift
            (fun b : A => e.toLinearMap ∘ₗ (S.step b).comp e.symm.toLinearMap)) w
              (e S.initial)))) = e (S.step a ((FreeMonoid.lift S.step) w S.initial))
          rw [ih, e.symm_apply_apply]
    change S.decode (e.symm ((FreeMonoid.lift
      (fun a : A => e.toLinearMap ∘ₗ (S.step a).comp e.symm.toLinearMap)) w
        (e S.initial))) = observe (interpret w)
    rw [hstate, e.symm_apply_apply]
    exact S.exact_observation w

/-- The transported stream reaches exactly the linearly changed state at every word. -/
theorem ExactLinearStream.transport_state
    {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O}
    {D E : ℕ} (S : ExactLinearStream A M K O interpret observe D)
    (e : (Fin D → K) ≃ₗ[K] (Fin E → K)) (w : FreeMonoid A) :
    (ExactLinearStream.transport S e).state w = e (S.state w) := by
  change (FreeMonoid.lift
    (fun a : A => e.toLinearMap ∘ₗ (S.step a).comp e.symm.toLinearMap)) w
      (e S.initial) = e ((FreeMonoid.lift S.step) w S.initial)
  induction w using FreeMonoid.recOn with
  | one => rfl
  | of_mul a w ih =>
      rw [map_mul, FreeMonoid.lift_eval_of, map_mul, FreeMonoid.lift_eval_of]
      change e (S.step a (e.symm ((FreeMonoid.lift
        (fun b : A => e.toLinearMap ∘ₗ (S.step b).comp e.symm.toLinearMap)) w
          (e S.initial)))) = e (S.step a ((FreeMonoid.lift S.step) w S.initial))
      rw [ih, e.symm_apply_apply]

/-- The transported decoder recovers the transported state and keeps every word readout. -/
theorem ExactLinearStream.transport_decode
    {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O}
    {D E : ℕ} (S : ExactLinearStream A M K O interpret observe D)
    (e : (Fin D → K) ≃ₗ[K] (Fin E → K)) (w : FreeMonoid A) :
    (ExactLinearStream.transport S e).decode ((ExactLinearStream.transport S e).state w) =
      S.decode (S.state w) := by
  change S.decode (e.symm ((ExactLinearStream.transport S e).state w)) = S.decode (S.state w)
  rw [ExactLinearStream.transport_state]
  exact congrArg S.decode (e.symm_apply_apply (S.state w))

/-- Identity-only word interpretation on nine points. -/
def identityOnlyNineInterpretation : FreeMonoid (Fin 1) →* Function.End (Fin 9) :=
  FreeMonoid.lift (fun _ => 1)

/-- Every word has the identity semantics under the identity-only interpretation. -/
theorem identityOnlyNineInterpretation_eq_one (w : FreeMonoid (Fin 1)) :
    identityOnlyNineInterpretation w = 1 := by
  induction w using FreeMonoid.recOn with
  | one => rfl
  | of_mul a w ih =>
      rw [map_mul, ih]
      simp [identityOnlyNineInterpretation]

/-- Every transformation is attained by the identity-only stream's decoder
value, so its image is a single semantics despite a nine-point output type. -/
theorem identityOnlyNineInterpretation_range :
    Set.range identityOnlyNineInterpretation = {1} := by
  ext f
  constructor
  · rintro ⟨w, rfl⟩
    simp [identityOnlyNineInterpretation_eq_one]
  · intro hf
    have hf' : f = 1 := by simpa using hf
    subst f
    exact ⟨1, map_one identityOnlyNineInterpretation⟩

/-- The identity-only interpretation is not surjective. -/
theorem identityOnlyNineInterpretation_not_surjective :
    ¬ Function.Surjective identityOnlyNineInterpretation := by
  intro h
  obtain ⟨w, hw⟩ := h (Function.const (Fin 9) (0 : Fin 9))
  have hconst : identityOnlyNineInterpretation w = Function.const (Fin 9) (0 : Fin 9) := hw
  rw [identityOnlyNineInterpretation_eq_one] at hconst
  have hpoint := congrFun hconst (1 : Fin 9)
  change (1 : Fin 9) = 0 at hpoint
  exact absurd hpoint (by decide)

/-- The exact stream with empty state space for the identity-only nine-point task. -/
def identityOnlyNineZeroDimStream :
    ExactLinearStream (Fin 1) (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9)
      identityOnlyNineInterpretation id 0 where
  initial := fun i => i.elim0
  step _ := 0
  decode := fun _ => (1 : Function.End (Fin 9))
  exact_observation w := by
    rw [identityOnlyNineInterpretation_eq_one]
    rfl

/-- Without the surjectivity hypothesis, the nine-point identity-observation task
has an exact zero-dimensional stream. -/
theorem identityOnlyNine_exact_dimension_zero :
    exactLinearStreamDimension (Fin 1) (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9)
      identityOnlyNineInterpretation id = 0 := by
  apply le_antisymm
  · exact minimumDimension_le_of_feasible ⟨identityOnlyNineZeroDimStream⟩
  · exact bot_le

end Fugue
