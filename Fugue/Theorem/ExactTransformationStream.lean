/-
# ExactTransformationStream: bounds without canonical histories

The counting lower bound and the canonical construction give an interval.
They do not identify its endpoints or extend the canonical quadratic lower
bound to arbitrary history-dependent streams.
-/

import Fugue.Theorem.ExactLinearStream
import Fugue.Theorem.CanonicalTransformationCapacity

namespace Fugue

private noncomputable instance {I : Type*} [Fintype I] : Fintype (Function.End I) := by
  classical
  exact inferInstanceAs (Fintype (I → I))

theorem exact_transformation_stream_card_bound
    {A K : Type*} [Field K] [Fintype K] {n D : ℕ}
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D) :
    n ^ n ≤ Fintype.card K ^ D := by
  have hcard : Fintype.card (Function.End (Fin n)) = n ^ n := by
    let e : Function.End (Fin n) ≃ (Fin n → Fin n) :=
      { toFun := fun f => f, invFun := fun f => f,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  simpa only [hcard] using S.card_bound hgen (fun _ _ h => h)

theorem exact_transformation_five_nine_lower_bound
    {A : Type*} {D : ℕ}
    {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id D) : 13 ≤ D := by
  have hcard := exact_transformation_stream_card_bound hgen S
  simp only [ZMod.card] at hcard
  by_contra h
  have hpow : 5 ^ D ≤ 5 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
  have hnum := hcard.trans hpow
  norm_num at hnum

theorem exact_transformation_five_extension_dimension_upper_bound
    {A K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ} (hn : 2 ≤ n)
    (interpret : FreeMonoid A →* Function.End (Fin n)) :
    exactLinearStreamDimension A (Function.End (Fin n)) K (Fin n → Fin n) interpret id ≤
      (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 : ℕ) : WithTop ℕ) := by
  exact (exact_stream_dimension_le_linear interpret id).trans_eq
    (full_transformation_five_extension_linear_dimension_exact hn)

/-- The initial counting interval for a fixed surjective generating
interpretation. ExactTransformationRankChain proves a stronger lower bound.
No equality with 41 is asserted for this model. -/
theorem exact_transformation_five_nine_dimension_bounds
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    (13 : WithTop ℕ) ≤
        exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
          (Fin 9 → Fin 9) interpret id ∧
      exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
          (Fin 9 → Fin 9) interpret id ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D h
    obtain ⟨S⟩ := h
    exact exact_transformation_five_nine_lower_bound hgen S
  · exact (exact_stream_dimension_le_linear interpret id).trans_eq
      full_transformation_five_nine_linear_dimension_exact

end Fugue
