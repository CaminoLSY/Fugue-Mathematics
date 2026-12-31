/-
# F7Capacity: an exact vector-weight checkpoint over F7

The rank-two counting obstruction and an explicit seven-weight dissociated
family meet at dimension three over `ZMod 7`.  This closes the `F_7, n=7`
checkpoint without assuming the universal dissociated-rank converse.
-/

import Fugue.Theorem.DissociatedRankCapacity

namespace Fugue

open scoped BigOperators

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def sevenWeights : Fin 7 → (Fin 3 → ZMod 7) :=
  ![![6, 2, 6], ![5, 5, 5], ![0, 0, 5], ![0, 2, 5],
    ![0, 2, 1], ![2, 6, 4], ![5, 0, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem seven_dissociated_weights : HasDistinctSubsetSums sevenWeights := by
  change Function.Injective (fun s : Finset (Fin 7) =>
    ∑ i ∈ s, sevenWeights i)
  decide

/-- The Boolean cube also first fits in three coordinates over `𝔽₇`. -/
theorem boolean_code_rank_seven_eq_three :
    booleanCodeRank (ZMod 7) 7 = (3 : WithTop ℕ) := by
  apply booleanCodeRank_eq_coe_of_card_bounds <;> norm_num [ZMod.card]

/-- The explicit seven-weight family and the Boolean threshold meet at the
same coefficient rank. -/
theorem dissociated_rank_seven_eq_three :
    dissociatedRank (ZMod 7) 7 = (3 : WithTop ℕ) := by
  apply le_antisymm
  · apply minimumDimension_le_of_feasible (d := 3)
    exact ⟨sevenWeights, seven_dissociated_weights⟩
  · have h := booleanCodeRank_le_dissociatedRank (K := ZMod 7) 7
    rw [boolean_code_rank_seven_eq_three] at h
    exact h

/-- The `𝔽₇,n=7` checkpoint is another direct instance of the generic
β=μ capacity-collapse theorem. -/
theorem full_transformation_seven_capacity_via_rank_collapse :
    linearCyclicDimension (Function.End (Fin 7)) (ZMod 7) =
      (((7 - 1) * 3 + 1 : ℕ) : WithTop ℕ) := by
  have hEq : booleanCodeRank (ZMod 7) 7 = dissociatedRank (ZMod 7) 7 := by
    rw [boolean_code_rank_seven_eq_three, dissociated_rank_seven_eq_three]
  have h := full_transformation_capacity_eq_of_booleanCodeRank_eq_dissociatedRank
    (K := ZMod 7) (n := 7) (by decide : 2 ≤ 7) hEq
  rw [dissociated_rank_seven_eq_three] at h
  norm_num [Nat.cast_add, Nat.cast_mul, add_comm] at h ⊢
  exact h

theorem full_transformation_seven_linear_dimension_lower_bound {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 7)) (ZMod 7) D) : 19 ≤ D := by
  obtain ⟨d, hd, hdim⟩ :=
    full_transformation_rank_two_capacity_bound (K := ZMod 7) (n := 7)
      (D := D) (by decide : 2 ≤ 7) R
  have hd' : 2 ^ 7 ≤ 7 ^ d := by
    simpa only [ZMod.card] using hd
  have hthree : 3 ≤ d := by
    by_contra h
    have hsmall : d ≤ 2 := by omega
    have hp : 7 ^ d ≤ 7 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 7) hsmall
    have : 128 ≤ 49 := by
      norm_num at hd'
      exact hd'.trans hp
    omega
  norm_num at hdim ⊢
  omega

theorem full_transformation_seven_linear_dimension :
    linearCyclicDimension (Function.End (Fin 7)) (ZMod 7) = (19 : WithTop ℕ) := by
  have h := full_transformation_linear_dimension_eq_of_vector_weight_count
    (K := ZMod 7) (n := 7) (m := 3) (by decide : 2 ≤ 7)
    sevenWeights seven_dissociated_weights (by norm_num [ZMod.card])
  simpa using h

end Fugue
