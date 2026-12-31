/-
# DissociatedRankCapacity

The shared-total construction naturally factors through the minimum dimension
needed to place `n` subset-sum-distinct weights in a coefficient space.  This
file exposes that invariant and its construction upper bound. The cubic
counterexample in `FullTransformationCubicCounterexample` shows that arbitrary
cyclic representations can beat the additive construction.
-/

import Fugue.Theorem.FullTransformationBinaryExact

namespace Fugue

open scoped BigOperators

/-- Minimum coefficient-space dimension supporting `n` dissociated weights. -/
noncomputable def dissociatedRank (K : Type*) [Field K] (n : ℕ) : WithTop ℕ :=
  minimumDimension (fun d =>
    ∃ w : Fin n → (Fin d → K), HasDistinctSubsetSums w)

/-!
The rank-two obstruction sees a weaker object than a dissociated family: it
only asks for an injective encoding of the Boolean cube into the coefficient
space.  Naming that invariant makes the remaining gap precise.  A Boolean
code may use arbitrary coordinates; it need not be a subset-sum code.
-/

/-- Minimum coefficient-space dimension supporting an injective Boolean code. -/
noncomputable def booleanCodeRank (K : Type*) [Field K] [Fintype K] (n : ℕ) : WithTop ℕ :=
  minimumDimension (fun d => Nonempty ((Fin n → Bool) ↪ (Fin d → K)))

/-- Cardinal characterization of the Boolean-code rank. -/
theorem booleanCodeRank_le_iff_card
    {K : Type*} [Field K] [Fintype K] (n d : ℕ) :
    booleanCodeRank K n ≤ (d : WithTop ℕ) ↔
      2 ^ n ≤ Fintype.card K ^ d := by
  constructor
  · intro h
    obtain ⟨k, hkd, hk⟩ := (minimumDimension_le_coe_iff.mp h)
    obtain ⟨e⟩ := hk
    have hcard := Fintype.card_le_of_embedding e
    have hcard' : 2 ^ n ≤ Fintype.card K ^ k := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    have hpow : Fintype.card K ^ k ≤ Fintype.card K ^ d := by
      exact Nat.pow_le_pow_right (Fintype.card_pos : 0 < Fintype.card K) hkd
    exact hcard'.trans hpow
  · intro h
    apply minimumDimension_le_of_feasible (d := d)
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_fun, Fintype.card_fin] using h

/-!
The preceding one-sided characterization can be sharpened to an exact
integer threshold.  This is the form needed when the Boolean rank is to be
compared with a separately computed dissociated rank: one cardinal inequality
fits in `d` coordinates, while the strict inequality below rules out `d-1`.
-/

/-- Exact Boolean-code rank from the two adjacent cardinal thresholds. -/
theorem booleanCodeRank_eq_coe_of_card_bounds
    {K : Type*} [Field K] [Fintype K] {n d : ℕ}
    (hlo : 2 ^ n ≤ Fintype.card K ^ d)
    (hhi : Fintype.card K ^ (d - 1) < 2 ^ n) :
    booleanCodeRank K n = (d : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_fun, Fintype.card_fin] using hlo
  · intro k hk hcode
    have hkd : k ≤ d - 1 := by omega
    obtain ⟨e⟩ := hcode
    have hcard := Fintype.card_le_of_embedding e
    have hcard' : 2 ^ n ≤ Fintype.card K ^ k := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    have hpow : Fintype.card K ^ k ≤ Fintype.card K ^ (d - 1) := by
      exact Nat.pow_le_pow_right (Fintype.card_pos : 0 < Fintype.card K) hkd
    exact (Nat.not_le_of_lt hhi) (hcard'.trans hpow)

private lemma bool_subset_sum_injective
    {K : Type*} [AddCommMonoid K] {n d : ℕ}
    (w : Fin n → (Fin d → K)) (hw : HasDistinctSubsetSums w) :
    Function.Injective (fun f : Fin n → Bool =>
      ∑ i, if f i then w i else 0) := by
  classical
  intro f g hfg
  let sf : Finset (Fin n) := Finset.univ.filter (fun i => f i)
  let sg : Finset (Fin n) := Finset.univ.filter (fun i => g i)
  have hsum : (∑ i ∈ sf, w i) = (∑ i ∈ sg, w i) := by
    simpa [sf, sg, Finset.sum_filter] using hfg
  have hst : sf = sg := hw hsum
  funext i
  have hi := congrArg (fun s : Finset (Fin n) => i ∈ s) hst
  simpa [sf, sg] using hi

/-- Every dissociated family supplies a Boolean code of the same dimension. -/
theorem boolean_code_rank_le_of_dissociated_weights
    {K : Type*} [Field K] [Fintype K] {n d : ℕ}
    (w : Fin n → (Fin d → K)) (hw : HasDistinctSubsetSums w) :
    booleanCodeRank K n ≤ (d : WithTop ℕ) := by
  apply minimumDimension_le_of_feasible
  exact ⟨⟨_, bool_subset_sum_injective w hw⟩⟩

/-- The Boolean-code rank is always no larger than the dissociated rank. -/
theorem booleanCodeRank_le_dissociatedRank
    {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    booleanCodeRank K n ≤ dissociatedRank K n := by
  unfold booleanCodeRank dissociatedRank
  apply minimumDimension_mono
  intro d hd
  obtain ⟨w, hw⟩ := hd
  exact ⟨⟨_, bool_subset_sum_injective w hw⟩⟩

/-- The Boolean cube for `n = 9` first fits in four coordinates over `𝔽₅`.

This is the cardinal obstruction underlying the lower endpoint `33` in the
`T₉/𝔽₅` capacity interval.  It is deliberately stated for the Boolean-code
invariant, before imposing the additive subset-sum structure.
-/
theorem booleanCodeRank_zmod5_nine [Fact (Nat.Prime 5)] :
    booleanCodeRank (ZMod 5) 9 = (4 : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · apply Function.Embedding.nonempty_of_card_le
    norm_num [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · intro k hk hcode
    have hk3 : k ≤ 3 := Nat.le_of_lt_succ (by simpa using hk)
    have hpow : 5 ^ k ≤ 5 ^ 3 := by
      exact Nat.pow_le_pow_right (by decide : 0 < 5) hk3
    obtain ⟨e⟩ := hcode
    have hcard := Fintype.card_le_of_embedding e
    norm_num [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
    omega

/-- The rank-two obstruction factors through the Boolean-code invariant. -/
theorem full_transformation_boolean_code_rank_certificate
    {K : Type*} [Field K] [Fintype K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) :
    ∃ d : ℕ, booleanCodeRank K n ≤ (d : WithTop ℕ) ∧
      (n - 1) * d + 1 ≤ D := by
  obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound hn R
  exact ⟨d, (booleanCodeRank_le_iff_card n d).mpr hd, hdim⟩

/-- Numeric form of the Boolean-code lower bound for the full transformation
monoid.  The additive invariant `dissociatedRank` may be strictly larger. -/
theorem full_transformation_boolean_code_rank_lower_bound
    {K : Type*} [Field K] [Fintype K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) :
    ((n - 1 : ℕ) : WithTop ℕ) * booleanCodeRank K n + 1 ≤ (D : WithTop ℕ) := by
  obtain ⟨d, hd, hdim⟩ := full_transformation_boolean_code_rank_certificate hn R
  have hmul := mul_le_mul_of_nonneg_left hd (by positivity :
    (0 : WithTop ℕ) ≤ ((n - 1 : ℕ) : WithTop ℕ))
  have hadd := add_le_add_right hmul 1
  have hdim' : (((n - 1) * d + 1 : ℕ) : WithTop ℕ) ≤ (D : WithTop ℕ) := by
    exact_mod_cast hdim
  have hdim'' : ((n - 1 : ℕ) : WithTop ℕ) * (d : WithTop ℕ) + 1 ≤
      (D : WithTop ℕ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using hdim'
  simpa [add_comm] using (hadd.trans (by simpa [add_comm] using hdim''))

/-- Universal bracket: Boolean codes give the lower end and dissociated
weights give the upper end. The upper endpoint need not be sharp; the pair
bound in `FullTransformationReconstruction` constrains this gap further. -/
theorem full_transformation_capacity_boolean_dissociated_bracket
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : WithTop ℕ) * booleanCodeRank K n + 1 ≤
        linearCyclicDimension (Function.End (Fin n)) K ∧
      linearCyclicDimension (Function.End (Fin n)) K ≤
        ((n - 1 : ℕ) : WithTop ℕ) * dissociatedRank K n + 1 := by
  classical
  constructor
  · change ((n - 1 : ℕ) : WithTop ℕ) * booleanCodeRank K n + 1 ≤
      minimumDimension (fun D =>
        Nonempty (LinearCyclicRep (Function.End (Fin n)) K D))
    have hw : HasDistinctSubsetSums (Pi.basisFun K (Fin n)) :=
      distinct_subset_sums_of_linearIndependent _
        (Pi.basisFun K (Fin n)).linearIndependent
    have hfeasR : ∃ D, Nonempty (LinearCyclicRep (Function.End (Fin n)) K D) :=
      ⟨(n - 1) * n + 1,
        full_transformation_vector_weight_cyclic_exists hn
          (Pi.basisFun K (Fin n)) hw⟩
    rw [minimumDimension_of_exists hfeasR]
    obtain ⟨R⟩ := Nat.find_spec hfeasR
    exact full_transformation_boolean_code_rank_lower_bound hn R
  · have hfeas : ∃ d, ∃ w : Fin n → (Fin d → K), HasDistinctSubsetSums w := by
      refine ⟨n, Pi.basisFun K (Fin n), ?_⟩
      exact distinct_subset_sums_of_linearIndependent _
        (Pi.basisFun K (Fin n)).linearIndependent
    rw [dissociatedRank, minimumDimension_of_exists hfeas]
    let d₀ : ℕ := @Nat.find
      (fun d => ∃ w : Fin n → (Fin d → K), HasDistinctSubsetSums w)
      (fun d => Classical.propDecidable _) hfeas
    obtain ⟨w, hw⟩ := @Nat.find_spec
      (fun d => ∃ w : Fin n → (Fin d → K), HasDistinctSubsetSums w)
      (fun d => Classical.propDecidable _) hfeas
    have hupper : linearCyclicDimension (Function.End (Fin n)) K ≤
        (((n - 1) * d₀ + 1 : ℕ) : WithTop ℕ) :=
      minimumDimension_le_of_feasible
        (full_transformation_vector_weight_cyclic_exists hn w hw)
    simpa [Nat.cast_add, Nat.cast_mul, add_comm] using hupper

/-- If arbitrary Boolean codes and additive subset-sum codes have the same
coefficient rank, the full transformation capacity is exact. -/
theorem full_transformation_capacity_eq_of_booleanCodeRank_eq_dissociatedRank
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 2 ≤ n)
    (hEq : booleanCodeRank K n = dissociatedRank K n) :
    linearCyclicDimension (Function.End (Fin n)) K =
      ((n - 1 : ℕ) : WithTop ℕ) * dissociatedRank K n + 1 := by
  have hbr := full_transformation_capacity_boolean_dissociated_bracket
    (K := K) hn
  rw [hEq] at hbr
  exact le_antisymm hbr.2 hbr.1

theorem dissociatedRank_le_n (K : Type*) [Field K] (n : ℕ) :
    dissociatedRank K n ≤ (n : WithTop ℕ) := by
  apply minimumDimension_le_of_feasible
  refine ⟨Pi.basisFun K (Fin n), ?_⟩
  exact distinct_subset_sums_of_linearIndependent _
    (Pi.basisFun K (Fin n)).linearIndependent

/-- Every dissociated weight certificate gives a cyclic representation at the
shared-total dimension. Other separating representations can use less space. -/
theorem full_transformation_linear_dimension_le_of_dissociated_weights
    {K : Type*} [Field K] {n d : ℕ} (hn : 2 ≤ n)
    (w : Fin n → (Fin d → K)) (hw : HasDistinctSubsetSums w) :
    linearCyclicDimension (Function.End (Fin n)) K ≤
      (((n - 1) * d + 1 : ℕ) : WithTop ℕ) := by
  exact minimumDimension_le_of_feasible
    (full_transformation_vector_weight_cyclic_exists hn w hw)

/-!
The rank-two counting obstruction closes the gap whenever the proposed
coefficient dimension is already counting-tight.  This is the reusable exact
certificate behind the `F₇,n=7` checkpoint; it does not assume the open
converse for arbitrary representations.
-/
theorem full_transformation_linear_dimension_eq_of_vector_weight_count
    {K : Type*} [Field K] [Fintype K] {n m : ℕ} (hn : 2 ≤ n)
    (w : Fin n → (Fin m → K)) (hw : HasDistinctSubsetSums w)
    (hstrict : Fintype.card K ^ (m - 1) < 2 ^ n) :
    linearCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * m + 1 : ℕ) : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · exact full_transformation_vector_weight_cyclic_exists hn w hw
  · intro D hD hR
    obtain ⟨R⟩ := hR
    obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound hn R
    have hmd : m ≤ d := by
      by_contra h
      have hdm : d ≤ m - 1 := by omega
      have hp := Nat.pow_le_pow_right (Fintype.card_pos : 0 < Fintype.card K) hdm
      exact (Nat.not_le_of_lt hstrict) (hd.trans hp)
    have hb := (Nat.add_le_add_right (Nat.mul_le_mul_left (n - 1) hmd) 1).trans hdim
    exact (Nat.not_le_of_gt hD) hb

end Fugue
