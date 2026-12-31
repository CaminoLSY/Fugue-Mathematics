/-
# FullTransformationFiveExact

The binary defect cost and signed cost determine the cyclic capacity over
every finite extension of F₅.  Point counts and extension degrees are both
arbitrary; the local coefficient rank is the additive rank, not Boolean rank.
-/

import Fugue.Theorem.FullTransformationReconstruction

namespace Fugue

open scoped BigOperators



private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_pair_threshold {k d D : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hD : D < k * ((k + 1) ⌈/⌉ 2) + 1) :
    D < k * d + k.choose 2 + 1 := by
  have hm : 2 * ((k + 1) ⌈/⌉ 2) ≤ k + 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hmk := Nat.mul_le_mul_left k hm
  have hdk := Nat.mul_le_mul_left k hd
  have hpred : k - 1 + 1 = k := by omega
  have hc : k * (k - 1) < 2 * (k.choose 2 + 1) := by
    rw [Nat.choose_two_right]
    omega
  have hb : k * ((k + 1) ⌈/⌉ 2) ≤ k * d + k.choose 2 := by
    nlinarith
  omega

private theorem five_extension_pair_threshold {k r d D : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hD : D < k * ((k + 1) ⌈/⌉ (2 * r)) + 1) :
    D < k * d + k.choose 2 + 1 := by
  have hrpos : 0 < 2 * r := by omega
  have hfit : k + 1 ≤ 4 * ((k + 1) ⌈/⌉ 4) :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mp le_rfl
  have hmul := Nat.mul_le_mul_right ((k + 1) ⌈/⌉ 4) (by omega : 4 ≤ 2 * r)
  have hm : (k + 1) ⌈/⌉ (2 * r) ≤ (k + 1) ⌈/⌉ 4 :=
    (ceilDiv_le_iff_le_mul hrpos).mpr (by omega)
  have hfour : 2 * ((k + 1) ⌈/⌉ 4) ≤ k := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hmk := Nat.mul_le_mul_left k (by omega : 2 * ((k + 1) ⌈/⌉ (2 * r)) ≤ k)
  have hdk := Nat.mul_le_mul_left k hd
  have hpred : k - 1 + 1 = k := by omega
  have hc : k * (k - 1) < 2 * (k.choose 2 + 1) := by
    rw [Nat.choose_two_right]
    omega
  have hb : k * ((k + 1) ⌈/⌉ (2 * r)) ≤ k * d + k.choose 2 := by nlinarith
  omega

private theorem five_extension_dimension_lower_bound_of_two_le_tail
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {k D : ℕ} (hk : 2 ≤ k)
    (R : LinearCyclicRep (Function.End (Fin (k + 1))) K D) :
    k * ((k + 1) ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 ≤ D := by
  classical
  let r := Module.finrank (ZMod 5) K
  have hr : 0 < r := Module.finrank_pos (R := ZMod 5) (M := K)
  have hrpos : 0 < 2 * r := by omega
  change k * ((k + 1) ⌈/⌉ (2 * r)) + 1 ≤ D
  by_contra hn
  have hD : D < k * ((k + 1) ⌈/⌉ (2 * r)) + 1 := by omega
  let A := linearCyclicModuleAction R
  let o : Fin k := ⟨0, by omega⟩
  let U := TransformationCut.localImage A o
  let d := Module.finrank K U
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    have hz' : algebraMap (ZMod 5) K (2 : ZMod 5) = algebraMap (ZMod 5) K 0 := by
      simpa only [map_ofNat, map_zero] using hz
    exact (by decide : (2 : ZMod 5) ≠ 0) ((algebraMap (ZMod 5) K).injective hz')
  obtain ⟨hc, hb⟩ := full_transformation_signed_capacity_bound R o h2
  have hcount : 2 ^ (k + 1) ≤ Fintype.card K ^ d := hc
  have hbase : k * d + 1 ≤ D := by
    change k * d + k.choose 2 * Module.finrank K (TransformationCut.positiveImage A o) +
      1 ≤ D at hb
    omega
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    norm_num [hd0] at hcount
  have hgap : D < k * d + k.choose 2 + 1 := by
    by_cases hr1 : r = 1
    · have hcard : Fintype.card K = 5 := by
        have hcard := Module.card_eq_pow_finrank (K := ZMod 5) (V := K)
        have hc5 : Fintype.card K = 5 ^ r := by simpa [ZMod.card] using hcard
        simpa [hr1] using hc5
      have hd2 : 2 ≤ d := by
        by_contra h
        have hp := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : d ≤ 1)
        have hq := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k + 1)
        rw [hcard] at hcount
        norm_num at hp hq
        omega
      apply five_pair_threshold hk hd2
      simpa [hr1] using hD
    · exact five_extension_pair_threshold hk (by omega) hd hD
  have hw₀ : A TransformationCut.zeroMap R.v₀ ≠ 0 :=
    TransformationCut.linearCyclic_zeroMap_ne_zero R o
  have hgapV : Module.finrank K (Fin D → K) <
      k * Module.finrank K (TransformationCut.localImage A o) + k.choose 2 + 1 := by
    simpa [Module.finrank_pi_fintype, A, U, d] using hgap
  have hm := TransformationCut.low_dimension_dissociatedRank_bound A o R.v₀ R.cyclic
    hw₀ h2 hgapV
  rw [dissociated_rank_five_extension_eq_ceilDiv] at hm
  have hmd : (k + 1) ⌈/⌉ (2 * r) ≤ d := by exact_mod_cast hm
  have hmul := Nat.mul_le_mul_left k hmd
  omega
/-- The exact additive lower bound holds over every finite extension of `F₅`. -/
theorem full_transformation_five_extension_dimension_lower_bound_exact
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) :
    (n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 ≤ D := by
  cases n with
  | zero => omega
  | succ k =>
    by_cases hk : 2 ≤ k
    · simpa only [Nat.add_sub_cancel] using
        five_extension_dimension_lower_bound_of_two_le_tail hk R
    · have hk1 : k = 1 := by omega
      subst k
      have hr : 0 < 2 * Module.finrank (ZMod 5) K :=
        Nat.mul_pos (by decide) (Module.finrank_pos (R := ZMod 5) (M := K))
      have hm : 2 ⌈/⌉ (2 * Module.finrank (ZMod 5) K) ≤ 1 :=
        (ceilDiv_le_iff_le_mul hr).mpr (by
          have ht := Module.finrank_pos (R := ZMod 5) (M := K)
          omega)
      have hnat := full_transformation_linear_dimension_lower_bound (by decide : 2 ≤ 2) R
      norm_num at hn ⊢
      omega

theorem full_transformation_five_extension_linear_dimension_exact
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · have hu := (full_transformation_capacity_boolean_dissociated_bracket (K := K) hn).2
    rw [dissociated_rank_five_extension_eq_ceilDiv] at hu
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hu
  · apply le_minimumDimension_of_feasible_bound
    intro D hR
    obtain ⟨R⟩ := hR
    exact full_transformation_five_extension_dimension_lower_bound_exact hn R

theorem full_transformation_five_extension_affine_dimension_exact
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ} (hn : 2 ≤ n) :
    affineCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) : ℕ) : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := K) hn
  apply (WithTop.add_right_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp
  calc
    affineCyclicDimension (Function.End (Fin n)) K + 1 =
        linearCyclicDimension (Function.End (Fin n)) K := hgap.symm
    _ = (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 : ℕ) : WithTop ℕ) :=
      full_transformation_five_extension_linear_dimension_exact hn
    _ = (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) : ℕ) : WithTop ℕ) + 1 := by simp

/-- Every cyclic linear representation of `T_n/F₅` satisfies the additive
weight lower bound, including point counts where Boolean counting is weaker. -/
theorem full_transformation_five_dimension_lower_bound_exact {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) (ZMod 5) D) :
    (n - 1) * (n ⌈/⌉ 2) + 1 ≤ D := by
  simpa using full_transformation_five_extension_dimension_lower_bound_exact hn R

/-- The complete five-field capacity formula for every `n ≥ 2`. -/
theorem full_transformation_five_linear_dimension_exact {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 5) =
      (((n - 1) * (n ⌈/⌉ 2) + 1 : ℕ) : WithTop ℕ) := by
  simpa using full_transformation_five_extension_linear_dimension_exact (K := ZMod 5) hn

theorem full_transformation_five_affine_dimension_exact {n : ℕ} (hn : 2 ≤ n) :
    affineCyclicDimension (Function.End (Fin n)) (ZMod 5) =
      (((n - 1) * (n ⌈/⌉ 2) : ℕ) : WithTop ℕ) := by
  simpa using full_transformation_five_extension_affine_dimension_exact (K := ZMod 5) hn

theorem full_transformation_five_galois_linear_dimension_exact
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    linearCyclicDimension (Function.End (Fin n)) (GaloisField 5 r) =
      (((n - 1) * (n ⌈/⌉ (2 * r)) + 1 : ℕ) : WithTop ℕ) := by
  let : Fintype (GaloisField 5 r) := Fintype.ofFinite _
  simpa only [GaloisField.finrank 5 hr] using
    full_transformation_five_extension_linear_dimension_exact (K := GaloisField 5 r) hn

theorem full_transformation_five_galois_affine_dimension_exact
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    affineCyclicDimension (Function.End (Fin n)) (GaloisField 5 r) =
      (((n - 1) * (n ⌈/⌉ (2 * r)) : ℕ) : WithTop ℕ) := by
  let : Fintype (GaloisField 5 r) := Fintype.ofFinite _
  simpa only [GaloisField.finrank 5 hr] using
    full_transformation_five_extension_affine_dimension_exact (K := GaloisField 5 r) hn

end Fugue



