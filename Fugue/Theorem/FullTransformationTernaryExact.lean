/-
# FullTransformationTernaryExact

The three-element prime field has one cubic exception at n=3. All other
point counts n≥2 attain the additive coefficient-rank construction.
-/

import Fugue.Theorem.FullTransformationCubicCounterexample

namespace Fugue

private theorem ternary_count_gap (n : ℕ) (hn : 4 ≤ n) :
    3 ^ (n ⌈/⌉ 2) < 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 5
    · interval_cases n <;> norm_num [Nat.ceilDiv_eq_add_pred_div]
    · have hm := ih (n - 2) (by omega) (by omega)
      have hceil : n ⌈/⌉ 2 = (n - 2) ⌈/⌉ 2 + 1 := by
        simp only [Nat.ceilDiv_eq_add_pred_div]
        omega
      calc
        3 ^ (n ⌈/⌉ 2) = 3 ^ ((n - 2) ⌈/⌉ 2 + 1) := by rw [hceil]
        _ = 3 ^ ((n - 2) ⌈/⌉ 2) * 3 := by rw [Nat.pow_succ]
        _ < 2 ^ (n - 2) * 4 := by
          have hp : 0 < 2 ^ (n - 2) := Nat.pow_pos (by decide : 0 < 2)
          nlinarith
        _ = 2 ^ n := by
          symm
          calc
            2 ^ n = 2 ^ ((n - 2) + 2) := by congr 1; omega
            _ = 2 ^ (n - 2) * 4 := by norm_num [Nat.pow_add]

private theorem ternary_pair_threshold {k d : ℕ} (hk : 3 ≤ k)
    (hd : (k + 1) ⌈/⌉ 2 + 1 ≤ d) :
    k * (k + 1) ≤ k * d + k.choose 2 := by
  have hfit : k + 1 ≤ 2 * ((k + 1) ⌈/⌉ 2) :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 2)).mp le_rfl
  have hd2 : k + 3 ≤ 2 * d := by omega
  have hmul := Nat.mul_le_mul_left k hd2
  have hpred : k - 1 + 1 = k := by omega
  have hc : 2 * k.choose 2 = k * (k - 1) := by
    simpa [Nat.descFactorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose k 2).symm
  nlinarith

private theorem ternary_large_dimension_lower_bound {n D : ℕ} (hn : 4 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) (ZMod 3) D) :
    (n - 1) * n + 1 ≤ D := by
  cases n with
  | zero => omega
  | succ k =>
    change k * (k + 1) + 1 ≤ D
    let A := linearCyclicModuleAction R
    let o : Fin k := ⟨0, by omega⟩
    let d := Module.finrank (ZMod 3) (TransformationCut.localImage A o)
    have hcount : 2 ^ (k + 1) ≤ 3 ^ d := by
      simpa [ZMod.card] using TransformationCut.localImage_card_bound A o R.v₀ R.cyclic
    have hd : (k + 1) ⌈/⌉ 2 + 1 ≤ d := by
      by_contra h
      have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
        (by omega : d ≤ (k + 1) ⌈/⌉ 2)
      have hg := ternary_count_gap (k + 1) hn
      exact (Nat.not_le_of_lt hg) (hcount.trans hp)
    have hor := full_transformation_reconstruction_or_pair_cost R o
      (by decide : (2 : ZMod 3) ≠ 0)
    rw [ternary_dissociated_rank_eq] at hor
    change ((k + 1 : WithTop ℕ) ≤ (d : WithTop ℕ) ∧ k * d + 1 ≤ D) ∨
      k * d + k.choose 2 + 1 ≤ D at hor
    rcases hor with ⟨hm, hb⟩ | hp
    · have hm' : k + 1 ≤ d := by exact_mod_cast hm
      have hmul := Nat.mul_le_mul_left k hm'
      omega
    · have ht := ternary_pair_threshold (by omega : 3 ≤ k) hd
      omega

theorem full_transformation_ternary_dimension_lower_bound_nonexception
    {n D : ℕ} (hn : 2 ≤ n) (hne : n ≠ 3)
    (R : LinearCyclicRep (Function.End (Fin n)) (ZMod 3) D) :
    (n - 1) * n + 1 ≤ D := by
  by_cases hlarge : 4 ≤ n
  · exact ternary_large_dimension_lower_bound hlarge R
  · have hn2 : n = 2 := by omega
    subst n
    obtain ⟨d, hc, hb⟩ := full_transformation_rank_two_capacity_bound (by decide : 2 ≤ 2) R
    norm_num [ZMod.card] at hc hb ⊢
    have hd : 2 ≤ d := by
      by_contra h
      have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : d ≤ 1)
      norm_num at hp
      omega
    omega

theorem full_transformation_ternary_linear_dimension_nonexception
    {n : ℕ} (hn : 2 ≤ n) (hne : n ≠ 3) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 3) =
      (((n - 1) * n + 1 : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · have hu := (full_transformation_capacity_boolean_dissociated_bracket (K := ZMod 3) hn).2
    rw [ternary_dissociated_rank_eq] at hu
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hu
  · apply le_minimumDimension_of_feasible_bound
    intro D hR
    obtain ⟨R⟩ := hR
    exact full_transformation_ternary_dimension_lower_bound_nonexception hn hne R

/-- Complete prime-field formula, including the nonlinear cubic exception. -/
theorem full_transformation_ternary_linear_dimension_exact {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 3) =
      ((if n = 3 then 6 else (n - 1) * n + 1 : ℕ) : WithTop ℕ) := by
  by_cases hn3 : n = 3
  · subst n
    simpa using full_transformation_three_ternary_linear_dimension_exact
  · simpa [hn3] using full_transformation_ternary_linear_dimension_nonexception hn hn3

theorem full_transformation_ternary_affine_dimension_exact {n : ℕ} (hn : 2 ≤ n) :
    affineCyclicDimension (Function.End (Fin n)) (ZMod 3) =
      ((if n = 3 then 5 else (n - 1) * n : ℕ) : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := ZMod 3) hn
  apply (WithTop.add_right_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp
  calc
    affineCyclicDimension (Function.End (Fin n)) (ZMod 3) + 1 =
        linearCyclicDimension (Function.End (Fin n)) (ZMod 3) := hgap.symm
    _ = ((if n = 3 then 6 else (n - 1) * n + 1 : ℕ) : WithTop ℕ) :=
      full_transformation_ternary_linear_dimension_exact hn
    _ = ((if n = 3 then 5 else (n - 1) * n : ℕ) : WithTop ℕ) + 1 := by
      split_ifs
      · norm_num
      · simp

end Fugue
