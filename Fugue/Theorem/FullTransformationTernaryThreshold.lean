/-
# FullTransformationTernaryThreshold

Over the three-element prime field, all nonzero coefficients are signs.
Dissociation therefore equals prime-field independence. Larger odd primes
do not share this equivalence.
-/

import Fugue.Theorem.FullTransformationScalarExtension

namespace Fugue

open scoped BigOperators

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma ternary_sign_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
  exact h a

theorem ternary_distinct_subset_sums_iff_linearIndependent
    {I V : Type*} [Fintype I] [AddCommGroup V] [Module (ZMod 3) V] (w : I → V) :
    HasDistinctSubsetSums w ↔ LinearIndependent (ZMod 3) w := by
  classical
  constructor
  · intro hw
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let s := Finset.univ.filter (fun j : I => c j = 1)
    let t := Finset.univ.filter (fun j : I => c j = -1)
    have he (j : I) : c j • w j =
        (if c j = 1 then w j else 0) - (if c j = -1 then w j else 0) := by
      rcases ternary_sign_cases (c j) with hj | hj | hj <;>
        simp [hj, show (1 : ZMod 3) ≠ -1 by decide,
          show (-1 : ZMod 3) ≠ 1 by decide]
    simp_rw [he] at hc
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hc
    have hst : s = t := hw (sub_eq_zero.mp hc)
    have hnot1 : c i ≠ 1 := by
      intro hi
      have hmem : i ∈ s := by simp [s, hi]
      rw [hst] at hmem
      have hminus : c i = -1 := (Finset.mem_filter.mp hmem).2
      exact (by decide : (1 : ZMod 3) ≠ -1) (hi.symm.trans hminus)
    have hnotneg : c i ≠ -1 := by
      intro hi
      have hmem : i ∈ t := by simp [t, hi]
      rw [← hst] at hmem
      exact hnot1 (Finset.mem_filter.mp hmem).2
    rcases ternary_sign_cases (c i) with hi | hi | hi
    · exact hi
    · exact False.elim (hnot1 hi)
    · exact False.elim (hnotneg hi)
  · exact distinct_subset_sums_of_linearIndependent w

theorem full_transformation_ternary_extension_dimension_eq_n_iff
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K = (n : WithTop ℕ) ↔
      n ≤ Module.finrank (ZMod 3) K := by
  rw [full_transformation_linear_dimension_eq_n_iff hn]
  constructor
  · rintro ⟨w, hw⟩
    have hli := (ternary_distinct_subset_sums_iff_linearIndependent w).mp hw
    simpa using hli.fintype_card_le_finrank
  · intro h
    let B := Module.finBasis (ZMod 3) K
    let f : Fin n → Fin (Module.finrank (ZMod 3) K) :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
    have hf : Function.Injective f := by
      intro i j he
      apply Fin.ext
      exact congrArg (fun x : Fin (Module.finrank (ZMod 3) K) => x.val) he
    exact ⟨fun i => B (f i),
      distinct_subset_sums_of_linearIndependent _ (B.linearIndependent.comp f hf)⟩

theorem full_transformation_ternary_galois_dimension_eq_n_iff
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    linearCyclicDimension (Function.End (Fin n)) (GaloisField 3 r) = (n : WithTop ℕ) ↔
      n ≤ r := by
  simpa only [GaloisField.finrank 3 hr] using
    full_transformation_ternary_extension_dimension_eq_n_iff (K := GaloisField 3 r) hn

/-- Two scalar weights can be dissociated despite dependence over F5. -/
theorem five_scalar_dissociation_not_independence :
    HasDistinctSubsetSums (![1, 2] : Fin 2 → ZMod 5) ∧
      ¬ LinearIndependent (ZMod 5) (![1, 2] : Fin 2 → ZMod 5) := by
  constructor
  · change Function.Injective (fun s : Finset (Fin 2) => ∑ i ∈ s, (![1, 2] : Fin 2 → ZMod 5) i)
    decide
  · intro hli
    have h := hli.fintype_card_le_finrank
    norm_num at h

end Fugue
