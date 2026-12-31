/-
# FullTransformationScalarExtension: exact binary extension thresholds

The point monoid is fixed. Only its state coefficients change. In characteristic
two, distinct subset sums are exactly independence over the prime field.
-/

import Fugue.Theorem.FullTransformationCapacity

namespace Fugue

open scoped BigOperators

private lemma indicator_weight_sum
    {I R V : Type*} [Fintype I] [DecidableEq I]
    [Semiring R] [AddCommMonoid V] [Module R V]
    (w : I → V) (s : Finset I) :
    (∑ i, (if i ∈ s then (1 : R) else 0) • w i) = ∑ i ∈ s, w i := by
  classical
  simp only [ite_smul, one_smul, zero_smul]
  have hs : Finset.univ.filter (fun i : I => i ∈ s) = s := by ext i; simp
  rw [← Finset.sum_filter, hs]

/-- Independence over any nontrivial scalar ring suffices for distinct subset sums. -/
theorem distinct_subset_sums_of_linearIndependent
    {I R V : Type*} [Fintype I] [Semiring R] [Nontrivial R]
    [AddCommMonoid V] [Module R V] (w : I → V) (hw : LinearIndependent R w) :
    HasDistinctSubsetSums w := by
  classical
  intro s t hst
  dsimp only at hst
  have he : ∀ i : I, (if i ∈ s then (1 : R) else 0) = if i ∈ t then 1 else 0 :=
    (Fintype.linearIndependent_iffₛ.mp hw) _ _
      (by rw [indicator_weight_sum, indicator_weight_sum]; exact hst)
  apply Finset.ext
  intro i
  have hi := he i
  by_cases hsi : i ∈ s <;> by_cases hti : i ∈ t <;> simp_all

private lemma binary_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem binary_distinct_subset_sums_iff_linearIndependent
    {I V : Type*} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V] (w : I → V) :
    HasDistinctSubsetSums w ↔ LinearIndependent (ZMod 2) w := by
  classical
  constructor
  · intro hw
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let s := Finset.univ.filter (fun j : I => c j = 1)
    have hsum : (∑ j ∈ s, w j) = 0 := by
      have he (j : I) : c j • w j = if c j = 1 then w j else 0 := by
        rcases binary_cases (c j) with hj | hj <;> simp [hj]
      simp_rw [he] at hc
      rw [← Finset.sum_filter] at hc
      exact hc
    have hempty : s = ∅ := hw (by simpa using hsum)
    have hnot : c i ≠ 1 := by
      intro hi
      have hmem : i ∈ s := by simp [s, hi]
      rw [hempty] at hmem
      simp at hmem
    exact (binary_cases (c i)).resolve_right hnot
  · exact distinct_subset_sums_of_linearIndependent w

/-- Exact threshold for every finite-dimensional extension of F₂. -/
theorem full_transformation_binary_extension_dimension_eq_n_iff
    {K : Type*} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K = (n : WithTop ℕ) ↔
      n ≤ Module.finrank (ZMod 2) K := by
  rw [full_transformation_linear_dimension_eq_n_iff hn]
  constructor
  · rintro ⟨w, hw⟩
    have hli := (binary_distinct_subset_sums_iff_linearIndependent w).mp hw
    simpa using hli.fintype_card_le_finrank
  · intro h
    let B := Module.finBasis (ZMod 2) K
    let f : Fin n → Fin (Module.finrank (ZMod 2) K) :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
    have hf : Function.Injective f := by
      intro i j he
      apply Fin.ext
      exact congrArg (fun x : Fin (Module.finrank (ZMod 2) K) => x.val) he
    exact ⟨fun i => B (f i),
      distinct_subset_sums_of_linearIndependent _ (B.linearIndependent.comp f hf)⟩

theorem full_transformation_binary_galois_dimension_eq_n_iff
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    linearCyclicDimension (Function.End (Fin n)) (GaloisField 2 r) = (n : WithTop ℕ) ↔
      n ≤ r := by
  simpa only [GaloisField.finrank 2 hr] using
    full_transformation_binary_extension_dimension_eq_n_iff (K := GaloisField 2 r) hn

theorem full_transformation_binary_galois_diagonal_dimension
    {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) (GaloisField 2 n) = (n : WithTop ℕ) :=
  (full_transformation_binary_galois_dimension_eq_n_iff hn (by omega)).mpr le_rfl

/-- The same 8-point monoid costs at least 25 binary coordinates and exactly
8 coordinates over F₂₅₆. The binary lower bound is not asserted to be sharp. -/
theorem full_transformation_eight_binary_extension_capacity :
    (25 : WithTop ℕ) ≤ linearCyclicDimension (Function.End (Fin 8)) (ZMod 2) ∧
      linearCyclicDimension (Function.End (Fin 8)) (GaloisField 2 8) = 8 := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    rintro d ⟨R⟩
    exact full_transformation_eight_binary_dimension_at_least_twenty_five R
  · exact full_transformation_binary_galois_diagonal_dimension (by decide)

/-- The gap grows with the point set: binary capacity is at least s·2^s+1,
while extension degree 2^s gives the exact natural dimension 2^s. -/
theorem full_transformation_power_two_binary_extension_capacity
    {s : ℕ} (hs : 0 < s) :
    ((s * 2 ^ s + 1 : ℕ) : WithTop ℕ) ≤
        linearCyclicDimension (Function.End (Fin (2 ^ s))) (ZMod 2) ∧
      linearCyclicDimension (Function.End (Fin (2 ^ s))) (GaloisField 2 (2 ^ s)) =
        ((2 ^ s : ℕ) : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    rintro d ⟨R⟩
    exact full_transformation_power_two_binary_dimension_lower_bound hs R
  · apply full_transformation_binary_galois_diagonal_dimension
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ s)
    simpa using h

end Fugue
