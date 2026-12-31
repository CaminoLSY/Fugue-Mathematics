/-
# FullTransformationTernaryExtension

The same four odd monomials separate T₃ over a non-prime ternary extension.
An element outside the prime field stores the two prime-field coefficient
layers in one extension-field coordinate. The state action remains linear.
-/

import Fugue.Theorem.FullTransformationCubicCounterexample

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private def oddBaseVector : Fin 4 → ZMod 3 := ![-1, 0, 1, 1]
private def oddTagVector : Fin 4 → ZMod 3 := ![1, 1, 1, 0]

private theorem odd_tagged_orbit_injective :
    Function.Injective (fun f : Function.End (Fin 3) =>
      ((ternaryOddMatrix f).mulVec oddBaseVector,
        (ternaryOddMatrix f).mulVec oddTagVector)) := by
  have h : ∀ a b c d e z : Fin 3,
      ((ternaryOddMatrix ![a, b, c]).mulVec oddBaseVector,
          (ternaryOddMatrix ![a, b, c]).mulVec oddTagVector) =
        ((ternaryOddMatrix ![d, e, z]).mulVec oddBaseVector,
          (ternaryOddMatrix ![d, e, z]).mulVec oddTagVector) →
        (![a, b, c] : Function.End (Fin 3)) = ![d, e, z] := by decide
  intro f g hfg
  have hf : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  have he := h (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  rw [← hf, ← hg] at he
  exact he hfg

private theorem prime_affine_encoding_injective
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (hα : α ∉ Set.range (algebraMap (ZMod 3) K)) :
    Function.Injective (fun p : ZMod 3 × ZMod 3 =>
      algebraMap (ZMod 3) K p.1 + α * algebraMap (ZMod 3) K p.2) := by
  intro p q hpq
  dsimp only at hpq
  by_cases hb : p.2 = q.2
  · apply Prod.ext
    · apply (algebraMap (ZMod 3) K).injective
      rw [hb] at hpq
      exact add_right_cancel hpq
    · exact hb
  · have hz : algebraMap (ZMod 3) K (p.2 - q.2) ≠ 0 := by
      exact (map_ne_zero (algebraMap (ZMod 3) K)).mpr (sub_ne_zero.mpr hb)
    have hm : α * algebraMap (ZMod 3) K (p.2 - q.2) =
        algebraMap (ZMod 3) K (q.1 - p.1) := by
      rw [map_sub, map_sub]
      linear_combination hpq
    have he : α = algebraMap (ZMod 3) K ((q.1 - p.1) / (p.2 - q.2)) := by
      rw [map_div₀]
      exact (eq_div_iff hz).mpr hm
    exact False.elim (hα ⟨_, he.symm⟩)

def ternaryOddExtensionMatrix (K : Type*) [Field K] [Algebra (ZMod 3) K]
    (f : Function.End (Fin 3)) : Matrix (Fin 4) (Fin 4) K :=
  (ternaryOddMatrix f).map (algebraMap (ZMod 3) K)

def ternaryOddExtensionAction (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    Function.End (Fin 3) →* Module.End K (Fin 4 → K) where
  toFun f := (ternaryOddExtensionMatrix K f).mulVecLin
  map_one' := by
    simp [ternaryOddExtensionMatrix, ternaryOddMatrix_one]
    rfl
  map_mul' f g := by
    simp only [ternaryOddExtensionMatrix, ternaryOddMatrix_mul, Matrix.map_mul,
      Matrix.mulVecLin_mul]
    rfl

def ternaryOddExtensionVector {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (α : K) : Fin 4 → K :=
  fun i => algebraMap (ZMod 3) K (oddBaseVector i) +
    α * algebraMap (ZMod 3) K (oddTagVector i)

private theorem odd_extension_orbit_coordinate
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (α : K) (f : Function.End (Fin 3)) (i : Fin 4) :
    ternaryOddExtensionAction K f (ternaryOddExtensionVector α) i =
      algebraMap (ZMod 3) K ((ternaryOddMatrix f).mulVec oddBaseVector i) +
        α * algebraMap (ZMod 3) K ((ternaryOddMatrix f).mulVec oddTagVector i) := by
  change (ternaryOddExtensionMatrix K f).mulVec
    ((algebraMap (ZMod 3) K ∘ oddBaseVector) +
      α • (algebraMap (ZMod 3) K ∘ oddTagVector)) i = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ternaryOddExtensionMatrix,
    ← RingHom.map_mulVec]

theorem ternaryOddExtensionAction_orbit_injective
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (hα : α ∉ Set.range (algebraMap (ZMod 3) K)) :
    Function.Injective (fun f => ternaryOddExtensionAction K f
      (ternaryOddExtensionVector α)) := by
  intro f g hfg
  apply odd_tagged_orbit_injective
  have hi (i : Fin 4) := congrFun hfg i
  have hpair (i : Fin 4) :
      ((ternaryOddMatrix f).mulVec oddBaseVector i,
        (ternaryOddMatrix f).mulVec oddTagVector i) =
      ((ternaryOddMatrix g).mulVec oddBaseVector i,
        (ternaryOddMatrix g).mulVec oddTagVector i) := by
    apply prime_affine_encoding_injective α hα
    simpa only [odd_extension_orbit_coordinate] using hi i
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (hpair i)
  · funext i
    exact congrArg Prod.snd (hpair i)

theorem full_transformation_three_ternary_extension_cubic_exists
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (hα : α ∉ Set.range (algebraMap (ZMod 3) K)) :
    Nonempty (LinearCyclicRep (Function.End (Fin 3)) K 4) := by
  have R := linearCyclicRepOfModule (ternaryOddExtensionAction K)
    (ternaryOddExtensionVector α) (ternaryOddExtensionAction_orbit_injective α hα)
  have hdim : Module.finrank K (Fin 4 → K) = 4 := by simp
  rw [hdim] at R
  exact ⟨R⟩

/-- For this vector family the prime-field exclusion is necessary as well
as sufficient; it is not a genericity assumption hiding bad parameters. -/
theorem ternaryOddExtensionAction_orbit_injective_iff
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Function.Injective (fun f => ternaryOddExtensionAction K f
      (ternaryOddExtensionVector α)) ↔
      α ∉ Set.range (algebraMap (ZMod 3) K) := by
  constructor
  · intro hcyclic hmem
    obtain ⟨c, rfl⟩ := hmem
    have hprime : Function.Injective (fun f => ternaryOddExtensionAction (ZMod 3) f
        (ternaryOddExtensionVector c)) := by
      intro f g he
      apply hcyclic
      funext i
      have hi := congrArg (algebraMap (ZMod 3) K) (congrFun he i)
      simpa [odd_extension_orbit_coordinate] using hi
    have R := linearCyclicRepOfModule (ternaryOddExtensionAction (ZMod 3))
      (ternaryOddExtensionVector c) hprime
    have hdim : Module.finrank (ZMod 3) (Fin 4 → ZMod 3) = 4 := by simp
    rw [hdim] at R
    have hb := full_transformation_three_ternary_dimension_lower_bound R
    omega
  · exact ternaryOddExtensionAction_orbit_injective α

private theorem exists_outside_ternary_prime_field
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    (hr : 1 < Module.finrank (ZMod 3) K) :
    ∃ α : K, α ∉ Set.range (algebraMap (ZMod 3) K) := by
  classical
  by_contra hnone
  have hs : Function.Surjective (algebraMap (ZMod 3) K) := by
    intro α
    by_contra hα
    exact hnone ⟨α, hα⟩
  have he := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    ⟨(algebraMap (ZMod 3) K).injective, hs⟩
  omega

theorem full_transformation_three_ternary_quadratic_linear_dimension_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    (hr : Module.finrank (ZMod 3) K = 2) :
    linearCyclicDimension (Function.End (Fin 3)) K = (4 : WithTop ℕ) := by
  obtain ⟨α, hα⟩ := exists_outside_ternary_prime_field (K := K) (by omega)
  apply le_antisymm
  · exact minimumDimension_le_of_feasible
      (full_transformation_three_ternary_extension_cubic_exists α hα)
  · apply le_minimumDimension_of_feasible_bound (n := 4)
    rintro D ⟨R⟩
    have hD := full_transformation_linear_dimension_lower_bound (by decide : 2 ≤ 3) R
    by_contra hsmall
    have he : D = 3 := by omega
    subst D
    obtain ⟨w, hw⟩ := (full_transformation_natural_dimension_feasible_iff
      (K := K) (by decide : 2 ≤ 3)).mp ⟨R⟩
    have hi := (ternary_distinct_subset_sums_iff_linearIndependent w).mp hw
    have hb := hi.fintype_card_le_finrank
    simp [hr] at hb

theorem full_transformation_three_ternary_quadratic_affine_dimension_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    (hr : Module.finrank (ZMod 3) K = 2) :
    affineCyclicDimension (Function.End (Fin 3)) K = (3 : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := K) (by decide : 2 ≤ 3)
  apply (WithTop.add_right_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp
  calc
    affineCyclicDimension (Function.End (Fin 3)) K + 1 =
        linearCyclicDimension (Function.End (Fin 3)) K := hgap.symm
    _ = 4 := full_transformation_three_ternary_quadratic_linear_dimension_exact hr
    _ = (3 : WithTop ℕ) + 1 := by norm_num

private def map_linear_cyclic_coefficients
    {M F K : Type*} [Monoid M] [Field F] [Field K] {D : ℕ}
    (φ : F →+* K) (R : LinearCyclicRep M F D) : LinearCyclicRep M K D where
  rep := {
    toFun := fun f => (R.rep.toFun f).map φ
    map_mul := by intro f g; rw [R.rep.map_mul, Matrix.map_mul]
    map_one := by rw [R.rep.map_one]; simp
    injective := by
      intro f g hfg
      apply R.rep.injective
      ext i j
      apply φ.injective
      exact congrFun (congrFun hfg i) j }
  v₀ := φ ∘ R.v₀
  cyclic := by
    intro f g hfg
    apply R.cyclic
    funext i
    apply φ.injective
    exact (RingHom.map_mulVec φ _ _ i).trans
      ((congrFun hfg i).trans (RingHom.map_mulVec φ _ _ i).symm)

theorem full_transformation_three_ternary_degree_one_linear_dimension_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    (hr : Module.finrank (ZMod 3) K = 1) :
    linearCyclicDimension (Function.End (Fin 3)) K = (6 : WithTop ℕ) := by
  let e : ZMod 3 ≃+* K := RingEquiv.ofBijective (algebraMap (ZMod 3) K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr)
  apply le_antisymm
  · obtain ⟨R⟩ := full_transformation_three_ternary_cubic_exists
    exact minimumDimension_le_of_feasible ⟨map_linear_cyclic_coefficients e.toRingHom R⟩
  · apply le_minimumDimension_of_feasible_bound (n := 6)
    rintro D ⟨R⟩
    exact full_transformation_three_ternary_dimension_lower_bound
      (map_linear_cyclic_coefficients e.symm.toRingHom R)

/-- The entire extension-degree spectrum for the fixed three-point monoid. -/
theorem full_transformation_three_ternary_extension_linear_dimension_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K] :
    linearCyclicDimension (Function.End (Fin 3)) K =
      ((if Module.finrank (ZMod 3) K = 1 then 6
        else if Module.finrank (ZMod 3) K = 2 then 4 else 3 : ℕ) : WithTop ℕ) := by
  by_cases h1 : Module.finrank (ZMod 3) K = 1
  · simpa [h1] using full_transformation_three_ternary_degree_one_linear_dimension_exact h1
  · by_cases h2 : Module.finrank (ZMod 3) K = 2
    · simpa [h1, h2] using full_transformation_three_ternary_quadratic_linear_dimension_exact h2
    · have hp : 0 < Module.finrank (ZMod 3) K := Module.finrank_pos (R := ZMod 3) (M := K)
      have h3 : 3 ≤ Module.finrank (ZMod 3) K := by omega
      simpa [h1, h2] using
        (full_transformation_ternary_extension_dimension_eq_n_iff
          (K := K) (by decide : 2 ≤ 3)).mpr h3

theorem full_transformation_three_ternary_extension_affine_dimension_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K] :
    affineCyclicDimension (Function.End (Fin 3)) K =
      ((if Module.finrank (ZMod 3) K = 1 then 5
        else if Module.finrank (ZMod 3) K = 2 then 3 else 2 : ℕ) : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := K) (by decide : 2 ≤ 3)
  apply (WithTop.add_right_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp
  calc
    affineCyclicDimension (Function.End (Fin 3)) K + 1 =
        linearCyclicDimension (Function.End (Fin 3)) K := hgap.symm
    _ = ((if Module.finrank (ZMod 3) K = 1 then 6
        else if Module.finrank (ZMod 3) K = 2 then 4 else 3 : ℕ) : WithTop ℕ) :=
      full_transformation_three_ternary_extension_linear_dimension_exact
    _ = ((if Module.finrank (ZMod 3) K = 1 then 5
        else if Module.finrank (ZMod 3) K = 2 then 3 else 2 : ℕ) : WithTop ℕ) + 1 := by
      split_ifs <;> norm_num

theorem full_transformation_three_ternary_galois_linear_dimension_exact
    {r : ℕ} (hr : r ≠ 0) :
    linearCyclicDimension (Function.End (Fin 3)) (GaloisField 3 r) =
      ((if r = 1 then 6 else if r = 2 then 4 else 3 : ℕ) : WithTop ℕ) := by
  simpa only [GaloisField.finrank 3 hr] using
    full_transformation_three_ternary_extension_linear_dimension_exact (K := GaloisField 3 r)

theorem full_transformation_three_ternary_galois_affine_dimension_exact
    {r : ℕ} (hr : r ≠ 0) :
    affineCyclicDimension (Function.End (Fin 3)) (GaloisField 3 r) =
      ((if r = 1 then 5 else if r = 2 then 3 else 2 : ℕ) : WithTop ℕ) := by
  simpa only [GaloisField.finrank 3 hr] using
    full_transformation_three_ternary_extension_affine_dimension_exact (K := GaloisField 3 r)

theorem full_transformation_three_nine_linear_dimension_exact :
    linearCyclicDimension (Function.End (Fin 3)) (GaloisField 3 2) = (4 : WithTop ℕ) := by
  simpa using full_transformation_three_ternary_galois_linear_dimension_exact (r := 2) (by decide)

theorem full_transformation_three_nine_affine_dimension_exact :
    affineCyclicDimension (Function.End (Fin 3)) (GaloisField 3 2) = (3 : WithTop ℕ) := by
  simpa using full_transformation_three_ternary_galois_affine_dimension_exact (r := 2) (by decide)

private theorem ternary_weight_rank_bound
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    {d : ℕ} (w : Fin 3 → Fin d → K) (hw : HasDistinctSubsetSums w) :
    3 ≤ d * Module.finrank (ZMod 3) K := by
  have hi := (ternary_distinct_subset_sums_iff_linearIndependent w).mp hw
  simpa [Module.finrank_pi_fintype] using hi.fintype_card_le_finrank

private theorem ternary_three_weights_of_prime_rank
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
    (d : ℕ) (hd : 3 ≤ d * Module.finrank (ZMod 3) K) :
    ∃ w : Fin 3 → Fin d → K, HasDistinctSubsetSums w := by
  classical
  let B := Module.finBasis (ZMod 3) (Fin d → K)
  have hdim : Module.finrank (ZMod 3) (Fin d → K) =
      d * Module.finrank (ZMod 3) K := by simp [Module.finrank_pi_fintype]
  let f : Fin 3 → Fin (Module.finrank (ZMod 3) (Fin d → K)) :=
    fun i => ⟨i.val, by rw [hdim]; omega⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact congrArg (fun x : Fin (Module.finrank (ZMod 3) (Fin d → K)) => x.val) he
  exact ⟨fun i => B (f i), distinct_subset_sums_of_linearIndependent _
    (B.linearIndependent.comp f hf)⟩

/-- The additive template can be compared exactly with the cubic action,
while keeping the point monoid fixed. -/
theorem ternary_extension_dissociated_rank_three_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K] :
    dissociatedRank K 3 =
      ((if Module.finrank (ZMod 3) K = 1 then 3
        else if Module.finrank (ZMod 3) K = 2 then 2 else 1 : ℕ) : WithTop ℕ) := by
  have hp : 0 < Module.finrank (ZMod 3) K := Module.finrank_pos (R := ZMod 3) (M := K)
  by_cases h1 : Module.finrank (ZMod 3) K = 1
  · simp only [h1, ite_true]
    apply le_antisymm
    · exact dissociatedRank_le_n K 3
    · apply le_minimumDimension_of_feasible_bound (n := 3)
      rintro d ⟨w, hw⟩
      simpa [h1] using ternary_weight_rank_bound w hw
  · by_cases h2 : Module.finrank (ZMod 3) K = 2
    · simp only [h2, ite_true]
      apply le_antisymm
      · apply minimumDimension_le_of_feasible
        exact ternary_three_weights_of_prime_rank (K := K) 2 (by omega)
      · apply le_minimumDimension_of_feasible_bound (n := 2)
        rintro d ⟨w, hw⟩
        have hb := ternary_weight_rank_bound w hw
        rw [h2] at hb
        omega
    · simp only [h1, h2, ite_false]
      apply le_antisymm
      · apply minimumDimension_le_of_feasible
        exact ternary_three_weights_of_prime_rank (K := K) 1 (by omega)
      · apply le_minimumDimension_of_feasible_bound (n := 1)
        rintro d ⟨w, hw⟩
        have hb := ternary_weight_rank_bound w hw
        by_contra hsmall
        have he : d = 0 := by omega
        simp [he] at hb

/-- The additive template loses exactly one dimension at extension degrees
one and two, and is optimal at every larger degree. -/
theorem full_transformation_three_ternary_additive_gap_exact
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K] :
    (2 : WithTop ℕ) * dissociatedRank K 3 + 1 =
      linearCyclicDimension (Function.End (Fin 3)) K +
        ((if Module.finrank (ZMod 3) K ≤ 2 then 1 else 0 : ℕ) : WithTop ℕ) := by
  rw [ternary_extension_dissociated_rank_three_exact,
    full_transformation_three_ternary_extension_linear_dimension_exact]
  by_cases h1 : Module.finrank (ZMod 3) K = 1
  · norm_num [h1]
  · by_cases h2 : Module.finrank (ZMod 3) K = 2
    · norm_num [h1, h2]
    · have hp : 0 < Module.finrank (ZMod 3) K := Module.finrank_pos (R := ZMod 3) (M := K)
      have h3 : ¬ Module.finrank (ZMod 3) K ≤ 2 := by omega
      norm_num [h1, h2, h3]

theorem full_transformation_three_ternary_additive_strict_iff
    {K : Type*} [Field K] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K] :
    linearCyclicDimension (Function.End (Fin 3)) K <
      (2 : WithTop ℕ) * dissociatedRank K 3 + 1 ↔
      Module.finrank (ZMod 3) K ≤ 2 := by
  rw [ternary_extension_dissociated_rank_three_exact,
    full_transformation_three_ternary_extension_linear_dimension_exact]
  by_cases h1 : Module.finrank (ZMod 3) K = 1
  · norm_num [h1]
  · by_cases h2 : Module.finrank (ZMod 3) K = 2
    · norm_num [h1, h2]
    · have hp : 0 < Module.finrank (ZMod 3) K := Module.finrank_pos (R := ZMod 3) (M := K)
      have h3 : ¬ Module.finrank (ZMod 3) K ≤ 2 := by omega
      norm_num [h1, h2, h3]

end Fugue
