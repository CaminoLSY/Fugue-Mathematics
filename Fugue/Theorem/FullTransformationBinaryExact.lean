/-
# FullTransformationBinaryExact: all binary extension capacities

Several copies of the natural module, restricted to a total-sum line, attain
the rank-two lower bound. No logarithmic state-count estimate is used as a
surrogate for sharpness.
-/

import Fugue.Theorem.FullTransformationRankTwo

namespace Fugue

open scoped BigOperators

/-- The natural pushforward action with vector-valued coordinate weights. -/
noncomputable def copiedNaturalAction (K : Type*) [Field K] (n m : ℕ) :
    Function.End (Fin n) →* Module.End K (Fin n → (Fin m → K)) where
  toFun := fun f => {
    toFun := fun z => Matrix.mulVec
      (finitePushforwardMatrix (K := Fin m → K) (fun i => f i)) z
    map_add' := by intro x y; exact Matrix.mulVec_add _ _ _
    map_smul' := by
      intro c z
      funext j l
      simp [Matrix.mulVec, dotProduct, finitePushforwardMatrix, Pi.smul_apply,
        Finset.sum_apply, ite_mul, Finset.mul_sum]
      simp only [ite_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_ite, mul_zero] }
  map_one' := by
    apply LinearMap.ext
    intro z
    change Matrix.mulVec (finitePushforwardMatrix (K := Fin m → K) id) z = z
    rw [finitePushforwardMatrix_id, Matrix.one_mulVec]
  map_mul' := by
    intro f g
    apply LinearMap.ext
    intro z
    change Matrix.mulVec (finitePushforwardMatrix (K := Fin m → K)
      ((fun i => f i) ∘ (fun i => g i))) z = _
    rw [finitePushforwardMatrix_comp]
    exact (Matrix.mulVec_mulVec z _ _).symm

theorem copiedNaturalAction_total
    {K : Type*} [Field K] {n m : ℕ} (f : Function.End (Fin n))
    (z : Fin n → (Fin m → K)) :
    ∑ j, copiedNaturalAction K n m f z j = ∑ j, z j := by
  classical
  let g : Fin n → Fin n := fun i => f i
  funext l
  change (∑ j, Matrix.mulVec
    (finitePushforwardMatrix (K := Fin m → K) g) z j) l = _
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, finitePushforwardMatrix,
    ite_apply, Pi.zero_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private noncomputable def totalWeightMap (K : Type*) [Field K] (n m : ℕ) :
    (Fin n → (Fin m → K)) →ₗ[K] (Fin m → K) where
  toFun := fun z => ∑ i, z i
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro c z; simp [Finset.smul_sum]

/-- A dissociated vector-valued weight family needs only a total-sum line. -/
theorem full_transformation_vector_weight_cyclic_exists
    {K : Type*} [Field K] {n m : ℕ} (hn : 2 ≤ n)
    (w : Fin n → (Fin m → K)) (hw : HasDistinctSubsetSums w) :
    Nonempty (LinearCyclicRep (Function.End (Fin n)) K ((n - 1) * m + 1)) := by
  classical
  let a := ∑ i, w i
  have ha : a ≠ 0 := by
    intro ha0
    have he : (Finset.univ : Finset (Fin n)) = ∅ := hw (by simpa [a] using ha0)
    have hmem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
      Finset.mem_univ _
    rw [he] at hmem
    simp at hmem
  let L : Submodule K (Fin m → K) := K ∙ a
  let σ := totalWeightMap K n m
  let C := L.comap σ
  let A := copiedNaturalAction K n m
  have hstable (f : Function.End (Fin n)) (x : C) : A f (x : Fin n → (Fin m → K)) ∈ C := by
    change (∑ i, A f (x : Fin n → (Fin m → K)) i) ∈ L
    rw [copiedNaturalAction_total]
    exact x.property
  let ρ : Function.End (Fin n) →* Module.End K C := {
    toFun := fun f => {
      toFun := fun x => ⟨A f x, hstable f x⟩
      map_add' := by intro x y; apply Subtype.ext; exact (A f).map_add x y
      map_smul' := by intro c x; apply Subtype.ext; exact (A f).map_smul c x }
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change A 1 (x : Fin n → (Fin m → K)) = x
      rw [A.map_one]
      rfl
    map_mul' := by
      intro f g
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun B : Module.End K (Fin n → (Fin m → K)) => B x) (A.map_mul f g) }
  let v : C := ⟨w, Submodule.mem_span_singleton_self a⟩
  have hcyclic : Function.Injective (fun f => ρ f v) := by
    intro f g he
    apply natural_orbit_injective_of_distinct_subset_sums w hw
    exact congrArg Subtype.val he
  have hσ : Function.Surjective σ := by
    intro y
    refine ⟨fun i => if i = (⟨0, by omega⟩ : Fin n) then y else 0, ?_⟩
    simp [σ, totalWeightMap]
  let Q := L.mkQ.comp σ
  have hQ : Function.Surjective Q := L.mkQ_surjective.comp hσ
  have hker : LinearMap.ker Q = C := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hdimQ := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, hker] at hdimQ
  have hdimL := Submodule.finrank_quotient_add_finrank L
  rw [finrank_span_singleton ha] at hdimL
  have hdimU : Module.finrank K (Fin n → (Fin m → K)) = n * m := by
    simp [Module.finrank_pi_fintype]
  have hdimM : Module.finrank K (Fin m → K) = m := by simp
  rw [hdimU] at hdimQ
  rw [hdimM] at hdimL
  have hdimC : Module.finrank K C = (n - 1) * m + 1 := by
    have hn1 : 1 ≤ n := by omega
    have hmul : n * m = (n - 1) * m + m := by
      have h := congrArg (fun t : ℕ => t * m) (Nat.sub_add_cancel hn1).symm
      simpa [Nat.add_mul] using h
    omega
  have R := linearCyclicRepOfModule ρ v hcyclic
  rw [hdimC] at R
  exact ⟨R⟩

theorem full_transformation_binary_extension_cyclic_exists
    {K : Type*} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ Module.finrank (ZMod 2) K * m) :
    Nonempty (LinearCyclicRep (Function.End (Fin n)) K ((n - 1) * m + 1)) := by
  let B := Module.finBasis (ZMod 2) (Fin m → K)
  have hdim : Module.finrank (ZMod 2) (Fin m → K) = Module.finrank (ZMod 2) K * m := by
    simp [Module.finrank_pi_fintype, Nat.mul_comm]
  let f : Fin n → Fin (Module.finrank (ZMod 2) (Fin m → K)) :=
    fun i => ⟨i.val, by rw [hdim]; exact Nat.lt_of_lt_of_le i.isLt hm⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact congrArg (fun x : Fin (Module.finrank (ZMod 2) (Fin m → K)) => x.val) he
  exact full_transformation_vector_weight_cyclic_exists hn (fun i => B (f i))
    (distinct_subset_sums_of_linearIndependent _ (B.linearIndependent.comp f hf))

/-- The complete linear cyclic capacity, including extension degrees below n. -/
theorem full_transformation_binary_extension_linear_dimension
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * (n ⌈/⌉ Module.finrank (ZMod 2) K) + 1 : ℕ) : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · apply full_transformation_binary_extension_cyclic_exists hn
    exact le_smul_ceilDiv (Module.finrank_pos (R := ZMod 2) (M := K))
  · intro D hD hR
    obtain ⟨R⟩ := hR
    have h := full_transformation_binary_extension_dimension_lower_bound hn R
    omega

theorem full_transformation_binary_galois_linear_dimension
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    linearCyclicDimension (Function.End (Fin n)) (GaloisField 2 r) =
      (((n - 1) * (n ⌈/⌉ r) + 1 : ℕ) : WithTop ℕ) := by
  let : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  simpa only [GaloisField.finrank 2 hr] using
    full_transformation_binary_extension_linear_dimension (K := GaloisField 2 r) hn

theorem full_transformation_binary_extension_affine_dimension
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (hn : 2 ≤ n) :
    affineCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * (n ⌈/⌉ Module.finrank (ZMod 2) K) : ℕ) : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := K) hn
  rw [full_transformation_binary_extension_linear_dimension hn] at hgap
  have hfinite : affineCyclicDimension (Function.End (Fin n)) K ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at hgap
    exact WithTop.coe_ne_top hgap
  lift affineCyclicDimension (Function.End (Fin n)) K to ℕ using hfinite with d hd
  have he : (n - 1) * (n ⌈/⌉ Module.finrank (ZMod 2) K) + 1 = d + 1 := by
    have hdcoe : (d : WithTop ℕ) + 1 = ((d + 1 : ℕ) : WithTop ℕ) :=
      (WithTop.coe_add d 1).symm
    exact WithTop.coe_injective (hgap.trans hdcoe)
  have hD : d = (n - 1) * (n ⌈/⌉ Module.finrank (ZMod 2) K) := by omega
  exact congrArg (fun a : ℕ => (a : WithTop ℕ)) hD

theorem full_transformation_binary_galois_affine_dimension
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    affineCyclicDimension (Function.End (Fin n)) (GaloisField 2 r) =
      (((n - 1) * (n ⌈/⌉ r) : ℕ) : WithTop ℕ) := by
  let : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  simpa only [GaloisField.finrank 2 hr] using
    full_transformation_binary_extension_affine_dimension (K := GaloisField 2 r) hn

theorem full_transformation_binary_linear_dimension {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 2) =
      (((n - 1) * n + 1 : ℕ) : WithTop ℕ) := by
  simpa using full_transformation_binary_extension_linear_dimension (K := ZMod 2) hn

theorem full_transformation_binary_affine_dimension {n : ℕ} (hn : 2 ≤ n) :
    affineCyclicDimension (Function.End (Fin n)) (ZMod 2) =
      (((n - 1) * n : ℕ) : WithTop ℕ) := by
  simpa using full_transformation_binary_extension_affine_dimension (K := ZMod 2) hn

/-- Fixed extension degree two already produces a quadratic dimension decrease. -/
theorem full_transformation_fixed_quadratic_extension_gap {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 2) =
      linearCyclicDimension (Function.End (Fin n)) (GaloisField 2 2) +
        (((n - 1) * (n / 2) : ℕ) : WithTop ℕ) := by
  have hceil : n ⌈/⌉ 2 + n / 2 = n := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have he : (n - 1) * n + 1 =
      ((n - 1) * (n ⌈/⌉ 2) + 1) + (n - 1) * (n / 2) := by
    have h := congrArg (fun t : ℕ => (n - 1) * t + 1) hceil.symm
    simpa [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  rw [full_transformation_binary_linear_dimension hn,
    full_transformation_binary_galois_linear_dimension hn (by decide : 2 ≠ 0)]
  exact_mod_cast he

theorem full_transformation_fixed_quadratic_extension_unbounded :
    ∀ N : ℕ, ∃ n δ : ℕ, 2 ≤ n ∧ N < δ ∧
      linearCyclicDimension (Function.End (Fin n)) (ZMod 2) =
        linearCyclicDimension (Function.End (Fin n)) (GaloisField 2 2) +
          (δ : WithTop ℕ) := by
  intro N
  let n := 2 * N + 2
  refine ⟨n, (n - 1) * (n / 2), by omega, ?_,
    full_transformation_fixed_quadratic_extension_gap (by omega)⟩
  have hdiv : n / 2 = N + 1 := by dsimp [n]; omega
  have hpred : n - 1 = 2 * N + 1 := by dsimp [n]
  rw [hdiv, hpred]
  nlinarith

theorem full_transformation_eight_exact_binary_capacities :
    linearCyclicDimension (Function.End (Fin 8)) (ZMod 2) = 57 ∧
      linearCyclicDimension (Function.End (Fin 8)) (GaloisField 2 2) = 29 ∧
      linearCyclicDimension (Function.End (Fin 8)) (GaloisField 2 8) = 8 ∧
      affineCyclicDimension (Function.End (Fin 8)) (ZMod 2) = 56 := by
  rw [full_transformation_binary_linear_dimension (by decide : 2 ≤ 8),
    full_transformation_binary_galois_linear_dimension (by decide : 2 ≤ 8) (by decide : 2 ≠ 0),
    full_transformation_binary_galois_linear_dimension (by decide : 2 ≤ 8) (by decide : 8 ≠ 0),
    full_transformation_binary_affine_dimension (by decide : 2 ≤ 8)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]

/-- Dimension decreases do not reduce the optimally encoded binary bit count. -/
theorem binary_extension_coordinate_bit_cost_lower_bound {n r : ℕ} (hr : 0 < r) :
    (n - 1) * n + r ≤ r * ((n - 1) * (n ⌈/⌉ r) + 1) := by
  have h : n ≤ r * (n ⌈/⌉ r) := le_smul_ceilDiv hr
  have hm := Nat.add_le_add_right (Nat.mul_le_mul_left (n - 1) h) r
  simpa [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm

end Fugue
