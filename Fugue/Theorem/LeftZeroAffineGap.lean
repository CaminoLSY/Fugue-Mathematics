/-
# LeftZeroAffineGap: a nonzero left-zero fiber removes exactly one affine coordinate

An invariant functional normalized to 1 on the cyclic base state puts the entire
orbit in an invariant affine hyperplane. Restriction to its direction kernel
gives an affine cyclic representation with one fewer coordinate. Two compatible
distinct left-zero elements guarantee that the normalized functional exists.
-/

import Fugue.Theorem.CyclicCapacity
import Fugue.Theorem.LeftZeroPacking

namespace Fugue

open scoped Classical

/-- Restrict a linear cyclic action to the affine fiber through its base state. -/
noncomputable def affineCyclicRepOnInvariantFiber
    {M K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (ℓ : Module.Dual K (Fin D → K))
    (hinv : ∀ g x, ℓ (Matrix.mulVec (R.rep.toFun g) x) = ℓ x) :
    AffineCyclicRep M K (Module.finrank K (LinearMap.ker ℓ)) := by
  classical
  let W := LinearMap.ker ℓ
  let b := Module.finBasis K W
  let L := fun g : M => (R.rep.toFun g).mulVecLin
  let B : M → (W →ₗ[K] W) := fun g => {
    toFun := fun x => ⟨L g x, by
      change ℓ (Matrix.mulVec (R.rep.toFun g) x.val) = 0
      rw [hinv]
      exact x.property⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      exact (L g).map_add x.val y.val
    map_smul' := by
      intro c x
      apply Subtype.ext
      exact (L g).map_smul c x.val }
  let u : M → W := fun g => ⟨L g R.v₀ - R.v₀, by
    change ℓ (Matrix.mulVec (R.rep.toFun g) R.v₀ - R.v₀) = 0
    rw [map_sub, hinv, sub_self]⟩
  have hL : ∀ g h : M, L (g * h) = (L g).comp (L h) := by
    intro g h
    dsimp [L]
    rw [R.rep.map_mul, Matrix.mulVecLin_mul]
  have hLone : L (1 : M) = LinearMap.id := by
    dsimp [L]
    rw [R.rep.map_one, Matrix.mulVecLin_one]
  have hB : ∀ g h : M, B (g * h) = (B g).comp (B h) := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change L (g * h) x.val = L g (L h x.val)
    rw [hL]
    rfl
  have hBone : B (1 : M) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change L (1 : M) x.val = x.val
    rw [hLone]
    rfl
  have hu : ∀ g h : M, u (g * h) = B g (u h) + u g := by
    intro g h
    apply Subtype.ext
    change L (g * h) R.v₀ - R.v₀ =
      L g (L h R.v₀ - R.v₀) + (L g R.v₀ - R.v₀)
    rw [hL, LinearMap.comp_apply, map_sub]
    abel
  have huone : u (1 : M) = 0 := by
    apply Subtype.ext
    change L (1 : M) R.v₀ - R.v₀ = 0
    rw [hLone]
    exact sub_self _
  have huinj : Function.Injective u := by
    intro g h hgh
    apply R.cyclic
    have hv := congrArg Subtype.val hgh
    change L g R.v₀ - R.v₀ = L h R.v₀ - R.v₀ at hv
    simpa only [L, Matrix.mulVecLin_apply, sub_left_inj] using hv
  let coord := fun g : M => fun i => b.repr (u g) i
  have hcoord : Function.Injective coord := by
    intro g h hgh
    apply huinj
    apply b.repr.injective
    exact Finsupp.ext (congrFun hgh)
  exact {
    linear := fun g => LinearMap.toMatrix b b (B g)
    offset := coord
    map_linear := by
      intro g h
      rw [hB]
      exact LinearMap.toMatrix_comp b b b (B g) (B h)
    map_offset := by
      intro g h
      change (fun i => b.repr (u (g * h)) i) =
        Matrix.mulVec (LinearMap.toMatrix b b (B g)) (fun i => b.repr (u h) i) +
          (fun i => b.repr (u g) i)
      rw [LinearMap.toMatrix_mulVec_repr, hu, map_add]
      rfl
    map_one_linear := by rw [hBone, LinearMap.toMatrix_id]
    map_one_offset := by
      change (fun i => b.repr (u (1 : M)) i) = 0
      rw [huone, map_zero]
      rfl
    injective := by
      intro g h hgh
      exact hcoord (congrArg Prod.snd hgh)
    v₀ := 0
    cyclic := by
      intro g h hgh
      simp only [Matrix.mulVec_zero, zero_add] at hgh
      exact hcoord hgh }

theorem invariant_fiber_dimension_drop
    {K : Type*} [Field K] {D : ℕ}
    (ℓ : Module.Dual K (Fin D → K)) (v : Fin D → K) (hv : ℓ v = 1) :
    Module.finrank K (LinearMap.ker ℓ) + 1 = D := by
  have hsurj : Function.Surjective ℓ := by
    intro c
    refine ⟨c • v, ?_⟩
    rw [map_smul, hv, smul_eq_mul, mul_one]
  have hdim := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

theorem linear_cyclic_invariant_fiber_compression
    {M K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (ℓ : Module.Dual K (Fin D → K))
    (hinv : ∀ g x, ℓ (Matrix.mulVec (R.rep.toFun g) x) = ℓ x)
    (hv : ℓ R.v₀ = 1) :
    ∃ n, n + 1 = D ∧ Nonempty (AffineCyclicRep M K n) :=
  ⟨Module.finrank K (LinearMap.ker ℓ), invariant_fiber_dimension_drop ℓ R.v₀ hv,
    ⟨affineCyclicRepOnInvariantFiber R ℓ hinv⟩⟩

theorem linear_cyclic_left_zero_invariant_functional
    {M K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (z : M) (hz : ∀ g, z * g = z)
    (hw : Matrix.mulVec (R.rep.toFun z) R.v₀ ≠ 0) :
    ∃ ℓ : Module.Dual K (Fin D → K),
      (∀ g x, ℓ (Matrix.mulVec (R.rep.toFun g) x) = ℓ x) ∧ ℓ R.v₀ = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  let ℓ : Module.Dual K (Fin D → K) :=
    (Matrix.mulVec (R.rep.toFun z) R.v₀ i)⁻¹ •
      ((LinearMap.proj i).comp (R.rep.toFun z).mulVecLin)
  refine ⟨ℓ, ?_, ?_⟩
  · intro g x
    change (Matrix.mulVec (R.rep.toFun z) R.v₀ i)⁻¹ *
        Matrix.mulVec (R.rep.toFun z) (Matrix.mulVec (R.rep.toFun g) x) i =
      (Matrix.mulVec (R.rep.toFun z) R.v₀ i)⁻¹ * Matrix.mulVec (R.rep.toFun z) x i
    rw [Matrix.mulVec_mulVec, ← R.rep.map_mul, hz]
  · exact inv_mul_cancel₀ hi

theorem left_zero_pair_linear_to_affine_pred
    {M K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (z t : M)
    (hz : ∀ g, z * g = z) (htz : t * z = t) (hne : t ≠ z) :
    ∃ n, n + 1 = D ∧ Nonempty (AffineCyclicRep M K n) := by
  obtain ⟨ℓ, hinv, hv⟩ := linear_cyclic_left_zero_invariant_functional R z hz
    (linear_cyclic_left_zero_orbit_ne_zero R z t htz hne)
  exact linear_cyclic_invariant_fiber_compression R ℓ hinv hv

/-- The correspondence is exact at each finite dimension, without a padding assumption. -/
theorem left_zero_pair_linear_succ_iff_affine
    {M K : Type*} [Monoid M] [Field K] (n : ℕ) (z t : M)
    (hz : ∀ g, z * g = z) (htz : t * z = t) (hne : t ≠ z) :
    Nonempty (LinearCyclicRep M K (n + 1)) ↔ Nonempty (AffineCyclicRep M K n) := by
  constructor
  · rintro ⟨R⟩
    obtain ⟨k, hk, ha⟩ := left_zero_pair_linear_to_affine_pred R z t hz htz hne
    have hkn : k = n := by omega
    subst k
    exact ha
  · exact affine_nonempty_to_linear_nonempty

/-- Compatible distinct left-zero elements force the one-dimensional capacity gap. -/
theorem left_zero_pair_affine_linear_dimension_gap
    {M K : Type*} [Monoid M] [Field K] (z t : M)
    (hz : ∀ g, z * g = z) (htz : t * z = t) (hne : t ≠ z) :
    linearCyclicDimension M K = affineCyclicDimension M K + 1 := by
  by_cases ha : ∃ d, Nonempty (AffineCyclicRep M K d)
  · have hl : ∃ d, Nonempty (LinearCyclicRep M K d) := by
      obtain ⟨d, hd⟩ := ha
      exact ⟨d + 1, affine_nonempty_to_linear_nonempty hd⟩
    obtain ⟨R⟩ := Nat.find_spec hl
    obtain ⟨n, hn, hna⟩ := left_zero_pair_linear_to_affine_pred R z t hz htz hne
    have hlo : Nat.find ha ≤ n := Nat.find_min' ha hna
    have hhi : Nat.find hl ≤ Nat.find ha + 1 :=
      Nat.find_min' hl (affine_nonempty_to_linear_nonempty (Nat.find_spec ha))
    have he : Nat.find hl = Nat.find ha + 1 := by omega
    simp only [linearCyclicDimension, affineCyclicDimension,
      minimumDimension_of_exists hl, minimumDimension_of_exists ha]
    exact_mod_cast he
  · have htop : affineCyclicDimension M K = ⊤ := minimumDimension_eq_top_iff.mpr ha
    rw [(affine_dimension_eq_top_iff_linear_dimension_eq_top M K).mp htop, htop]
    rfl

end Fugue
