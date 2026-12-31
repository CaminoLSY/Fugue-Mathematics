/-
# ConstantOrbitFeatures: linear orbit states produce invariant separating features

This is the formal bridge for the arithmetic lower-bound proof. Linear
functionals on orbit states give a function space on the constant kernel.
That space separates constants, is closed under pullback by the monoid action,
contains 1 when a nonzero left-zero fiber exists, and has dimension at most D.
The finite-field character classification is not asserted in this file.
-/

import Fugue.Theorem.LeftZeroPacking

namespace Fugue

/-- Pullback invariance under a specified family of point transformations. -/
def IsPullbackInvariant {M A K : Type*} [Field K]
    (act : M → A → A) (W : Submodule K (A → K)) : Prop :=
  ∀ g f, f ∈ W → (fun a => f (act g a)) ∈ W

/-- A feature space distinguishes each pair of different points. -/
def SeparatesPoints {A K : Type*} [Field K] (W : Submodule K (A → K)) : Prop :=
  ∀ a b, a ≠ b → ∃ f ∈ W, f a ≠ f b

/-- Restriction of state functionals to the orbit of a selected kernel. -/
def orbitFeatureMap
    {M A K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) :
    Module.Dual K (Fin D → K) →ₗ[K] (A → K) where
  toFun := fun φ a => φ (Matrix.mulVec (R.rep.toFun (κ a)) R.v₀)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def orbitFeatureSpace
    {M A K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) : Submodule K (A → K) :=
  LinearMap.range (orbitFeatureMap R κ)

theorem orbit_feature_finrank_le
    {M A K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) :
    Module.finrank K (orbitFeatureSpace R κ) ≤ D := by
  change Module.finrank K (LinearMap.range (orbitFeatureMap R κ)) ≤ D
  calc
    _ ≤ Module.finrank K (Module.Dual K (Fin D → K)) :=
      (orbitFeatureMap R κ).finrank_range_le
    _ = D := by rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem orbit_feature_separates_points
    {M A K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) (hκ : Function.Injective κ) :
    SeparatesPoints (orbitFeatureSpace R κ) := by
  intro a b hab
  have hw : Matrix.mulVec (R.rep.toFun (κ a)) R.v₀ ≠
      Matrix.mulVec (R.rep.toFun (κ b)) R.v₀ := by
    intro h
    exact hab (hκ (R.cyclic h))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  refine ⟨orbitFeatureMap R κ (LinearMap.proj i),
    LinearMap.mem_range.mpr ⟨LinearMap.proj i, rfl⟩, hi⟩

theorem orbit_feature_pullback_invariant
    {M A K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) (act : M → A → A)
    (hact : ∀ g a, g * κ a = κ (act g a)) :
    IsPullbackInvariant act (orbitFeatureSpace R κ) := by
  intro g f hf
  obtain ⟨φ, rfl⟩ := hf
  refine LinearMap.mem_range.mpr ⟨φ.comp (R.rep.toFun g).mulVecLin, ?_⟩
  funext a
  change φ (Matrix.mulVec (R.rep.toFun g)
      (Matrix.mulVec (R.rep.toFun (κ a)) R.v₀)) =
    φ (Matrix.mulVec (R.rep.toFun (κ (act g a))) R.v₀)
  rw [Matrix.mulVec_mulVec, ← R.rep.map_mul, hact]

theorem orbit_feature_contains_one_of_left_zero
    {M A K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) (z : M)
    (hz : ∀ g, z * g = z)
    (hw : Matrix.mulVec (R.rep.toFun z) R.v₀ ≠ 0) :
    (fun _ : A => (1 : K)) ∈ orbitFeatureSpace R κ := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  let φ : Module.Dual K (Fin D → K) :=
    (Matrix.mulVec (R.rep.toFun z) R.v₀ i)⁻¹ •
      ((LinearMap.proj i).comp (R.rep.toFun z).mulVecLin)
  refine LinearMap.mem_range.mpr ⟨φ, ?_⟩
  funext a
  change (Matrix.mulVec (R.rep.toFun z) R.v₀ i)⁻¹ *
      Matrix.mulVec (R.rep.toFun z)
        (Matrix.mulVec (R.rep.toFun (κ a)) R.v₀) i = 1
  rw [Matrix.mulVec_mulVec, ← R.rep.map_mul, hz]
  exact inv_mul_cancel₀ hi

/-- Any lower bound for invariant separating feature spaces transfers to state dimension. -/
theorem cyclic_dimension_lower_bound_of_invariant_features
    {M A K : Type*} [Monoid M] [Field K] {D n : ℕ}
    (R : LinearCyclicRep M K D) (κ : A → M) (hκ : Function.Injective κ)
    (act : M → A → A) (hact : ∀ g a, g * κ a = κ (act g a))
    (z t : M) (hz : ∀ g, z * g = z) (htz : t * z = t) (hne : t ≠ z)
    (hlower : ∀ W : Submodule K (A → K),
      IsPullbackInvariant act W → SeparatesPoints W →
        (fun _ : A => (1 : K)) ∈ W → n ≤ Module.finrank K W) :
    n ≤ D := by
  exact (hlower (orbitFeatureSpace R κ)
    (orbit_feature_pullback_invariant R κ act hact)
    (orbit_feature_separates_points R κ hκ)
    (orbit_feature_contains_one_of_left_zero R κ z hz
      (linear_cyclic_left_zero_orbit_ne_zero R z t htz hne))).trans
    (orbit_feature_finrank_le R κ)

end Fugue
