/-
# LinearProbeRep: several fixed vectors jointly separate a matrix action

The probe states are evaluated by the same representation. Neither individual
probe separation nor spanning of the state space is part of this interface.
-/

import Fugue.Theorem.LinearCyclicModule
import Fugue.Theorem.MinimumDimension
import Fugue.Theorem.CyclicCapacity
import Fugue.Theorem.RegularLinearCapacity

namespace Fugue

structure LinearProbeRep (M K : Type*) [Monoid M] [Semiring K] (D k : ℕ) where
  rep : MatrixFaithfulRep M K D
  probes : Fin k → (Fin D → K)
  separates : Function.Injective (fun g : M =>
    fun j : Fin k => Matrix.mulVec (rep.toFun g) (probes j))

noncomputable def linearProbeDimension
    (M K : Type*) [Monoid M] [Semiring K] (k : ℕ) : WithTop ℕ :=
  minimumDimension (fun D => Nonempty (LinearProbeRep M K D k))

def LinearCyclicRep.toLinearProbeRep
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} (R : LinearCyclicRep M K D) :
    LinearProbeRep M K D 1 where
  rep := R.rep
  probes := fun _ => R.v₀
  separates := by
    intro g h he
    exact R.cyclic (congrFun he 0)

def LinearProbeRep.toLinearCyclicRep
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} (R : LinearProbeRep M K D 1) :
    LinearCyclicRep M K D where
  rep := R.rep
  v₀ := R.probes 0
  cyclic := by
    intro g h he
    apply R.separates
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    simpa [hj] using he

theorem linear_probe_one_feasible_iff
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} :
    Nonempty (LinearProbeRep M K D 1) ↔ Nonempty (LinearCyclicRep M K D) :=
  ⟨fun ⟨R⟩ => ⟨R.toLinearCyclicRep⟩, fun ⟨R⟩ => ⟨R.toLinearProbeRep⟩⟩

theorem linear_probe_one_dimension
    {M K : Type*} [Monoid M] [Semiring K] :
    linearProbeDimension M K 1 = linearCyclicDimension M K := by
  unfold linearProbeDimension linearCyclicDimension
  congr 1
  funext D
  exact propext linear_probe_one_feasible_iff

theorem linear_probe_zero_subsingleton
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} (R : LinearProbeRep M K D 0) :
    Subsingleton M := by
  constructor
  intro g h
  apply R.separates
  funext j
  exact Fin.elim0 j

noncomputable def linearProbeRepOfModule
    {M K V : Type*} [Monoid M] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (ρ : M →* Module.End K V) (v : Fin k → V)
    (hseparates : Function.Injective (fun g => fun j => ρ g (v j))) :
    LinearProbeRep M K (Module.finrank K V) k := by
  classical
  let b := Module.finBasis K V
  have horbit (g : M) (j : Fin k) :
      Matrix.mulVec (LinearMap.toMatrix b b (ρ g)) (b.equivFun (v j)) =
        b.equivFun (ρ g (v j)) := LinearMap.toMatrix_mulVec_repr b b (ρ g) (v j)
  have hinj : Function.Injective (fun g : M => fun j : Fin k =>
      Matrix.mulVec (LinearMap.toMatrix b b (ρ g)) (b.equivFun (v j))) := by
    intro g h he
    apply hseparates
    funext j
    have hj := congrFun he j
    dsimp only at hj
    rw [horbit, horbit] at hj
    exact b.equivFun.injective hj
  exact {
    rep := {
      toFun := fun g => LinearMap.toMatrix b b (ρ g)
      map_mul := by intro g h; rw [ρ.map_mul, LinearMap.toMatrix_mul]
      map_one := by simp
      injective := by
        intro g h he
        apply hinj
        funext j
        exact congrArg (fun A => Matrix.mulVec A (b.equivFun (v j))) he }
    probes := fun j => b.equivFun (v j)
    separates := hinj }

/-- A coordinate basis supplies a separating probe family for any faithful matrix action. -/
noncomputable def MatrixFaithfulRep.toLinearProbeRep
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} (R : MatrixFaithfulRep M K D) :
    LinearProbeRep M K D D where
  rep := R
  probes := finiteBasisVector
  separates := by
    intro g h he
    apply R.injective
    ext i j
    have hj := congrFun (congrFun he j) i
    simpa [Matrix.mulVec, dotProduct, finiteBasisVector] using hj

noncomputable def matrixFaithfulDimension
    (M K : Type*) [Monoid M] [Semiring K] : WithTop ℕ :=
  minimumDimension (fun D => Nonempty (MatrixFaithfulRep M K D))

end Fugue
