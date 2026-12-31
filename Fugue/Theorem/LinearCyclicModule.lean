/-
# LinearCyclicModule: coordinate realization of a free module orbit

A finite-dimensional module action with an injective orbit can be put into the
matrix coordinates used by the capacity definitions. No faithfulness hypothesis
on the action is needed: the free orbit implies it.
-/

import Fugue.Theorem.LinearCyclicRep
import Mathlib

namespace Fugue

/-- In a finite monoid, the nonunits form an ideal. Their complement gives a
one-dimensional character, including in modular characteristic. -/
noncomputable def finiteUnitIndicatorHom
    (M K : Type*) [Monoid M] [Finite M] [Semiring K] : M →* K := by
  classical
  exact {
    toFun := fun g => if IsUnit g then 1 else 0
    map_one' := by simp
    map_mul' := by
      intro g h
      by_cases hg : IsUnit g <;> by_cases hh : IsUnit h <;>
        simp [IsUnit.mul_iff, hg, hh] }

theorem finiteUnitIndicatorHom_of_unit
    {M K : Type*} [Monoid M] [Finite M] [Semiring K] {g : M} (hu : IsUnit g) :
    finiteUnitIndicatorHom M K g = 1 := by
  classical
  change (if IsUnit g then (1 : K) else 0) = 1
  exact ite_eq_left hu

theorem finiteUnitIndicatorHom_of_nonunit
    {M K : Type*} [Monoid M] [Finite M] [Semiring K] {g : M} (hu : ¬ IsUnit g) :
    finiteUnitIndicatorHom M K g = 0 := by
  classical
  change (if IsUnit g then (1 : K) else 0) = 0
  exact ite_eq_right hu

noncomputable def linearCyclicRepOfModule
    {M K V : Type*} [Monoid M] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : M →* Module.End K V) (v : V)
    (hcyclic : Function.Injective (fun g => ρ g v)) :
    LinearCyclicRep M K (Module.finrank K V) := by
  classical
  let b := Module.finBasis K V
  have horbit : ∀ g : M,
      Matrix.mulVec (LinearMap.toMatrix b b (ρ g)) (b.equivFun v) =
        b.equivFun (ρ g v) := by
    intro g
    exact LinearMap.toMatrix_mulVec_repr b b (ρ g) v
  have hinj : Function.Injective (fun g : M =>
      Matrix.mulVec (LinearMap.toMatrix b b (ρ g)) (b.equivFun v)) := by
    intro g h hgh
    dsimp only at hgh
    rw [horbit, horbit] at hgh
    exact hcyclic (b.equivFun.injective hgh)
  exact {
    rep := {
      toFun := fun g => LinearMap.toMatrix b b (ρ g)
      map_mul := by
        intro g h
        rw [ρ.map_mul, LinearMap.toMatrix_mul]
      map_one := by simp
      injective := by
        intro g h hgh
        exact hinj (congrArg (fun A => Matrix.mulVec A (b.equivFun v)) hgh) }
    v₀ := b.equivFun v
    cyclic := hinj }

end Fugue
