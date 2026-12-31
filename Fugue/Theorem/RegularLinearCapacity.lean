/-
# RegularLinearCapacity: every finite monoid has a linear cyclic representation

The matrices below push basis vectors along finite functions. Applying this to
left multiplication gives the regular representation with the basis vector of 1.
This is a classical upper bound; no optimality is asserted in general.
-/

import Fugue.Theorem.CyclicCapacity

namespace Fugue

open scoped BigOperators

/-- The pushforward matrix of a function on a finite index set. -/
noncomputable def finitePushforwardMatrix
    {I K : Type*} [Fintype I] [Semiring K] (f : I → I) : Matrix I I K := by
  classical
  exact fun i j => if f j = i then 1 else 0

theorem finitePushforwardMatrix_comp
    {I K : Type*} [Fintype I] [Semiring K] (f g : I → I) :
    finitePushforwardMatrix (K := K) (f ∘ g) =
      finitePushforwardMatrix f * finitePushforwardMatrix g := by
  classical
  ext i j
  simp [finitePushforwardMatrix, Matrix.mul_apply, mul_ite]

theorem finitePushforwardMatrix_id
    {I K : Type*} [Fintype I] [DecidableEq I] [Semiring K] :
    finitePushforwardMatrix (K := K) (id : I → I) = 1 := by
  classical
  ext i j
  simp [finitePushforwardMatrix, Matrix.one_apply, eq_comm]

/-- A coordinate basis vector, written without choosing a module basis. -/
noncomputable def finiteBasisVector
    {I K : Type*} [Semiring K] (i : I) : I → K := by
  classical
  exact fun j => if i = j then 1 else 0

theorem finitePushforwardMatrix_basis
    {I K : Type*} [Fintype I] [Semiring K] (f : I → I) (i : I) :
    Matrix.mulVec (finitePushforwardMatrix (K := K) f) (finiteBasisVector i) =
      finiteBasisVector (f i) := by
  classical
  funext j
  simp [finitePushforwardMatrix, finiteBasisVector, Matrix.mulVec, dotProduct, mul_ite]

theorem finiteBasisVector_injective
    {I K : Type*} [Semiring K] [Nontrivial K] :
    Function.Injective (finiteBasisVector (I := I) (K := K)) := by
  classical
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [finiteBasisVector, Ne.symm hij] at hi

/-- Coordinate form of the regular representation, including a free orbit vector. -/
noncomputable def regularLinearCyclicRep
    (M K : Type*) [Monoid M] [Fintype M] [Semiring K] [Nontrivial K] :
    LinearCyclicRep M K (Fintype.card M) := by
  classical
  let e := Fintype.equivFin M
  let act := fun g : M => fun i : Fin (Fintype.card M) => e (g * e.symm i)
  have hmul : ∀ g h : M, act (g * h) = act g ∘ act h := by
    intro g h
    funext i
    simp [act, mul_assoc]
  have hone : act (1 : M) = id := by
    funext i
    simp [act]
  have horbit : ∀ g : M,
      Matrix.mulVec (finitePushforwardMatrix (K := K) (act g))
        (finiteBasisVector (e 1)) = finiteBasisVector (e g) := by
    intro g
    rw [finitePushforwardMatrix_basis]
    simp [act]
  have hcyclic : Function.Injective (fun g : M =>
      Matrix.mulVec (finitePushforwardMatrix (K := K) (act g))
        (finiteBasisVector (e 1))) := by
    intro g h hgh
    change Matrix.mulVec (finitePushforwardMatrix (K := K) (act g))
      (finiteBasisVector (e 1)) = Matrix.mulVec (finitePushforwardMatrix (act h))
        (finiteBasisVector (e 1)) at hgh
    rw [horbit, horbit] at hgh
    exact e.injective (finiteBasisVector_injective hgh)
  exact {
    rep := {
      toFun := fun g => finitePushforwardMatrix (act g)
      map_mul := by
        intro g h
        rw [hmul, finitePushforwardMatrix_comp]
      map_one := by
        rw [hone]
        exact finitePushforwardMatrix_id
      injective := by
        intro g h hgh
        exact hcyclic (congrArg (fun A => Matrix.mulVec A (finiteBasisVector (e 1))) hgh) }
    v₀ := finiteBasisVector (e 1)
    cyclic := hcyclic }

theorem finite_monoid_linear_cyclic_exists
    (M K : Type*) [Monoid M] [Fintype M] [Semiring K] [Nontrivial K] :
    Nonempty (LinearCyclicRep M K (Fintype.card M)) :=
  ⟨regularLinearCyclicRep M K⟩

theorem linear_dimension_le_card
    (M K : Type*) [Monoid M] [Fintype M] [Semiring K] [Nontrivial K] :
    linearCyclicDimension M K ≤ (Fintype.card M : WithTop ℕ) :=
  minimumDimension_le_of_feasible (finite_monoid_linear_cyclic_exists M K)

theorem finite_monoid_linear_dimension_ne_top
    (M K : Type*) [Monoid M] [Fintype M] [Semiring K] [Nontrivial K] :
    linearCyclicDimension M K ≠ ⊤ := by
  intro h
  have hbad := minimumDimension_eq_top_iff.mp h
  exact hbad ⟨Fintype.card M, finite_monoid_linear_cyclic_exists M K⟩

end Fugue
