/-
# FullTransformationCapacity: the subset-sum criterion for natural dimension

The point set is fixed independently of the coefficient field. Constant states
force the natural dimension; a free orbit in the natural module is equivalent
to distinct sums of all subsets of the coordinate weights.
-/

import Fugue.Theorem.RegularLinearCapacity
import Fugue.Theorem.LeftZeroPacking
import Fugue.Theorem.LeftZeroAffineGap

namespace Fugue

open scoped BigOperators

private noncomputable instance {I : Type*} [Fintype I] : Fintype (Function.End I) := by
  classical
  exact inferInstanceAs (Fintype (I → I))

def transformationConstant {I : Type*} (i : I) : Function.End I := fun _ => i

@[simp] theorem transformationConstant_mul {I : Type*} (i : I) (g : Function.End I) :
    transformationConstant i * g = transformationConstant i := rfl

@[simp] theorem transformation_mul_constant {I : Type*} (g : Function.End I) (i : I) :
    g * transformationConstant i = transformationConstant (g i) := rfl

theorem transformationConstant_injective {I : Type*} [Nonempty I] :
    Function.Injective (transformationConstant (I := I)) := by
  intro i j h
  exact congrFun h (Classical.arbitrary I)

/-- Standard faithful pushforward matrices; no free vector is asserted here. -/
noncomputable def fullTransformationNaturalRep (K : Type*) [Semiring K] [Nontrivial K]
    (n : ℕ) : MatrixFaithfulRep (Function.End (Fin n)) K n where
  toFun := fun f => finitePushforwardMatrix (fun i => f i)
  map_mul := fun f g => finitePushforwardMatrix_comp (fun i => f i) (fun i => g i)
  map_one := finitePushforwardMatrix_id
  injective := by
    intro f g h
    funext i
    apply finiteBasisVector_injective (K := K)
    have ht := congrArg (fun A => Matrix.mulVec A (finiteBasisVector (K := K) i)) h
    change Matrix.mulVec (finitePushforwardMatrix (K := K) (fun j => f j)) (finiteBasisVector i) =
      Matrix.mulVec (finitePushforwardMatrix (K := K) (fun j => g j)) (finiteBasisVector i) at ht
    rw [finitePushforwardMatrix_basis, finitePushforwardMatrix_basis] at ht
    exact ht

/-- Dissociation of an indexed weight family, expressed without an order on the field. -/
def HasDistinctSubsetSums {I K : Type*} [AddCommMonoid K] (w : I → K) : Prop :=
  Function.Injective (fun s : Finset I => ∑ i ∈ s, w i)

theorem finitePushforwardMatrix_apply_eq_fiber_sum
    {I K : Type*} [Fintype I] [DecidableEq I] [Semiring K]
    (f : I → I) (w : I → K) (j : I) :
    Matrix.mulVec (finitePushforwardMatrix f) w j =
      ∑ i ∈ Finset.univ.filter (fun i => f i = j), w i := by
  classical
  simp [Matrix.mulVec, dotProduct, finitePushforwardMatrix, Finset.sum_filter, ite_mul]

theorem finiteBasisVector_sum {I K : Type*} [Fintype I] [Semiring K] (w : I → K) :
    ∑ i, w i • finiteBasisVector i = w := by
  classical
  funext j
  simp [finiteBasisVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem natural_orbit_injective_of_distinct_subset_sums
    {I K : Type*} [Fintype I] [Semiring K] (w : I → K)
    (hw : HasDistinctSubsetSums w) :
    Function.Injective (fun f : Function.End I =>
      Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) w) := by
  classical
  intro f g h
  have hf (j : I) :
      Finset.univ.filter (fun i => f i = j) = Finset.univ.filter (fun i => g i = j) := by
    apply hw
    have ht := congrFun h j
    change Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) w j =
      Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => g i)) w j at ht
    rw [finitePushforwardMatrix_apply_eq_fiber_sum,
      finitePushforwardMatrix_apply_eq_fiber_sum] at ht
    exact ht
  funext i
  have hi : i ∈ Finset.univ.filter (fun k => f k = f i) := by simp
  rw [hf] at hi
  exact (Finset.mem_filter.mp hi).2.symm

private def twoValueMap {I : Type*} [DecidableEq I] (a b : I) (s : Finset I) :
    Function.End I := fun i => if i ∈ s then a else b

private lemma pushforward_two_value_sum
    {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
    (a b : I) (s : Finset I) (w : I → K) :
    Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => if i ∈ s then a else b)) w =
      (∑ i ∈ s, w i) • finiteBasisVector a +
        (∑ i ∈ sᶜ, w i) • finiteBasisVector b := by
  classical
  conv_lhs => rw [← finiteBasisVector_sum w]
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, finitePushforwardMatrix_basis]
  change (∑ i, w i • finiteBasisVector (if i ∈ s then a else b)) = _
  have he (i : I) : w i • finiteBasisVector (K := K) (if i ∈ s then a else b) =
      if i ∈ s then w i • finiteBasisVector (K := K) a
        else w i • finiteBasisVector (K := K) b := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [he]
  rw [Finset.sum_ite, ← Finset.sum_smul, ← Finset.sum_smul]
  have hs : Finset.univ.filter (fun i : I => i ∈ s) = s := by ext i; simp
  have ht : Finset.univ.filter (fun i : I => i ∉ s) = sᶜ := by ext i; simp
  rw [hs, ht]

/-- Two-valued transformations detect every collision of subset sums. -/
theorem distinct_subset_sums_of_natural_orbit_injective
    {I K : Type*} [Fintype I] [CommRing K] (a b : I) (hab : a ≠ b) (w : I → K)
    (hw : Function.Injective (fun f : Function.End I =>
      Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) w)) :
    HasDistinctSubsetSums w := by
  classical
  intro s t hst
  dsimp only at hst
  have hcomp : (∑ i ∈ sᶜ, w i) = ∑ i ∈ tᶜ, w i := by
    apply add_left_cancel (a := ∑ i ∈ s, w i)
    rw [Finset.sum_add_sum_compl, hst, Finset.sum_add_sum_compl]
  have he : Matrix.mulVec (finitePushforwardMatrix (K := K)
      (fun i => if i ∈ s then a else b)) w =
      Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => if i ∈ t then a else b)) w := by
    rw [pushforward_two_value_sum, pushforward_two_value_sum, hst, hcomp]
  have hmap : twoValueMap a b s = twoValueMap a b t := hw he
  apply Finset.ext
  intro i
  have hi := congrFun hmap i
  by_cases hsi : i ∈ s <;> by_cases hti : i ∈ t <;>
    simp_all [twoValueMap]

theorem natural_orbit_injective_iff_distinct_subset_sums
    {I K : Type*} [Fintype I] [CommRing K] (a b : I) (hab : a ≠ b) (w : I → K) :
    Function.Injective (fun f : Function.End I =>
      Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) w) ↔
        HasDistinctSubsetSums w :=
  ⟨distinct_subset_sums_of_natural_orbit_injective a b hab w,
    natural_orbit_injective_of_distinct_subset_sums w⟩

private noncomputable def orbit {I K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep (Function.End I) K D) (f : Function.End I) : Fin D → K :=
  Matrix.mulVec (R.rep.toFun f) R.v₀

private lemma orbit_mul {I K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep (Function.End I) K D) (f g : Function.End I) :
    Matrix.mulVec (R.rep.toFun f) (orbit R g) = orbit R (f * g) := by
  simp only [orbit, Matrix.mulVec_mulVec, R.rep.map_mul]

theorem full_transformation_constant_orbit_independent
    {I K : Type*} [Fintype I] [Field K] {D : ℕ}
    (R : LinearCyclicRep (Function.End I) K D) (a b : I) (hab : a ≠ b) :
    LinearIndependent K (fun i : I => orbit R (transformationConstant i)) := by
  classical
  let : Nonempty I := ⟨a⟩
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let f : Function.End I := fun j => if j = i then a else b
  have hs := congrArg (fun x => Matrix.mulVec (R.rep.toFun f) x) h
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero,
    orbit_mul, transformation_mul_constant] at hs
  change (∑ j, c j • orbit R (transformationConstant (if j = i then a else b))) = 0 at hs
  have hs' : c i • orbit R (transformationConstant a) +
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c j) •
        orbit R (transformationConstant b) = 0 := by
    have he (j : I) : c j • orbit R (transformationConstant (if j = i then a else b)) =
        if j = i then c j • orbit R (transformationConstant a)
          else c j • orbit R (transformationConstant b) := by
      by_cases hj : j = i <;> simp [hj]
    simp_rw [he] at hs
    rw [Finset.sum_ite] at hs
    rw [← Finset.sum_smul, ← Finset.sum_smul] at hs
    have hfilter : Finset.univ.filter (fun j : I => j = i) = {i} := by ext j; simp
    rw [hfilter, Finset.sum_singleton] at hs
    exact hs
  have hne : transformationConstant b ≠ transformationConstant a := by
    intro he
    exact hab (transformationConstant_injective he).symm
  exact (linear_cyclic_left_zero_pair_coefficients R
    (transformationConstant a) (transformationConstant b)
    (transformationConstant_mul _ _) (transformationConstant_mul _ _)
    (transformationConstant_mul _ _) hne (c i)
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), c j) hs').1

theorem full_transformation_linear_dimension_lower_bound
    {K : Type*} [Field K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) : n ≤ D := by
  have hli := full_transformation_constant_orbit_independent R
    (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (by simp)
  simpa using hli.fintype_card_le_finrank

/-- At the natural dimension every cyclic representation is forced to use
the natural transformation module, so its coordinates must be dissociated. -/
theorem full_transformation_natural_dimension_feasible_iff
    {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (LinearCyclicRep (Function.End (Fin n)) K n) ↔
      ∃ w : Fin n → K, HasDistinctSubsetSums w := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let : Nonempty (Fin n) := ⟨a⟩
  have hab : a ≠ b := by intro he; have ht := congrArg Fin.val he; simp [a, b] at ht
  constructor
  · rintro ⟨R⟩
    have hli := full_transformation_constant_orbit_independent R a b hab
    let B := basisOfLinearIndependentOfCardEqFinrank hli
      (by simp : Fintype.card (Fin n) = Module.finrank K (Fin n → K))
    have hB (i : Fin n) : B i = orbit R (transformationConstant i) := by
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
    have hbase (i : Fin n) : B.equivFun (orbit R (transformationConstant i)) =
        finiteBasisVector i := by
      rw [← hB]
      funext j
      simp only [Module.Basis.equivFun_self, finiteBasisVector]
      split_ifs <;> rfl
    have hact (f : Function.End (Fin n)) (x : Fin n → K) :
        B.equivFun (Matrix.mulVec (R.rep.toFun f) x) =
          Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) (B.equivFun x) := by
      have ht := congrArg (fun v => Matrix.mulVec (R.rep.toFun f) v) (B.sum_repr x)
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hB, orbit_mul,
        transformation_mul_constant] at ht
      have hh := congrArg B.equivFun ht.symm
      simp only [map_sum, map_smul, hbase] at hh
      calc
        B.equivFun (Matrix.mulVec (R.rep.toFun f) x) =
            ∑ i, B.repr x i • finiteBasisVector (f i) := hh
        _ = Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) (B.equivFun x) := by
          conv_rhs => rw [← finiteBasisVector_sum (B.equivFun x)]
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, finitePushforwardMatrix_basis,
            Module.Basis.equivFun_apply]
    have hcyclic : Function.Injective (fun f : Function.End (Fin n) =>
        Matrix.mulVec (finitePushforwardMatrix (K := K) (fun i => f i)) (B.equivFun R.v₀)) := by
      intro f g he
      apply R.cyclic
      apply B.equivFun.injective
      rw [hact, hact]
      exact he
    exact ⟨B.equivFun R.v₀,
      distinct_subset_sums_of_natural_orbit_injective a b hab _ hcyclic⟩
  · rintro ⟨w, hw⟩
    exact ⟨{ rep := fullTransformationNaturalRep K n
             v₀ := w
             cyclic := natural_orbit_injective_of_distinct_subset_sums w hw }⟩

/-- An exact capacity criterion for all representations, not only a particular construction. -/
theorem full_transformation_linear_dimension_eq_n_iff
    {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K = (n : WithTop ℕ) ↔
      ∃ w : Fin n → K, HasDistinctSubsetSums w := by
  change minimumDimension (fun d => Nonempty
    (LinearCyclicRep (Function.End (Fin n)) K d)) = (n : WithTop ℕ) ↔ _
  rw [minimumDimension_eq_coe_iff]
  constructor
  · rintro ⟨h, _⟩
    exact (full_transformation_natural_dimension_feasible_iff hn).mp h
  · intro h
    refine ⟨(full_transformation_natural_dimension_feasible_iff hn).mpr h, ?_⟩
    rintro d hd ⟨R⟩
    have hbound := full_transformation_linear_dimension_lower_bound hn R
    omega

theorem full_transformation_cyclic_fiber_bound
    {K : Type*} [Field K] [Fintype K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) :
    n ^ n * Fintype.card K ≤ Fintype.card K ^ D := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let : Nonempty (Fin n) := ⟨a⟩
  have hne : transformationConstant b ≠ transformationConstant a := by
    intro he
    have hab := transformationConstant_injective he
    have hv := congrArg Fin.val hab
    simp [a, b] at hv
  have h := linear_cyclic_left_zero_pair_bound R
    (transformationConstant a) (transformationConstant b)
    (transformationConstant_mul a) (transformationConstant_mul b _)
    hne
  let e : Function.End (Fin n) ≃ (Fin n → Fin n) :=
    { toFun := fun f i => f i
      invFun := fun f i => f i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : Fintype.card (Function.End (Fin n)) = n ^ n := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  rwa [hc] at h

theorem full_transformation_binary_cyclic_fiber_bound
    {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) (ZMod 2) D) :
    n ^ n * 2 ≤ 2 ^ D := by
  simpa only [ZMod.card] using full_transformation_cyclic_fiber_bound hn R

/-- A concrete certified lower bound; no sharpness claim is made at 25. -/
theorem full_transformation_eight_binary_dimension_at_least_twenty_five {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 8)) (ZMod 2) D) : 25 ≤ D := by
  have h := full_transformation_binary_cyclic_fiber_bound (by decide : 2 ≤ 8) R
  by_contra hD
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D ≤ 24)
  have hbad := h.trans hp
  norm_num at hbad

/-- A certified family of growing binary obstructions, with no logarithms needed. -/
theorem full_transformation_power_two_binary_dimension_lower_bound
    {s D : ℕ} (hs : 0 < s)
    (R : LinearCyclicRep (Function.End (Fin (2 ^ s))) (ZMod 2) D) :
    s * 2 ^ s + 1 ≤ D := by
  have hn : 2 ≤ 2 ^ s := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ s)
    simpa using h
  have h := full_transformation_binary_cyclic_fiber_bound hn R
  have hp : 2 ^ (s * 2 ^ s + 1) ≤ 2 ^ D := by
    simpa only [pow_succ, pow_mul] using h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

theorem full_transformation_affine_linear_dimension_gap
    {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K =
      affineCyclicDimension (Function.End (Fin n)) K + 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let : Nonempty (Fin n) := ⟨a⟩
  have hne : transformationConstant b ≠ transformationConstant a := by
    intro he
    have hab := transformationConstant_injective he
    have hv := congrArg Fin.val hab
    simp [a, b] at hv
  exact left_zero_pair_affine_linear_dimension_gap
    (transformationConstant a) (transformationConstant b)
    (transformationConstant_mul a) (transformationConstant_mul b _) hne

end Fugue
