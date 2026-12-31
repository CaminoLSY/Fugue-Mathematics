/-
# FullTransformationTernaryCompression

The six-dimensional odd-plus-augmentation action has an equivariant quotient
onto the four-dimensional odd action. Its kernel is exactly a two-dimensional
graph, and the specified orbit survives precisely outside the prime field.
-/

import Fugue.Theorem.FullTransformationTernaryExtension

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def ternaryAugExtensionMatrix (K : Type*) [Field K] [Algebra (ZMod 3) K]
    (f : Function.End (Fin 3)) : Matrix (Fin 2) (Fin 2) K :=
  (ternaryAugMatrix f).map (algebraMap (ZMod 3) K)

def ternaryAugExtensionAction (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    Function.End (Fin 3) →* Module.End K (Fin 2 → K) where
  toFun f := (ternaryAugExtensionMatrix K f).mulVecLin
  map_one' := by
    simp [ternaryAugExtensionMatrix, ternaryAugMatrix_one]
    rfl
  map_mul' f g := by
    simp only [ternaryAugExtensionMatrix, ternaryAugMatrix_mul, Matrix.map_mul,
      Matrix.mulVecLin_mul]
    rfl

def ternaryCubicExtensionAction (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    Function.End (Fin 3) →* Module.End K ((Fin 4 → K) × (Fin 2 → K)) where
  toFun f := (ternaryOddExtensionAction K f).prodMap (ternaryAugExtensionAction K f)
  map_one' := by
    apply LinearMap.ext
    intro v
    change (ternaryOddExtensionAction K 1 v.1, ternaryAugExtensionAction K 1 v.2) = v
    rw [map_one, map_one]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change ternaryOddExtensionAction K (f * g) v.1 =
        ternaryOddExtensionAction K f (ternaryOddExtensionAction K g v.1)
      rw [map_mul]
      rfl
    · change ternaryAugExtensionAction K (f * g) v.2 =
        ternaryAugExtensionAction K f (ternaryAugExtensionAction K g v.2)
      rw [map_mul]
      rfl

def ternaryCubicExtensionVector (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    (Fin 4 → K) × (Fin 2 → K) :=
  (algebraMap (ZMod 3) K ∘ ternaryCubicVector.1,
    algebraMap (ZMod 3) K ∘ ternaryCubicVector.2)

theorem ternaryCubicExtensionAction_prime_coordinates
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (f : Function.End (Fin 3)) (v : (Fin 4 → ZMod 3) × (Fin 2 → ZMod 3)) :
    ternaryCubicExtensionAction K f
        (algebraMap (ZMod 3) K ∘ v.1, algebraMap (ZMod 3) K ∘ v.2) =
      (algebraMap (ZMod 3) K ∘ (ternaryCubicAction f v).1,
        algebraMap (ZMod 3) K ∘ (ternaryCubicAction f v).2) := by
  apply Prod.ext <;> funext i
  · exact (RingHom.map_mulVec (algebraMap (ZMod 3) K) (ternaryOddMatrix f) v.1 i).symm
  · exact (RingHom.map_mulVec (algebraMap (ZMod 3) K) (ternaryAugMatrix f) v.2 i).symm

theorem ternaryCubicExtensionAction_orbit_injective
    {K : Type*} [Field K] [Algebra (ZMod 3) K] :
    Function.Injective (fun f => ternaryCubicExtensionAction K f
      (ternaryCubicExtensionVector K)) := by
  intro f g hfg
  apply ternaryCubicAction_orbit_injective
  dsimp only at hfg
  rw [ternaryCubicExtensionVector, ternaryCubicExtensionAction_prime_coordinates,
    ternaryCubicExtensionAction_prime_coordinates] at hfg
  apply Prod.ext
  · funext i
    exact (algebraMap (ZMod 3) K).injective
      (congrArg (fun v => v.1 i) hfg)
  · funext i
    exact (algebraMap (ZMod 3) K).injective
      (congrArg (fun v => v.2 i) hfg)

private def augmentationIntoOddMatrix : Matrix (Fin 4) (Fin 2) (ZMod 3) :=
  ![![1, 0], ![0, 1], ![-1, -1], ![0, 0]]

private theorem augmentation_into_odd_matrix_equivariant (f : Function.End (Fin 3)) :
    augmentationIntoOddMatrix * ternaryAugMatrix f =
      ternaryOddMatrix f * augmentationIntoOddMatrix := by
  have h : ∀ a b c : Fin 3,
      augmentationIntoOddMatrix * ternaryAugMatrix ![a, b, c] =
        ternaryOddMatrix ![a, b, c] * augmentationIntoOddMatrix := by decide
  have hf : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
  rw [hf]
  exact h _ _ _

def ternaryAugIntoOdd (K : Type*) [Field K] [Algebra (ZMod 3) K] :
    (Fin 2 → K) →ₗ[K] (Fin 4 → K) :=
  (augmentationIntoOddMatrix.map (algebraMap (ZMod 3) K)).mulVecLin

theorem ternaryAugIntoOdd_apply
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (l : Fin 2 → K) :
    ternaryAugIntoOdd K l = ![l 0, l 1, -l 0 - l 1, 0] := by
  funext i
  fin_cases i <;>
    norm_num [ternaryAugIntoOdd, augmentationIntoOddMatrix, Matrix.map, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  all_goals ring

theorem ternaryAugIntoOdd_injective
    {K : Type*} [Field K] [Algebra (ZMod 3) K] :
    Function.Injective (ternaryAugIntoOdd K) := by
  intro v w hvw
  rw [ternaryAugIntoOdd_apply, ternaryAugIntoOdd_apply] at hvw
  funext i
  fin_cases i
  · exact congrFun hvw 0
  · exact congrFun hvw 1

theorem ternaryAugIntoOdd_equivariant
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (f : Function.End (Fin 3)) (l : Fin 2 → K) :
    ternaryAugIntoOdd K (ternaryAugExtensionAction K f l) =
      ternaryOddExtensionAction K f (ternaryAugIntoOdd K l) := by
  have hm : augmentationIntoOddMatrix.map (algebraMap (ZMod 3) K) *
        ternaryAugExtensionMatrix K f =
      ternaryOddExtensionMatrix K f *
        augmentationIntoOddMatrix.map (algebraMap (ZMod 3) K) := by
    simp only [ternaryAugExtensionMatrix, ternaryOddExtensionMatrix, ← Matrix.map_mul]
    rw [augmentation_into_odd_matrix_equivariant]
  change (augmentationIntoOddMatrix.map (algebraMap (ZMod 3) K)).mulVec
      ((ternaryAugExtensionMatrix K f).mulVec l) =
    (ternaryOddExtensionMatrix K f).mulVec
      ((augmentationIntoOddMatrix.map (algebraMap (ZMod 3) K)).mulVec l)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]

def ternaryCompression {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    ((Fin 4 → K) × (Fin 2 → K)) →ₗ[K] (Fin 4 → K) :=
  LinearMap.fst K _ _ + α • ((ternaryAugIntoOdd K).comp (LinearMap.snd K _ _))

theorem ternaryCompression_apply
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (v : (Fin 4 → K) × (Fin 2 → K)) :
    ternaryCompression α v = v.1 + α • ternaryAugIntoOdd K v.2 := rfl

theorem ternaryCompression_surjective
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Function.Surjective (ternaryCompression α) := by
  intro w
  exact ⟨(w, 0), by simp [ternaryCompression_apply]⟩

theorem ternaryCompression_section
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) (w : Fin 4 → K) :
    ternaryCompression α (w, 0) = w := by simp [ternaryCompression_apply]

theorem ternaryCompression_section_equivariant
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (f : Function.End (Fin 3)) (w : Fin 4 → K) :
    ternaryCubicExtensionAction K f (w, 0) = (ternaryOddExtensionAction K f w, 0) := by
  change (ternaryOddExtensionAction K f w, ternaryAugExtensionAction K f 0) = _
  rw [map_zero]

theorem ternaryCompression_equivariant
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (f : Function.End (Fin 3)) (v : (Fin 4 → K) × (Fin 2 → K)) :
    ternaryCompression α (ternaryCubicExtensionAction K f v) =
      ternaryOddExtensionAction K f (ternaryCompression α v) := by
  change ternaryOddExtensionAction K f v.1 +
      α • ternaryAugIntoOdd K (ternaryAugExtensionAction K f v.2) =
    ternaryOddExtensionAction K f (v.1 + α • ternaryAugIntoOdd K v.2)
  rw [map_add, map_smul, ternaryAugIntoOdd_equivariant]

theorem ternaryCompression_mem_ker_iff
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (v : (Fin 4 → K) × (Fin 2 → K)) :
    v ∈ LinearMap.ker (ternaryCompression α) ↔
      v.1 = -(α • ternaryAugIntoOdd K v.2) := by
  rw [LinearMap.mem_ker, ternaryCompression_apply, add_eq_zero_iff_eq_neg]

theorem ternaryCompression_kernel_finrank
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Module.finrank K (LinearMap.ker (ternaryCompression α)) = 2 := by
  have hr : LinearMap.range (ternaryCompression α) = ⊤ :=
    LinearMap.range_eq_top.mpr (ternaryCompression_surjective α)
  have h := (ternaryCompression α).finrank_range_add_finrank_ker
  rw [hr] at h
  simp [Module.finrank_prod] at h
  omega

theorem ternaryCompression_kernel_invariant
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (f : Function.End (Fin 3)) (v : (Fin 4 → K) × (Fin 2 → K))
    (hv : v ∈ LinearMap.ker (ternaryCompression α)) :
    ternaryCubicExtensionAction K f v ∈ LinearMap.ker (ternaryCompression α) := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [ternaryCompression_equivariant, hv, map_zero]

noncomputable def ternaryCompressionQuotientEquiv
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    (((Fin 4 → K) × (Fin 2 → K)) ⧸ LinearMap.ker (ternaryCompression α)) ≃ₗ[K]
      (Fin 4 → K) :=
  (ternaryCompression α).quotKerEquivOfSurjective (ternaryCompression_surjective α)

theorem ternaryCompressionQuotientEquiv_apply_mk
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (v : (Fin 4 → K) × (Fin 2 → K)) :
    ternaryCompressionQuotientEquiv α (Submodule.Quotient.mk v) = ternaryCompression α v :=
  (ternaryCompression α).quotKerEquivOfSurjective_apply_mk _ v

theorem ternaryCompressionQuotientEquiv_equivariant
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (f : Function.End (Fin 3)) (v : (Fin 4 → K) × (Fin 2 → K)) :
    ternaryCompressionQuotientEquiv α
        (Submodule.Quotient.mk (ternaryCubicExtensionAction K f v)) =
      ternaryOddExtensionAction K f (ternaryCompressionQuotientEquiv α (Submodule.Quotient.mk v)) := by
  rw [ternaryCompressionQuotientEquiv_apply_mk, ternaryCompression_equivariant,
    ternaryCompressionQuotientEquiv_apply_mk]

/-- Transport through the quotient equivalence gives the induced action on
the actual quotient space, including its unit and multiplication laws. -/
noncomputable def ternaryCompressionQuotientAction
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Function.End (Fin 3) →* Module.End K
      (((Fin 4 → K) × (Fin 2 → K)) ⧸ LinearMap.ker (ternaryCompression α)) :=
  ((ternaryCompressionQuotientEquiv α).symm.conjRingEquiv).toMonoidHom.comp
    (ternaryOddExtensionAction K)

theorem ternaryCompressionQuotientAction_intertwines
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (f : Function.End (Fin 3))
    (q : ((Fin 4 → K) × (Fin 2 → K)) ⧸ LinearMap.ker (ternaryCompression α)) :
    ternaryCompressionQuotientEquiv α (ternaryCompressionQuotientAction α f q) =
      ternaryOddExtensionAction K f (ternaryCompressionQuotientEquiv α q) := by
  change ternaryCompressionQuotientEquiv α
      ((ternaryCompressionQuotientEquiv α).symm
        (ternaryOddExtensionAction K f (ternaryCompressionQuotientEquiv α q))) = _
  exact (ternaryCompressionQuotientEquiv α).apply_symm_apply _

theorem ternaryCompressionQuotientAction_mk
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (f : Function.End (Fin 3)) (v : (Fin 4 → K) × (Fin 2 → K)) :
    ternaryCompressionQuotientAction α f (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (ternaryCubicExtensionAction K f v) := by
  apply (ternaryCompressionQuotientEquiv α).injective
  rw [ternaryCompressionQuotientAction_intertwines,
    ternaryCompressionQuotientEquiv_apply_mk, ternaryCompressionQuotientEquiv_apply_mk,
    ternaryCompression_equivariant]

theorem ternaryCompression_quotient_finrank
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Module.finrank K (((Fin 4 → K) × (Fin 2 → K)) ⧸
      LinearMap.ker (ternaryCompression α)) = 4 := by
  simpa using (ternaryCompressionQuotientEquiv α).finrank_eq

theorem ternaryCompression_initial_vector
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    ternaryCompression α (ternaryCubicExtensionVector K) =
      ternaryOddExtensionVector α := by
  have hneg : (-1 : K) + -1 = 1 := by
    have h := congrArg (algebraMap (ZMod 3) K)
      (by decide : (-1 : ZMod 3) + -1 = 1)
    simpa using h
  rw [ternaryCompression_apply, ternaryAugIntoOdd_apply]
  funext i
  fin_cases i <;>
    change algebraMap (ZMod 3) K (ternaryCubicVector.1 _) + α * _ = _
  · change algebraMap (ZMod 3) K (-1) + α * algebraMap (ZMod 3) K 1 = _
    rfl
  · change algebraMap (ZMod 3) K 0 + α * algebraMap (ZMod 3) K 1 = _
    rfl
  · change algebraMap (ZMod 3) K 1 + α *
        (-algebraMap (ZMod 3) K 1 - algebraMap (ZMod 3) K 1) = _
    simp only [map_one, sub_eq_add_neg, hneg]
    change 1 + α * 1 = algebraMap (ZMod 3) K 1 + α * algebraMap (ZMod 3) K 1
    simp
  · change algebraMap (ZMod 3) K 1 + α * 0 = _
    simp
    change 1 = algebraMap (ZMod 3) K 1 + α * algebraMap (ZMod 3) K 0
    simp

theorem ternaryCompression_orbit
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) (f : Function.End (Fin 3)) :
    ternaryCompression α (ternaryCubicExtensionAction K f (ternaryCubicExtensionVector K)) =
      ternaryOddExtensionAction K f (ternaryOddExtensionVector α) := by
  rw [ternaryCompression_equivariant, ternaryCompression_initial_vector]

theorem ternaryCompression_orbit_injective_iff
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Function.Injective (fun f => ternaryCompression α
      (ternaryCubicExtensionAction K f (ternaryCubicExtensionVector K))) ↔
      α ∉ Set.range (algebraMap (ZMod 3) K) := by
  simp only [ternaryCompression_orbit]
  exact ternaryOddExtensionAction_orbit_injective_iff α

theorem ternaryCompression_orbit_difference_mem_ker_iff
    {K : Type*} [Field K] [Algebra (ZMod 3) K] (α : K)
    (hα : α ∉ Set.range (algebraMap (ZMod 3) K)) (f g : Function.End (Fin 3)) :
    ternaryCubicExtensionAction K f (ternaryCubicExtensionVector K) -
        ternaryCubicExtensionAction K g (ternaryCubicExtensionVector K) ∈
      LinearMap.ker (ternaryCompression α) ↔ f = g := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero,
    ternaryCompression_orbit, ternaryCompression_orbit]
  exact (ternaryOddExtensionAction_orbit_injective α hα).eq_iff

end Fugue
