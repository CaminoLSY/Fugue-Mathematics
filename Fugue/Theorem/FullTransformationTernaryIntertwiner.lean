/-
# FullTransformationTernaryIntertwiner

In characteristic three the odd four-dimensional action admits no nonzero
equivariant linear map to the natural three-dimensional action. Any separating
three-dimensional target is naturally coordinatized by its constant orbit,
so this also excludes further equivariant orbit-preserving compression.
-/

import Fugue.Theorem.FullTransformationTernaryCompression

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem ternaryOddExtension_natural_matrix_intertwiner_eq_zero
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (B : Matrix (Fin 3) (Fin 4) K)
    (hB : ∀ f : Function.End (Fin 3), B * ternaryOddExtensionMatrix K f =
      finitePushforwardMatrix (K := K) f * B) : B = 0 := by
  classical
  have h3 : (3 : K) = 0 := by
    have : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
    exact CharP.cast_eq_zero K 3
  have h01 : B 0 3 = B 1 3 := by
    have h := congrFun (congrFun (hB (![1, 0, 2] : Function.End (Fin 3))) 0) 3
    norm_num [ternaryOddExtensionMatrix, ternaryOddMatrix, ternaryOddMap,
      finitePushforwardMatrix, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ] at h
    exact h
  have h02 : B 0 3 = B 2 3 := by
    have h := congrFun (congrFun (hB (![2, 1, 0] : Function.End (Fin 3))) 0) 3
    norm_num [ternaryOddExtensionMatrix, ternaryOddMatrix, ternaryOddMap,
      finitePushforwardMatrix, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ] at h
    exact h
  have hs : B 0 3 + (B 1 3 + B 2 3) = 0 := by
    rw [← h01, ← h02]
    calc
      B 0 3 + (B 0 3 + B 0 3) = (3 : K) * B 0 3 := by ring
      _ = 0 := by rw [h3, zero_mul]
  have hc (i j : Fin 3) : B i j.castSucc = 0 := by
    have h := congrFun (congrFun (hB (fun _ : Fin 3 => j)) i) 3
    fin_cases i <;> fin_cases j <;>
      norm_num [ternaryOddExtensionMatrix, ternaryOddMatrix, ternaryOddMap,
        finitePushforwardMatrix, Matrix.map_apply, Matrix.mul_apply,
        Fin.sum_univ_succ, hs] at h ⊢
    all_goals exact h
  have hz11 : B 1 1 = 0 := hc 1 1
  have hz23 : B 2 3 = 0 := by
    have h := congrFun (congrFun (hB (![0, 0, 1] : Function.End (Fin 3))) 1) 3
    norm_num [ternaryOddExtensionMatrix, ternaryOddMatrix, ternaryOddMap,
      finitePushforwardMatrix, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ] at h
    rw [hz11] at h
    exact h.symm
  have hz03 : B 0 3 = 0 := h02.trans hz23
  have hz13 : B 1 3 = 0 := h01.symm.trans hz03
  ext i j
  fin_cases j
  · exact hc i 0
  · exact hc i 1
  · exact hc i 2
  · fin_cases i
    · exact hz03
    · exact hz13
    · exact hz23

/-- Every equivariant K-linear map from the odd module to the natural module
vanishes, not merely maps induced by a chosen compression parameter. -/
theorem ternaryOddExtension_natural_intertwiner_eq_zero
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (P : (Fin 4 → K) →ₗ[K] (Fin 3 → K))
    (hP : ∀ (f : Function.End (Fin 3)) (v : Fin 4 → K),
      P (ternaryOddExtensionAction K f v) =
        (finitePushforwardMatrix (K := K) f).mulVec (P v)) : P = 0 := by
  have hm (f : Function.End (Fin 3)) :
      P.comp (Matrix.toLin' (ternaryOddExtensionMatrix K f)) =
        (Matrix.toLin' (finitePushforwardMatrix (K := K) f)).comp P := by
    apply LinearMap.ext
    intro v
    exact hP f v
  have hb : ∀ f : Function.End (Fin 3), LinearMap.toMatrix' P * ternaryOddExtensionMatrix K f =
      finitePushforwardMatrix (K := K) f * LinearMap.toMatrix' P := by
    intro f
    have h := congrArg (fun q => LinearMap.toMatrix' q) (hm f)
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using h
  have hz := ternaryOddExtension_natural_matrix_intertwiner_eq_zero (LinearMap.toMatrix' P) hb
  apply LinearMap.toMatrix'.injective
  simpa using hz

/-- A separating three-dimensional target is natural in its constant-orbit
basis, so the obstruction covers all such targets and all linear intertwiners. -/
theorem ternaryOddExtension_cyclic_three_intertwiner_eq_zero
    {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (R : LinearCyclicRep (Function.End (Fin 3)) K 3)
    (P : (Fin 4 → K) →ₗ[K] (Fin 3 → K))
    (hP : ∀ (f : Function.End (Fin 3)) (v : Fin 4 → K),
      P (ternaryOddExtensionAction K f v) = (R.rep.toFun f).mulVec (P v)) : P = 0 := by
  classical
  let w : Fin 3 → Fin 3 → K := fun i => (R.rep.toFun (transformationConstant i)).mulVec R.v₀
  have hi := full_transformation_constant_orbit_independent R (0 : Fin 3) 1 (by decide)
  change LinearIndependent K w at hi
  let B := basisOfLinearIndependentOfCardEqFinrank hi
    (by simp : Fintype.card (Fin 3) = Module.finrank K (Fin 3 → K))
  have hB (i : Fin 3) : B i = w i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi _) i
  have hw (f : Function.End (Fin 3)) (i : Fin 3) :
      (R.rep.toFun f).mulVec (w i) = w (f i) := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, ← R.rep.map_mul, transformation_mul_constant]
  have hbase (i : Fin 3) : B.equivFun (w i) = finiteBasisVector i := by
    rw [← hB]
    funext j
    simp only [Module.Basis.equivFun_self, finiteBasisVector]
    split_ifs <;> rfl
  have hact (f : Function.End (Fin 3)) (x : Fin 3 → K) :
      B.equivFun ((R.rep.toFun f).mulVec x) =
        (finitePushforwardMatrix (K := K) f).mulVec (B.equivFun x) := by
    have ht := congrArg (fun v => (R.rep.toFun f).mulVec v) (B.sum_repr x)
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hB, hw] at ht
    have hh := congrArg B.equivFun ht.symm
    simp only [map_sum, map_smul, hbase] at hh
    calc
      B.equivFun ((R.rep.toFun f).mulVec x) = ∑ i, B.repr x i • finiteBasisVector (f i) := hh
      _ = (finitePushforwardMatrix (K := K) f).mulVec (B.equivFun x) := by
        conv_rhs => rw [← finiteBasisVector_sum (B.equivFun x)]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul,
          Module.Basis.equivFun_apply]
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun y : Fin 3 → K => B.repr x i • y)
          (finitePushforwardMatrix_basis (K := K) f i).symm
  let Q : (Fin 4 → K) →ₗ[K] (Fin 3 → K) := B.equivFun.toLinearMap.comp P
  have hQ : ∀ (f : Function.End (Fin 3)) (v : Fin 4 → K),
      Q (ternaryOddExtensionAction K f v) =
        (finitePushforwardMatrix (K := K) f).mulVec (Q v) := by
    intro f v
    change B.equivFun (P (ternaryOddExtensionAction K f v)) = _
    rw [hP, hact]
    rfl
  have hz := ternaryOddExtension_natural_intertwiner_eq_zero Q hQ
  apply LinearMap.ext
  intro v
  apply B.equivFun.injective
  have hv := congrArg (fun q : (Fin 4 → K) →ₗ[K] (Fin 3 → K) => q v) hz
  simpa [Q] using hv

end Fugue
