/-
# 仿射循环表示的齐次提升

本文件把容量阶梯中的仿射到线性桥接写成可审计的 Lean 构造：

* 线性循环表示忘掉线性结构后，可视为零平移的仿射循环表示；
* 在交换半环上，任意 `D` 维仿射循环表示通过
  `[[A_g, b_g], [0, 1]]` 提升为 `D + 1` 维线性循环表示。

第二条是标准齐次坐标嵌入。这里正式保留循环向量和忠实性，因此结论
作用于 `LinearCyclicRep`，而不只是矩阵同态。它给出容量谓词层的
`Nonempty (AffineCyclicRep M K D) →
Nonempty (LinearCyclicRep M K (D + 1))`。
-/

import Fugue.Theorem.AffineCyclicRep

namespace Fugue

variable {M K : Type*} [Monoid M] {D : ℕ}

/-! ## 线性表示到仿射表示：零平移忘却 -/

/-- 线性循环表示是零平移的仿射循环表示。 -/
def LinearCyclicRep.toAffineCyclicRep
    [Semiring K] {D : ℕ} (R : LinearCyclicRep M K D) :
    AffineCyclicRep M K D where
  linear := R.rep.toFun
  offset := fun _ => 0
  map_linear := R.rep.map_mul
  map_offset := by
    intro g h
    simp
  map_one_linear := R.rep.map_one
  map_one_offset := by
    funext i
    simp
  injective := by
    intro g h e
    apply R.rep.injective
    exact congrArg Prod.fst e
  v₀ := R.v₀
  cyclic := by
    simpa using R.cyclic

/-! ## 齐次块矩阵的内部构造 -/

private def offsetMatrix [Semiring K] (v : Fin D → K) :
    Matrix (Fin D) (Fin 1) K :=
  fun i _ => v i

private def affineBlock [Semiring K]
    (R : AffineCyclicRep M K D) (g : M) :
    Matrix (Fin D ⊕ Fin 1) (Fin D ⊕ Fin 1) K :=
  Matrix.fromBlocks (R.linear g) (offsetMatrix (R.offset g))
    (0 : Matrix (Fin 1) (Fin D) K)
    (1 : Matrix (Fin 1) (Fin 1) K)

private def blockVec [Semiring K]
    (R : AffineCyclicRep M K D) : Fin D ⊕ Fin 1 → K :=
  Sum.elim R.v₀ (fun _ => 1)

private lemma affineBlock_one [Semiring K]
    (R : AffineCyclicRep M K D) :
    affineBlock R 1 = 1 := by
  unfold affineBlock
  rw [R.map_one_linear, R.map_one_offset]
  have hz : offsetMatrix (0 : Fin D → K) = 0 := by
    ext i j
    simp [offsetMatrix]
  rw [hz]
  exact Matrix.fromBlocks_one

private lemma affineBlock_mul [Semiring K]
    (R : AffineCyclicRep M K D) (g h : M) :
    affineBlock R (g * h) = affineBlock R g * affineBlock R h := by
  unfold affineBlock
  rw [Matrix.fromBlocks_multiply]
  apply Matrix.fromBlocks_inj.mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [offsetMatrix] using R.map_linear g h
  · funext i j
    fin_cases j
    simp [offsetMatrix, Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using congrFun (R.map_offset g h) i
  · simp
  · simp

private lemma affineBlock_mulVec [Semiring K]
    (R : AffineCyclicRep M K D) (g : M) :
    Matrix.mulVec (affineBlock R g) (blockVec R) =
      Sum.elim (Matrix.mulVec (R.linear g) R.v₀ + R.offset g) (fun _ => 1) := by
  unfold affineBlock
  rw [Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i =>
      simp [blockVec, offsetMatrix, Matrix.mulVec, dotProduct]
  | inr i =>
      fin_cases i
      simp [blockVec, offsetMatrix, Matrix.mulVec, dotProduct]

/-! ## 块矩阵重排到 `Fin (D + 1)` -/

private def affineToLinearMatrix [CommSemiring K]
    (R : AffineCyclicRep M K D) (g : M) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (affineBlock R g)

private def affineToLinearVec [CommSemiring K]
    (R : AffineCyclicRep M K D) : Fin (D + 1) → K :=
  fun i => blockVec R (finSumFinEquiv.symm i)

private lemma affineToLinear_map_mul [CommSemiring K]
    (R : AffineCyclicRep M K D) (g h : M) :
    affineToLinearMatrix R (g * h) =
      affineToLinearMatrix R g * affineToLinearMatrix R h := by
  have hmul := Matrix.reindexLinearEquiv_mul K K
    finSumFinEquiv finSumFinEquiv finSumFinEquiv
    (affineBlock R g) (affineBlock R h)
  calc
    affineToLinearMatrix R (g * h) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (affineBlock R g * affineBlock R h) := by
      unfold affineToLinearMatrix
      rw [affineBlock_mul]
    _ = affineToLinearMatrix R g * affineToLinearMatrix R h := by
      simpa [affineToLinearMatrix, Matrix.coe_reindexLinearEquiv] using hmul.symm

private lemma affineToLinear_map_one [CommSemiring K]
    (R : AffineCyclicRep M K D) :
    affineToLinearMatrix R 1 = 1 := by
  unfold affineToLinearMatrix
  rw [affineBlock_one]
  exact Matrix.reindexLinearEquiv_one K K finSumFinEquiv

private lemma affineToLinear_mulVec [CommSemiring K]
    (R : AffineCyclicRep M K D) (g : M) :
    Matrix.mulVec (affineToLinearMatrix R g) (affineToLinearVec R) =
      fun i => Matrix.mulVec (affineBlock R g) (blockVec R)
        (finSumFinEquiv.symm i) := by
  have h := Matrix.mulVecLin_reindex (R := K) (k := Fin D ⊕ Fin 1)
      (m := Fin (D + 1)) (l := Fin D ⊕ Fin 1) (n := Fin (D + 1))
      finSumFinEquiv finSumFinEquiv (affineBlock R g)
  have h' := congrArg (fun f => f (affineToLinearVec R)) h
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (affineBlock R g)).mulVec (affineToLinearVec R) = _
  calc
    _ = (LinearMap.funLeft K K (⇑finSumFinEquiv.symm))
        ((affineBlock R g).mulVec ((LinearMap.funLeft K K
          (⇑finSumFinEquiv)) (affineToLinearVec R))) := h'
    _ = fun i => Matrix.mulVec (affineBlock R g) (blockVec R)
        (finSumFinEquiv.symm i) := by
      funext i
      simp only [LinearMap.funLeft_apply]
      congr 1
      funext j
      simp [affineToLinearVec, blockVec, LinearMap.funLeft_apply]

private lemma affineToLinear_injective [CommSemiring K]
    (R : AffineCyclicRep M K D) :
    Function.Injective (affineToLinearMatrix R) := by
  intro g h egh
  apply R.injective
  have eblock : affineBlock R g = affineBlock R h := by
    apply (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective
    exact egh
  have eb := Matrix.fromBlocks_inj.mp eblock
  apply Prod.ext
  · exact eb.1
  · funext i
    have hi := congrFun (congrFun eb.2.1 i) (0 : Fin 1)
    simpa [offsetMatrix] using hi

private lemma affineToLinear_cyclic [CommSemiring K]
    (R : AffineCyclicRep M K D) :
    Function.Injective (fun g => Matrix.mulVec (affineToLinearMatrix R g)
      (affineToLinearVec R)) := by
  intro g h egh
  apply R.cyclic
  have eblockvec : Matrix.mulVec (affineBlock R g) (blockVec R) =
      Matrix.mulVec (affineBlock R h) (blockVec R) := by
    funext s
    calc
      Matrix.mulVec (affineBlock R g) (blockVec R) s =
          Matrix.mulVec (affineToLinearMatrix R g) (affineToLinearVec R)
            (finSumFinEquiv s) := by
            simpa only [Equiv.symm_apply_apply] using
              (congrFun (affineToLinear_mulVec R g)
                (finSumFinEquiv s)).symm
      _ = Matrix.mulVec (affineToLinearMatrix R h) (affineToLinearVec R)
            (finSumFinEquiv s) := congrFun egh (finSumFinEquiv s)
      _ = Matrix.mulVec (affineBlock R h) (blockVec R) s := by
            simpa only [Equiv.symm_apply_apply] using
              congrFun (affineToLinear_mulVec R h) (finSumFinEquiv s)
  rw [affineBlock_mulVec, affineBlock_mulVec] at eblockvec
  funext i
  exact congrFun eblockvec (Sum.inl i)

/-! ## 对外接口 -/

/-- 线性循环表示可忘却为零平移的同维仿射循环表示。 -/
def linear_cyclic_to_affine [Semiring K]
    (R : LinearCyclicRep M K D) : AffineCyclicRep M K D :=
  R.toAffineCyclicRep

/-- 任意 `D` 维仿射循环表示可通过齐次坐标提升为 `D + 1` 维线性循环表示。

`K` 取交换半环是为了使用矩阵重排保持乘法的线性等价；对域和交换环这
一条件自动满足。循环向量为 `(v₀, 1)`，因此忠实性和可观测循环性都被
保留，而不只是得到一个矩阵同态。 -/
def affine_cyclic_to_linear [CommSemiring K]
    (R : AffineCyclicRep M K D) : LinearCyclicRep M K (D + 1) := {
  rep := {
    toFun := affineToLinearMatrix R
    map_mul := affineToLinear_map_mul R
    map_one := affineToLinear_map_one R
    injective := affineToLinear_injective R
  }
  v₀ := affineToLinearVec R
  cyclic := affineToLinear_cyclic R
}

/-- 容量谓词层的仿射到线性 `+1` 上界。 -/
theorem affine_nonempty_to_linear_nonempty [CommSemiring K]
    (h : Nonempty (AffineCyclicRep M K D)) :
    Nonempty (LinearCyclicRep M K (D + 1)) := by
  obtain ⟨R⟩ := h
  exact ⟨affine_cyclic_to_linear R⟩

end Fugue
