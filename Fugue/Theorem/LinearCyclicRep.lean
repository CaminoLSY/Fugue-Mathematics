/-
# LinearCyclicRep：把线性矩阵作用接回摘要的循环态条件

`MatrixFaithfulRep` 只记录所有状态上的线性作用；精确摘要还需要一个
固定状态，其轨道能区分商元。本文件把这两个要求合成 `LinearCyclicRep`，
并证明它自然给出 `FiniteCyclicRep`。因此“线性容量”与摘要容量的比较
不再混淆忠实作用和可观测循环态。
-/

import Fugue.Theorem.LinearCapacityBound
import Fugue.Theorem.FiniteCyclicRep

namespace Fugue

/-- 线性矩阵作用加一个能区分商元的循环向量。 -/
structure LinearCyclicRep (M K : Type*) [Monoid M] [Semiring K] (D : ℕ) where
  rep : MatrixFaithfulRep M K D
  v₀ : Fin D → K
  cyclic : Function.Injective (fun g => Matrix.mulVec (rep.toFun g) v₀)

/-- 矩阵线性作用忘掉线性结构后，是状态空间上的忠实循环变换表示。 -/
def LinearCyclicRep.toFiniteCyclicRep
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : LinearCyclicRep M K D) :
    FiniteCyclicRep M (Fin D → K) where
  toFun := fun g v => Matrix.mulVec (R.rep.toFun g) v
  map_mul := by
    intro g h
    funext v
    rw [R.rep.map_mul]
    exact (Matrix.mulVec_mulVec v (R.rep.toFun g) (R.rep.toFun h)).symm
  injective := by
    intro g h e
    apply R.rep.injective
    exact Matrix.mulVec_injective e
  v₀ := R.v₀
  cyclic := R.cyclic

/-- 沿幺半群同构运输线性循环表示。 -/
def LinearCyclicRep.transport
    {M N K : Type*} [Monoid M] [Monoid N] [Semiring K] {D : ℕ}
    (e : M ≃* N) (R : LinearCyclicRep M K D) :
    LinearCyclicRep N K D where
  rep := MatrixFaithfulRep.transport e R.rep
  v₀ := R.v₀
  cyclic := by
    intro g h egh
    apply e.symm.injective
    exact R.cyclic egh

/-- `𝔽_p` 加法群的二维齐次矩阵表示确实带有循环向量 `![0,1]`。 -/
theorem additive_zmod_linear_cyclic_two
    {p : ℕ} [Fact p.Prime] :
    Nonempty (LinearCyclicRep (Multiplicative (ZMod p)) (ZMod p) 2) := by
  exact ⟨{
    rep := additive_zmod_matrix_two_rep
    v₀ := ![0, 1]
    cyclic := additive_zmod_matrix_two_cyclic }⟩

/-- 对加法型 Frobenius 商，线性循环状态的精确维数仍为 `2`：
维 `0`、`1` 不可能，维 `2` 由齐次表示实现。 -/
theorem additive_zmod_linear_cyclic_dimension_gap
    {p : ℕ} [Fact p.Prime] :
    (¬ Nonempty (LinearCyclicRep (Multiplicative (ZMod p)) (ZMod p) 0)) ∧
      (¬ Nonempty (LinearCyclicRep (Multiplicative (ZMod p)) (ZMod p) 1)) ∧
      Nonempty (LinearCyclicRep (Multiplicative (ZMod p)) (ZMod p) 2) := by
  refine ⟨?_, ?_, additive_zmod_linear_cyclic_two⟩
  · intro h
    obtain ⟨R⟩ := h
    exact (additive_zmod_linear_dimension_two.1) ⟨R.rep⟩
  · intro h
    obtain ⟨R⟩ := h
    exact (additive_zmod_linear_dimension_two.2.1) ⟨R.rep⟩

end Fugue
