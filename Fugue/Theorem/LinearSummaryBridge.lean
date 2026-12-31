/-
# LinearSummaryBridge：线性循环状态回到残差摘要

`LinearCyclicRep` 只记录齐次矩阵作用；`FaithfulSummaryWitness` 还需要把
段的商类读回状态。循环向量正好提供这条读出，因此可以把线性循环表示
限制到 `quotientMonoid P` 的可达部分，再调用残差摘要的反向构造。

这个桥接不声称线性容量等于集合容量：它只说明“一个给定的线性循环表示
可以被解释成同维的残差摘要”。维数下界仍由线性范畴自身的表示障碍决定。
-/

import Fugue.Theorem.LinearCyclicRep
import Fugue.Theorem.QuotientRepBackward

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- 把 `quotientMonoid P` 上的线性循环表示限制到其可达商半群，
同时忘掉矩阵结构得到 `KFaithfulRep`。 -/
noncomputable def LinearCyclicRep.toKFaithfulRep
    {D : ℕ}
    (R : LinearCyclicRep (quotientMonoid P) (ZMod p) D) :
    KFaithfulRep ((quotientMonoid P).toSubsemigroup) D where
  toFun := fun g v =>
    Matrix.mulVec (R.rep.toFun (⟨g.1, g.2⟩ : quotientMonoid P)) v
  map_mul := by
    intro g h
    funext v
    have hmul :
        (⟨(g * h).1, (g * h).2⟩ : quotientMonoid P) =
          (⟨g.1, g.2⟩ : quotientMonoid P) *
            (⟨h.1, h.2⟩ : quotientMonoid P) := by
      apply Subtype.ext
      rfl
    rw [hmul, R.rep.map_mul]
    exact (Matrix.mulVec_mulVec v
      (R.rep.toFun (⟨g.1, g.2⟩ : quotientMonoid P))
      (R.rep.toFun (⟨h.1, h.2⟩ : quotientMonoid P))).symm
  injective := by
    intro g h e
    apply Subtype.ext
    have e' :
        R.rep.toFun (⟨g.1, g.2⟩ : quotientMonoid P) =
          R.rep.toFun (⟨h.1, h.2⟩ : quotientMonoid P) :=
      Matrix.mulVec_injective e
    exact congrArg Subtype.val (R.rep.injective e')

/-- **线性循环表示 → 同维残差摘要**：
任意 `D` 维齐次线性循环表示都给出一个 `D` 维
`FaithfulSummaryWitness`。循环向量是必要的，因为一般忠实矩阵作用的单个
轨道未必分离所有商元。 -/
theorem faithful_summary_of_linear_cyclic_rep
    {D : ℕ}
    (R : LinearCyclicRep (quotientMonoid P) (ZMod p) D) :
    Nonempty (FaithfulSummaryWitness P D) := by
  exact faithful_summary_of_cyclic_rep P
    (R.toKFaithfulRep P) R.v₀ (by
      intro g h e
      apply R.cyclic
      exact e)

end Fugue
