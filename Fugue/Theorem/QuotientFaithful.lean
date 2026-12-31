/-
# QuotientFaithful：无限域上 eval-商忠实（商 ≅ 半群自身）

`Polynomial.funext`（无限整域上多项式由全部取值唯一决定）使
`evalCon` 在无限域上退化为**等式**——商映射 `⟦·⟧` 是乘法双射。

含义：修正版母定理在 ℝ（及一切无限域）上**退回原猜想**
（`PositiveMotherConjecture` 的 `FaithfulRep` 右项）——eval-商
只在有限域（frobenius 型塌缩，`FrobeniusQuotient`）才产生
真修正。这解释了为何 shift/scale 两例"商=自身"而同维。
-/

import Fugue.Def.EvalQuotient
import Mathlib

namespace Fugue

/-- 无限域上 eval-等价即相等：`evalCon` 退化为等式关系。 -/
theorem evalCon_eq_of_infinite {K : Type*} [Field K] [Infinite K]
    {a b : PolyComp K} (h : evalCon K a b) : a = b :=
  Polynomial.funext h

/-- 无限域上商映射双射：eval-商与 `PolyComp K` 乘法同构。
修正版猜想在无限域上退回 `PositiveMotherConjecture` 的形式依据。 -/
noncomputable def evalQuotientMulEquivSelf {K : Type*} [Field K] [Infinite K] :
    PolyComp K ≃* EvalQuotient K :=
  MulEquiv.ofBijective (Con.mk' (evalCon K))
    ⟨fun _a _b e => evalCon_eq_of_infinite ((Con.eq (evalCon K)).mp e),
      Con.mk'_surjective⟩

end Fugue
