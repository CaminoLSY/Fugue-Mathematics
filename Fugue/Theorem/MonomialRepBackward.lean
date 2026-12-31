/-
MonomialRepBackward：单项式族上的 ⟸ 实例化——摘要⇄表示
往返在单项式族闭合。

`summary_of_cyclic_rep`（商版 ⟸）的第二个实例检验：
单项式商**幺半群** `quotientMonoid monomialFamily` 的
𝔽_p² 忠实表示 + 循环向量 `v₀ = ![1,1]` ⟹ 二维精确摘要
（再造 `monomialSummary` 的 D=2 见证，经完全独立的路径：
表示 → 摘要）。

关键构造：

- **幺半群 = 半群**：`monomial_quotient_monoid_eq_semigroup`
  （`X = monomial 1 1` 是生成元，源已含幺）给出子半群同体
  等式，`qDown` 把幺半群商元下沉为半群商元——半群版
  `evalFaithfulRep` 随之升格为幺半群版表示（`monoidRep`），
  乘法结构与忠实性经 `qDown_mul`/`qDown_injective` 搬运；
- **循环向量 = merge 左单位**：`v₀ = ![1,1]` 是 merge 的
  左单位（`monomialSummary_merge_unit`），轨道
  `q ↦ ρ(q)![1,1] = merge(![1,1], σ̄(qDown q)) = σ̄(qDown q)`
  即 `quotientState` 自身——轨道单射性就是
  `quotientState_injective`，无需新证明。

对比两个已有实例的循环向量：frobenius 用 `v₀ = 0`
（`ρ(q)(0) = q` 恒等读出商元，平凡）；仿射用 `v₀ = (0,1)`
（斜率坐标读出 `a`）；单项式用 `![1,1]`——读出的是
`quotientState` 全态。"取 merge 单位态为循环向量"是
`evalFaithfulRep` 型表示的通用配方。
-/

import Fugue.Theorem.MonomialUnitalQuotient
import Fugue.Theorem.MonomialRepForward
import Fugue.Theorem.QuotientRepBackward
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- 幺半群商元下沉到商半群（`monomial_quotient_monoid_eq_semigroup`
给出的子半群同体搬运——`.1` 商类不变，成员证明沿等式迁移）。 -/
private noncomputable def qDown :
    ↥((quotientMonoid (monomialFamily (K := ZMod p))).toSubsemigroup) →
      ↥(quotientSemigroup (monomialFamily (K := ZMod p))) :=
  fun q => ⟨q.1, le_of_eq monomial_quotient_monoid_eq_semigroup q.2⟩

private lemma qDown_mul (g h : ↥((quotientMonoid
    (monomialFamily (K := ZMod p))).toSubsemigroup)) :
    qDown (g * h) = qDown g * qDown h := Subtype.ext rfl

private lemma qDown_injective :
    Function.Injective (qDown (p := p)) := fun g h e => by
  have hv : (qDown g).1 = (qDown h).1 := Subtype.ext_iff.mp e
  exact Subtype.ext hv

/-- **单项式商幺半群的 𝔽_p² 忠实表示**：半群版
`evalFaithfulRep` 经 `qDown` 下沉——幺半群与半群同体，
`map_mul`/`injective` 随之搬运。 -/
private noncomputable def monoidRep :
    KFaithfulRep ((quotientMonoid
      (monomialFamily (K := ZMod p))).toSubsemigroup) 2 where
  toFun := fun q v => (evalFaithfulRep (monomialFamily (K := ZMod p))
    monomialSummary monomialSummary_eval_faithful).toFun (qDown q) v
  map_mul := fun g h => by
    have hm := (evalFaithfulRep (monomialFamily (K := ZMod p))
      monomialSummary monomialSummary_eval_faithful).map_mul
        (qDown g) (qDown h)
    rw [← qDown_mul] at hm
    exact hm
  injective := fun g h e =>
    qDown_injective ((evalFaithfulRep (monomialFamily (K := ZMod p))
      monomialSummary monomialSummary_eval_faithful).injective e)

/-- **单项式往返闭合**：商幺半群忠实表示 + 循环向量
`v₀ = ![1,1]`（merge 左单位——轨道 `ρ(q)v₀ = σ̄(qDown q)`
恒等读出商态，轨道单射性即 `quotientState_injective`）
⟹ 二维精确摘要。`summary_of_cyclic_rep` 的第二个实例，
与 `monomial_quotient_rep`/`monomialSummary` 构成单项式
摘要 ⇄ 表示的完整往返。 -/
theorem monomial_rep_backward :
    Nonempty (FiniteSegmentSummary (monomialFamily (K := ZMod p)) 2) := by
  refine summary_of_cyclic_rep (monomialFamily (K := ZMod p))
    monoidRep ![1, 1] ?_
  intro g h e
  have e2 : quotientState (monomialFamily (K := ZMod p))
      monomialSummary (qDown g) =
      quotientState (monomialFamily (K := ZMod p))
        monomialSummary (qDown h) := by
    have e' : monomialSummary.merge ![1, 1]
        (quotientState (monomialFamily (K := ZMod p))
          monomialSummary (qDown g)) =
        monomialSummary.merge ![1, 1]
          (quotientState (monomialFamily (K := ZMod p))
            monomialSummary (qDown h)) := e
    rwa [monomialSummary_merge_unit, monomialSummary_merge_unit] at e'
  exact qDown_injective
    (quotientState_injective _ monomialSummary e2)

end Fugue
