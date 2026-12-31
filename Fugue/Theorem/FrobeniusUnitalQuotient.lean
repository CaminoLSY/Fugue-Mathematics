/-
FrobeniusUnitalQuotient：frobenius 商幺半群退化——eval-商
给非含幺半群补上单位元。

结构事实：`compSemigroup frobeniusP` 不含 `X`（生成元次数 ≥ p，
comp 积次数只增），但其 eval-商像**已经含幺**：
`⟦X⟧ = ⟦X^p⟧ = ⟦frobeniusP 0⟧`（`ZMod.pow_card`：`t^p = t`）。
于是 `quotientMonoid frobeniusP = quotientSemigroup frobeniusP`
——商把非含幺半群商成了**含幺**半群（其实即群 Z/p）。

这解释了 `frobenius_quotient_rep`（半群版）为何不经幺半群
升格就直接可用：该商半群秘密地已是幺半群。一般结论：
**eval-商可在半群层面新增单位元**——商幺半群与商半群
是否相等是退化判据。
-/

import Fugue.Def.QuotientRep
import Fugue.Theorem.FiniteCollapse
import Fugue.Theorem.FrobeniusQuotient
import Fugue.Theorem.QuotientUnitization
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- `frobeniusP` 的 `PolyComp` 包装（同 `genComp` 模式）。 -/
private noncomputable def φC (s : ZMod p) : PolyComp (ZMod p) :=
  frobeniusP s

/-- **商像已含幺**：`⟦X⟧ ∈ quotientSemigroup frobeniusP`——
见证是 `frobeniusP 0 = X^p + C 0`，其 eval `t ↦ t^p` 与 `X`
在 `ZMod p` 上逐点相等（`ZMod.pow_card`）。 -/
theorem frobenius_one_mem_quotient_semigroup :
    ((1 : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) ∈
      quotientSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)) := by
  refine Subsemigroup.mem_map.mpr ⟨φC 0, ?_, ?_⟩
  · exact Subsemigroup.subset_closure ⟨0, rfl⟩
  · apply (Con.eq (evalCon (ZMod p))).mpr
    intro t
    show PolyComp.eval (φC 0) t = PolyComp.eval (1 : PolyComp (ZMod p)) t
    show Polynomial.eval t (X ^ p + C (0 : ZMod p)) = Polynomial.eval t X
    rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card]
    simp only [add_zero]

/-- **frobenius 商幺半群 = 商半群**：幺半群元素是生成元的
comp 积或 `X`——前者已在半群像中，后者经
`frobenius_one_mem_quotient_semigroup` 也在。 -/
theorem frobenius_quotient_monoid_eq_semigroup :
    (quotientMonoid (frobeniusP : ZMod p → Polynomial (ZMod p))).toSubsemigroup =
      quotientSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)) := by
  exact quotientMonoid_eq_semigroup_of_one_mem
    (frobeniusP : ZMod p → Polynomial (ZMod p))
    frobenius_one_mem_quotient_semigroup

end Fugue
