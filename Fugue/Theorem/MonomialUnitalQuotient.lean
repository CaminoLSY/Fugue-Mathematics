/-
MonomialUnitalQuotient：单项式商幺半群退化——生成元族
本身已含恒等映射，商幺半群与商半群同体。

与 `FrobeniusUnitalQuotient` 平行但**机制相反**：frobenius
是"商把非含幺半群商成含幺"（`⟦X⟧ = ⟦X^p⟧` 经
`ZMod.pow_card` 的 eval 塌缩在商像中产生单位元）；单项式
族则是**生成元 `monomial 1 1 = X` 本身就是恒等映射**——
`compSemigroup` 在源层面已含幺（退化发生在源而非商像）。

结论用途：`summary_of_cyclic_rep`（⟸ 方向）要求
幺半群版 `KFaithfulRep`（空段 `σ₀` 需 `⟦X⟧` 的商元）。
本文件给出 `quotientMonoid = quotientSemigroup` 的等式，
半群版 `evalFaithfulRep` 经同体搬运即可升格为幺半群版
（`MonomialRepBackward`）。
-/

import Fugue.Theorem.MonomialCardBound
import Fugue.Theorem.QuotientUnitization
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **单项式商像平凡含幺**：`⟦X⟧ ∈ quotientSemigroup
monomialFamily`——见证是生成元 `monomial 1 1 = X` 本身
（对比 frobenius 的 `⟦X⟧ = ⟦X^p⟧` 塌缩见证：本族在源
半群层面已含幺，非商像退化）。 -/
theorem monomial_one_mem_quotient_semigroup :
    ((1 : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) ∈
      quotientSemigroup (monomialFamily (K := ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  refine Subsemigroup.mem_map.mpr ⟨monoFc 1 (1 : ZMod p), ?_, ?_⟩
  · exact Subsemigroup.subset_closure ⟨(1, 1), rfl⟩
  · apply (Con.eq (evalCon (ZMod p))).mpr
    intro t
    show PolyComp.eval (monoFc 1 (1 : ZMod p)) t =
      PolyComp.eval (1 : PolyComp (ZMod p)) t
    show Polynomial.eval t (monomial 1 (1 : ZMod p)) =
      Polynomial.eval t X
    rw [eval_monomial, one_mul, pow_one, eval_X]

/-- **单项式商幺半群 = 商半群**：幺半群元素是生成元的
comp 积或 `X`——前者已在半群像中，`X` 经
`monomial_one_mem_quotient_semigroup` 也在（生成元
`monomial 1 1` 即恒等映射）。 -/
theorem monomial_quotient_monoid_eq_semigroup :
    (quotientMonoid (monomialFamily (K := ZMod p))).toSubsemigroup =
      quotientSemigroup (monomialFamily (K := ZMod p)) := by
  exact quotientMonoid_eq_semigroup_of_one_mem
    (monomialFamily (K := ZMod p))
    monomial_one_mem_quotient_semigroup

end Fugue
