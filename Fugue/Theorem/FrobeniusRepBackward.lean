/-
FrobeniusRepBackward：frobenius 上的 ⟸ 实例化——摘要⇄表示往返闭合。

`summary_of_cyclic_rep`（商版 ⟸）的首个实例检验：frobenius 商
**幺半群** `quotientMonoid frobeniusP` 的 𝔽_p¹ 忠实表示 +
循环向量 `v₀ = 0` ⟹ 一维精确摘要（再造 `frobeniusSummary`
的 D=1 见证，经完全独立的路径：表示 → 摘要）。

关键事实：复合幺半群元（生成元 `X^p + C s` 的任意 comp 积与
`X`）的 eval 闭式都是 `x ↦ x + (0 点求值)`——深度被 Frobenius
抹除，幺半群正规形由 0 点求值参数化（`monoid_eval_form`）。
于是 `evalClass q.1 0` 是商幺半群的单射坐标：

- 表示 `toFun q v i := v i + evalClass q.1 0`（𝔽_p¹ 平移）；
- 循环向量 `v₀ = 0`：`ρ(q)(0) i = evalClass q.1 0` 读回坐标，
  坐标单射即轨道单射。

对比 `frobenius_quotient_rep`（半群版显式构造）：本文件走
幺半群版 + `evalClass` 公共 API，且多过一道循环向量检验。
-/

import Fugue.Def.QuotientRep
import Fugue.Theorem.FiniteCollapse
import Fugue.Theorem.QuotientRepBackward
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

private lemma hp_ne0 : p ≠ 0 := (Fact.out : Nat.Prime p).pos.ne'

/-- **复合幺半群正规形的 eval 闭式**：`compMonoid frobeniusP` 的
每个元（`X^p + C s` 的 comp 积与 `X`）都 eval 为
`x ↦ x + a.eval 0`——深度消失（`ZMod.pow_card`/`pow_card_pow`），
0 点求值是唯一坐标。归纳基：`X ↦ x+0`；生成元 `x↦x+s`；
乘法保持加法合成。 -/
private lemma monoid_eval_form {a : PolyComp (ZMod p)}
    (ha : a ∈ compMonoid (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    ∀ x : ZMod p, PolyComp.eval a x = x + PolyComp.eval a 0 := by
  induction ha using Submonoid.closure_induction with
  | mem a hgen =>
    obtain ⟨s, rfl⟩ := hgen
    intro x
    show Polynomial.eval x (X ^ p + C s) = x + Polynomial.eval 0 (X ^ p + C s)
    rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card,
      eval_add, eval_pow, eval_X, eval_C, zero_pow hp_ne0, zero_add]
  | one =>
    intro x
    show Polynomial.eval x X = x + Polynomial.eval 0 X
    rw [eval_X, eval_X]
    exact (add_zero x).symm
  | mul a b _ _ iha ihb =>
    intro x
    rw [PolyComp.eval_mul a b x, ihb x, iha (x + PolyComp.eval b 0),
      PolyComp.eval_mul a b 0, iha (PolyComp.eval b 0)]
    exact add_assoc _ _ _

/-- 商幺半群元由 0 点 eval 坐标单射决定：`evalClass q.1 0`
相等 ⟹ evalCon ⟹ 类相等。 -/
private lemma evalClass_inj_on_monoid
    {g h : ↥(quotientMonoid (frobeniusP : ZMod p → Polynomial (ZMod p))).toSubsemigroup}
    (e : evalClass g.1 0 = evalClass h.1 0) : g = h := by
  obtain ⟨a, ha, hga⟩ := Submonoid.mem_map.mp g.2
  obtain ⟨b, hb, hgb⟩ := Submonoid.mem_map.mp h.2
  have hga' : g.1 = ((a : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) :=
    hga.symm
  have hgb' : h.1 = ((b : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) :=
    hgb.symm
  have hab : evalCon (ZMod p) a b := by
    intro t
    rw [monoid_eval_form ha t, monoid_eval_form hb t]
    have ea : PolyComp.eval a 0 = PolyComp.eval b 0 := by
      rw [hga', hgb'] at e
      exact e
    rw [ea]
  apply Subtype.ext
  show g.1 = h.1
  rw [hga', hgb']
  exact (Con.eq (evalCon (ZMod p))).mpr hab

/-- **frobenius 商幺半群的 𝔽_p¹ 忠实表示**（幺半群版，走
`evalClass` 公共 API——对比 `frobenius_quotient_rep` 的半群版
`qshift` 构造）。 -/
private noncomputable def monoidRep :
    KFaithfulRep ((quotientMonoid
      (frobeniusP : ZMod p → Polynomial (ZMod p))).toSubsemigroup) 1 where
  toFun := fun q v => fun i => v i + evalClass q.1 0
  map_mul := fun g h => by
    obtain ⟨a, ha, hga⟩ := Submonoid.mem_map.mp g.2
    obtain ⟨b, hb, hgb⟩ := Submonoid.mem_map.mp h.2
    funext v i
    show v i + evalClass (g * h).1 0 = v i + evalClass h.1 0 + evalClass g.1 0
    have hga' : g.1 = ((a : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) :=
      hga.symm
    have hgb' : h.1 = ((b : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) :=
      hgb.symm
    have hmul : (g * h).1 =
        ((a * b : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) := by
      have h1 : (g * h).1 = g.1 * h.1 := rfl
      rw [h1, hga', hgb', ← Con.coe_mul]
    have hg0 : evalClass g.1 0 = PolyComp.eval a 0 := by
      rw [hga']; rfl
    have hh0 : evalClass h.1 0 = PolyComp.eval b 0 := by
      rw [hgb']; rfl
    rw [hmul, evalClass_coe, PolyComp.eval_mul a b 0,
      monoid_eval_form ha (PolyComp.eval b 0), hg0, hh0]
    exact (add_assoc _ _ _).symm
  injective := fun g h e => by
    have e0 : (0 : ZMod p) + evalClass g.1 0 = 0 + evalClass h.1 0 :=
      congrFun (congrFun e (0 : Fin 1 → ZMod p)) 0
    exact evalClass_inj_on_monoid (by simpa using e0)

/-- **frobenius 往返闭合**：商幺半群忠实表示 + 循环向量
`v₀ = 0`（`ρ(q)(0)` 即 `evalClass` 坐标——坐标单射 ⟹ 轨道
单射）⟹ 一维精确摘要。`summary_of_cyclic_rep` 的首个实例，
与 `frobenius_quotient_rep`/`frobeniusSummary` 构成
摘要 ⇄ 表示的完整往返。 -/
theorem frobenius_rep_backward :
    Nonempty (FiniteSegmentSummary (frobeniusP : ZMod p → Polynomial (ZMod p)) 1) := by
  refine summary_of_cyclic_rep _ monoidRep (fun _ : Fin 1 => (0 : ZMod p)) ?_
  intro g h e
  have e0 : (0 : ZMod p) + evalClass g.1 0 = 0 + evalClass h.1 0 :=
    congrFun e 0
  exact evalClass_inj_on_monoid (by simpa using e0)

end Fugue
