  
                                                       

                                                    
                                

                                                          
                                              
                                                   
                                               
                                                      
                                             

                                
                   
  

import Fugue.Def.EvalQuotient
import Fugue.Theorem.FrobeniusRep
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

private lemma hp_prime : Nat.Prime p := Fact.out
private lemma hp_pos : 0 < p := hp_prime.pos
private lemma hp_ne0 : p ≠ 0 := hp_pos.ne'

/-- Frobenius 正规形的 eval 闭式：只依赖 `shift`。 -/
lemma frobenius_eval_form
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) (x : ZMod p) :
    PolyComp.eval g.1 x = x + FrobeniusRep.shift p g := by
  rw [FrobeniusRep.form g]
  show Polynomial.eval x (X ^ (p ^ FrobeniusRep.idx p g) + C (FrobeniusRep.shift p g)) = _
  rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card_pow]

/-- 生成元的 `PolyComp` 包装——`(evalCon _).Quotient` 的 `Coe`
实例 key 在 `PolyComp` 头符号上，`frobeniusP s` 原生类型是
`Polynomial`，需经本包装给出字面 `PolyComp` 类型。 -/
private noncomputable def genComp (s : ZMod p) : PolyComp (ZMod p) :=
  frobeniusP s

/-- 生成元的 eval 闭式。 -/
private lemma eval_generator (s : ZMod p) (x : ZMod p) :
    PolyComp.eval (genComp s) x = x + s := by
  show Polynomial.eval x (X ^ p + C s) = _
  rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card]

/-- eval-等价 ⟺ 移位坐标相等：商半群由 `shift` 参数化。 -/
theorem frobenius_evalCon_iff_shift
    (g h : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    evalCon (ZMod p) g.1 h.1 ↔ FrobeniusRep.shift p g = FrobeniusRep.shift p h := by
  constructor
  · intro e
    have h0 := e 0
    rw [frobenius_eval_form, frobenius_eval_form, zero_add, zero_add] at h0
    exact h0
  · intro e x
    rw [frobenius_eval_form, frobenius_eval_form, e]

/-- 商类由生成元代表：`⟦g⟧ = ⟦frobeniusP (shift g)⟧`。 -/
theorem frobenius_quotient_eq_generator
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    ((g.1 : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) =
      ((genComp (FrobeniusRep.shift p g) : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) := by
  rw [Con.eq]
  intro x
  rw [frobenius_eval_form, eval_generator]

/-- Frobenius 商半群同构于 `(ZMod p,+)`：`s ↦ ⟦frobeniusP s⟧`
单射、加性、覆盖全部商类——`frobeniusSummary` 的 σ 就是这个
商映射（`∑xᵢ ↦ ⟦X^{p^m}+C∑⟧`）。修正版母定理的第一块精确内容：
摘要维数 = 商半群忠实表示维数 = 1。 -/
theorem frobenius_quotient_iso :
    ∃ φ : ZMod p → (evalCon (ZMod p)).Quotient,
      Function.Injective φ ∧
      (∀ s t : ZMod p, φ (s + t) = φ s * φ t) ∧
      (∀ g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)),
        ∃ s : ZMod p, (g.1 : (evalCon (ZMod p)).Quotient) = φ s) := by
  refine ⟨(fun s =>
    ((genComp s : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient)), ?_, ?_, ?_⟩
  · intro s t e
    have e' : ((genComp s : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) =
        ((genComp t : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) := e
    rw [Con.eq] at e'
    have h0 := e' 0
    change Polynomial.eval 0 (X ^ p + C s) = Polynomial.eval 0 (X ^ p + C t) at h0
    rw [eval_add, eval_pow, eval_X, eval_C, eval_add, eval_pow, eval_X, eval_C,
      zero_pow hp_ne0, zero_add, zero_add] at h0
    exact h0
  · intro s t
    show (↑(genComp (s + t)) : (evalCon (ZMod p)).Quotient) =
        (↑(genComp s : PolyComp (ZMod p))) * (↑(genComp t : PolyComp (ZMod p)))
    rw [← Con.coe_mul, Con.eq]
    intro x
    show Polynomial.eval x (X ^ p + C (s + t)) =
      PolyComp.eval ((genComp s) * (genComp t)) x
    rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card, PolyComp.eval_mul,
      eval_generator, eval_generator, add_assoc, add_comm t s]
  · intro g
    exact ⟨FrobeniusRep.shift p g, frobenius_quotient_eq_generator g⟩

end Fugue
