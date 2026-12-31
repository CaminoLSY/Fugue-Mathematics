  
                                        
                             

                                  
                          
                                      
                 
                                       
                                  
                                     

                                
                                           
                               

                                   
                                        
                     
  

import Fugue.Theorem.FFMonomialSpectrum
import Fugue.Theorem.MonomialCardBound
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **双边理想谓词**（乘法结构上）：非空且左右吸收
乘法的集合——半群 kernel 的载体层。 -/
def IsTwoSidedIdeal {α : Type*} [Mul α] (I : Set α) : Prop :=
  I.Nonempty ∧ (∀ x ∈ I, ∀ a : α, x * a ∈ I) ∧
    (∀ x ∈ I, ∀ a : α, a * x ∈ I)

/-- **常数类子半群**：`⟦C c⟧`（`c ∈ K`）——左零性使其
对乘法封闭（`⟦Cc⟧·⟦Cd⟧ = ⟦Cc⟧`），`N` 元左零半群。 -/
def monomialConstSub : Subsemigroup (EvalQuotient K) where
  carrier := {q | ∃ c : K, q = (monoFc 0 c : EvalQuotient K)}
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁, by
      show (monoFc 0 c₁ : EvalQuotient K) * (monoFc 0 c₂ : EvalQuotient K) =
        (monoFc 0 c₁ : EvalQuotient K)
      rw [← Con.coe_mul]
      apply (Con.eq (evalCon K)).mpr
      intro t
      rw [PolyComp.eval_mul]
      simp only [monoFc, PolyComp.eval, eval_monomial, pow_zero, mul_one]⟩

omit [Fintype K] in
/-- **常数左零**：`⟦C c⟧·q = ⟦C c⟧` 对任意商元成立——
常数多项式复合吃掉右因子（ambient 级，不限于单项式类，
也不依赖域的有限性）。 -/
theorem monomial_const_left_zero (c : K) (q : EvalQuotient K) :
    (monoFc 0 c : EvalQuotient K) * q = (monoFc 0 c : EvalQuotient K) := by
  induction q using Quotient.ind with
  | _ r =>
    change (monoFc 0 c : EvalQuotient K) * (r : EvalQuotient K) =
      (monoFc 0 c : EvalQuotient K)
    rw [← Con.coe_mul]
    apply (Con.eq (evalCon K)).mpr
    intro t
    rw [PolyComp.eval_mul]
    simp only [monoFc, PolyComp.eval, eval_monomial, pow_zero, mul_one]

omit [Fintype K] in
/-- **右作用 = 求值**：`q·⟦C c⟧ = ⟦C (evalClass q c)⟧`——
商元右乘常数类，输出恰为该商元在 `c` 处的取值
（任意域成立）。特例 `⟦dX^b⟧·⟦Cc⟧ = ⟦C(d·c^b)⟧`——
kernel 上的右作用即单项式求值本身。 -/
theorem monomial_mul_const_eval (q : EvalQuotient K) (c : K) :
    q * (monoFc 0 c : EvalQuotient K) =
      (monoFc 0 (evalClass q c) : EvalQuotient K) := by
  induction q using Quotient.ind with
  | _ r =>
    change (r : EvalQuotient K) * (monoFc 0 c : EvalQuotient K) =
      (monoFc 0 (evalClass (r : EvalQuotient K) c) : EvalQuotient K)
    rw [← Con.coe_mul]
    apply (Con.eq (evalCon K)).mpr
    intro t
    rw [PolyComp.eval_mul, evalClass_coe]
    simp only [monoFc, PolyComp.eval, eval_monomial, pow_zero, mul_one]

omit [Fintype K] in
/-- **常数块是商全体的双边理想**（ambient 版）：`x` 常数
⟹ `x·q = x`（左零）且 `q·x` 仍常数（`evalClass` 取值）。 -/
theorem monomial_constSub_ideal (x q : EvalQuotient K)
    (hx : x ∈ monomialConstSub (K := K)) :
    x * q ∈ monomialConstSub (K := K) ∧
      q * x ∈ monomialConstSub (K := K) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨⟨c, monomial_const_left_zero c q⟩,
    ⟨evalClass q c, monomial_mul_const_eval q c⟩⟩

omit [Fintype K] in
/-- **常数块是最小双边理想**：`quotientSemigroup
monomialFamily` 的任意双边理想含全部常数类——理想中的
`s` 右乘 `⟦C1⟧` 落出常数（`evalClass s 1`），再被任意
常数左乘铺满（`⟦Cc⟧·⟦Ce⟧ = ⟦Cc⟧`）。 -/
theorem const_mem_of_two_sided_ideal
    {I : Set ↥(quotientSemigroup (monomialFamily (K := K)))}
    (hI : IsTwoSidedIdeal I) (c : K) :
    (⟨(monoFc 0 c : EvalQuotient K), monoClass_mem⟩ :
      ↥(quotientSemigroup (monomialFamily (K := K)))) ∈ I := by
  obtain ⟨hne, hright, hleft⟩ := hI
  obtain ⟨s, hs⟩ := hne
  have hone : s * ⟨(monoFc 0 (1 : K) : EvalQuotient K), monoClass_mem⟩ ∈ I :=
    hright s hs _
  have hc : (⟨(monoFc 0 c : EvalQuotient K), monoClass_mem⟩ :
      ↥(quotientSemigroup (monomialFamily (K := K)))) *
      (s * ⟨(monoFc 0 (1 : K) : EvalQuotient K), monoClass_mem⟩) ∈ I :=
    hleft _ hone _
  have heq : (⟨(monoFc 0 c : EvalQuotient K), monoClass_mem⟩ :
      ↥(quotientSemigroup (monomialFamily (K := K)))) *
      (s * ⟨(monoFc 0 (1 : K) : EvalQuotient K), monoClass_mem⟩) =
      ⟨(monoFc 0 c : EvalQuotient K), monoClass_mem⟩ := by
    apply Subtype.ext
    show (monoFc 0 c : EvalQuotient K) *
      (s.1 * (monoFc 0 (1 : K) : EvalQuotient K)) =
      (monoFc 0 c : EvalQuotient K)
    exact monomial_const_left_zero c _
  rwa [heq] at hc

end Fugue
