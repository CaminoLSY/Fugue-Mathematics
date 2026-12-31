  
                                      

                                
                                                  
                                                 
                                 

                                
                                               
                      

                                                       
                                   
                                                 
                                

         

                                                          
                                                    
  

import Fugue.Def.CompositionSemigroup
import Mathlib

namespace Fugue

variable {K : Type*} [CommSemiring K]

/-- eval-等价同余：作为 `K` 上函数相等。comp 兼容——
`eval (a∘c) t = eval a (eval c t)` 两侧的等价都可代入。 -/
def evalCon (K : Type*) [CommSemiring K] : Con (PolyComp K) where  -- K 仍显式：调用点常需指定
  r := fun f g => ∀ x : K, f.eval x = g.eval x
  iseqv :=
    ⟨fun _ _ => rfl,
      fun h x => (h x).symm,
      fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩
  mul' := fun hab hcd t => by
    rw [PolyComp.eval_mul, PolyComp.eval_mul, hab _, hcd t]

/-- eval-等价商半群：`compSemigroup P` 经 `g ↦ ⟦g.1⟧` 映入的
对象层——修正版母定理猜想中「摘要」的数学身份。 -/
abbrev EvalQuotient (K : Type*) [CommSemiring K] : Type _ :=
  (evalCon K).Quotient

/-- **商元的点求值**：`⟦a⟧` 类在 `t` 处取 `a.eval t`——
evalCon 逐点相等恰为此定义的良定义性。商版 ⟸ 方向中
"从摘要态读出 eval 函数"的取数器。 -/
def evalClass (q : EvalQuotient K) (t : K) : K :=
  Quotient.liftOn q (fun a => PolyComp.eval a t) fun _ _ hab => hab t

@[simp]
theorem evalClass_coe (a : PolyComp K) (t : K) :
    evalClass (↑a : EvalQuotient K) t = PolyComp.eval a t := rfl

end Fugue
