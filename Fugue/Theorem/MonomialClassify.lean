  
                                  
                                              

                                         
                         
                                               
                                           
                                    
                                       

                                      
                                
       

                                              
                                
  

import Fugue.Theorem.MonomialSpectrum
import Fugue.Theorem.FinitePeeling
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- `X^a` 的 `PolyComp` 包装（多项式幂，非 comp 幂）。 -/
private noncomputable def xpC (a : ℕ) : PolyComp (ZMod p) :=
  (X : Polynomial (ZMod p)) ^ a

private lemma xpC_eval (a : ℕ) (t : ZMod p) :
    PolyComp.eval (xpC a) t = t ^ a := by
  show Polynomial.eval t (X ^ a) = t ^ a
  rw [eval_pow, eval_X]

/-- **eval-分类**：`X^a ~ X^b`（全点等值）⟺ `a ≡ b (mod p−1)`。
归一指数 `r_a` 相同的充要条件——两个方向都过
`zmod_pow_period` + `eq_of_forall_eval_eq`。 -/
theorem monomial_evalCon_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalCon (ZMod p) (xpC a) (xpC b) ↔ a ≡ b [MOD p - 1] := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hr_pos : ∀ c : ℕ, 1 ≤ c → (c - 1) % (p - 1) + 1 < p := by
    intro c _hc
    have hlt : (c - 1) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    omega
  constructor
  · -- ⟹：全点等值 → r_a = r_b → a ≡ b
    intro hab
    have hev : ∀ t : ZMod p,
        t ^ ((a - 1) % (p - 1) + 1) = t ^ ((b - 1) % (p - 1) + 1) := by
      intro t
      rw [← zmod_pow_period t a ha, ← zmod_pow_period t b hb,
        ← xpC_eval, ← xpC_eval]
      exact hab t
    have hpoly : (X : Polynomial (ZMod p)) ^ ((a - 1) % (p - 1) + 1) =
        X ^ ((b - 1) % (p - 1) + 1) := by
      apply eq_of_forall_eval_eq
      · rw [natDegree_X_pow]; exact hr_pos a ha
      · rw [natDegree_X_pow]; exact hr_pos b hb
      · intro t; simp only [eval_pow, eval_X]; exact hev t
    have hdeg : (a - 1) % (p - 1) + 1 = (b - 1) % (p - 1) + 1 := by
      have := congrArg natDegree hpoly
      rwa [natDegree_X_pow, natDegree_X_pow] at this
    have hmod : (a - 1) % (p - 1) = (b - 1) % (p - 1) := by omega
    have hsub : (a - 1) ≡ (b - 1) [MOD p - 1] := hmod
    have := hsub.add_right 1
    rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
  · -- ⟸：a ≡ b → r_a = r_b → 全点等值
    intro hab t
    have hsub : (a - 1) ≡ (b - 1) [MOD p - 1] :=
      hab.sub' (iff_of_true ha hb) (Nat.ModEq.refl _)
    have hmod : (a - 1) % (p - 1) = (b - 1) % (p - 1) := hsub
    rw [xpC_eval, xpC_eval, zmod_pow_period t a ha,
      zmod_pow_period t b hb, hmod]

/-- **商类完全分类**：`⟦X^a⟧ = ⟦X^b⟧ ⟺ a ≡ b (mod p−1)`。
单项式复合的 eval-商坐标是**指数 mod (p−1)**——
frobenius `⟦X^p⟧ = ⟦X⟧` 即 `p ≡ 1` 特例；
商半群参数化（指数轨道 `⟨q⟩ ⊆ Z/(p−1)`）的分类基座。 -/
theorem monomial_quotient_classify {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((xpC (p := p) a : (evalCon (ZMod p)).Quotient) =
      (xpC (p := p) b : (evalCon (ZMod p)).Quotient)) ↔ a ≡ b [MOD p - 1] := by
  rw [Con.eq (evalCon (ZMod p))]
  exact monomial_evalCon_iff ha hb

end Fugue
