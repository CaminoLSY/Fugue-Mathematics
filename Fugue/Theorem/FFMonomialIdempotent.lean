  
                                     

              
                            
                                      
                                         
                                    
                                 
                                  

                          
                                              
                                          
                    

                                     
                          
                 
  

import Fugue.Theorem.FFMonomialJClass
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- **常数类全幂等**：`⟦Cc⟧² = ⟦Cc⟧`——左零律的
`q := ⟦Cc⟧` 特例（任意域成立）。 -/
theorem monomial_const_idempotent (c : K) :
    (monoFc 0 c : EvalQuotient K) * (monoFc 0 c : EvalQuotient K) =
      (monoFc 0 c : EvalQuotient K) :=
  monomial_const_left_zero c _

/-- **正指数幂等 iff**：`⟦cX^a⟧² = ⟦cX^a⟧` ⟺
`a² ≡ a (mod N−1) ∧ c^a = 1`。
`x² = ⟦c·c^a·X^{a²}⟧` 经双坐标分类拆为
`c·c^a = c`（`c ≠ 0` 消去得 `c^a = 1`）与
`a² ≡ a`。 -/
theorem monomial_pos_idempotent_iff {a : ℕ} {c : K} (ha : 1 ≤ a)
    (hc : c ≠ 0) :
    (monoFc a c : EvalQuotient K) * (monoFc a c : EvalQuotient K) =
      (monoFc a c : EvalQuotient K) ↔
      a * a ≡ a [MOD Fintype.card K - 1] ∧ c ^ a = 1 := by
  rw [ff_monomial_quotient_mul]
  have hcoef : c * c ^ a ≠ 0 := mul_ne_zero hc (pow_ne_zero a hc)
  constructor
  · intro h
    obtain ⟨he, hr⟩ := (ff_monomial_quotient_iff (K := K)
      (Nat.mul_le_mul ha ha) ha).mp h
    exact ⟨hr hcoef, mul_left_cancel₀ hc (he.trans (mul_one c).symm)⟩
  · rintro ⟨hr, he⟩
    apply (ff_monomial_quotient_iff (K := K) (Nat.mul_le_mul ha ha) ha).mpr
    exact ⟨by rw [he, mul_one], fun _ => hr⟩

/-- **单项代表幂等 iff**：`⟦X^a⟧² = ⟦X^a⟧` ⟺ `a` 是
`Z/(N−1)` 幂等剩余（`c = 1` 时系数条件 `1^a = 1`
自动成立）。 -/
theorem monomial_one_idempotent_iff {a : ℕ} (ha : 1 ≤ a) :
    (monoFc a (1 : K) : EvalQuotient K) *
        (monoFc a (1 : K) : EvalQuotient K) =
      (monoFc a (1 : K) : EvalQuotient K) ↔
      a * a ≡ a [MOD Fintype.card K - 1] := by
  rw [monomial_pos_idempotent_iff ha one_ne_zero, one_pow]
  simp

/-- **商半群幂等元全分类**：`q² = q` ⟺ `q` 是常数类，
或 `q = ⟦cX^a⟧`（`c ≠ 0`，`a ≥ 1`）满足
`a² ≡ a (mod N−1) ∧ c^a = 1`。
载体二分（`mem_monomial_quotient_iff`）+
两分支幂等判定的合成。 -/
theorem monomial_quotient_idempotent_iff
    (q : ↥(quotientSemigroup (monomialFamily (K := K)))) :
    q * q = q ↔
      (∃ c : K, q.1 = (monoFc 0 c : EvalQuotient K)) ∨
        (∃ a : ℕ, ∃ c : K, 1 ≤ a ∧ c ≠ 0 ∧
          q.1 = (monoFc a c : EvalQuotient K) ∧
          a * a ≡ a [MOD Fintype.card K - 1] ∧ c ^ a = 1) := by
  rw [Subtype.ext_iff]
  change q.1 * q.1 = q.1 ↔ _
  constructor
  · intro hsq
    rcases (mem_monomial_quotient_iff.mp q.2) with ⟨c, hc⟩ | ⟨a, c, ha, hcnz, hc⟩
    · exact Or.inl ⟨c, hc⟩
    · obtain ⟨hr, he⟩ := (monomial_pos_idempotent_iff (K := K) ha hcnz).mp
        (hc ▸ hsq)
      exact Or.inr ⟨a, c, ha, hcnz, hc, hr, he⟩
  · rintro (⟨c, hc⟩ | ⟨a, c, ha, hcnz, hc, hr, he⟩)
    · rw [hc]
      exact monomial_const_left_zero c _
    · rw [hc]
      exact (monomial_pos_idempotent_iff (K := K) ha hcnz).mpr ⟨hr, he⟩

end Fugue
