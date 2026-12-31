  
                                     
                                

                                 
                                   
                            
                                          
                                      
                           

                                           
                                       
                                       
                            
                                                     
                          
        
  

import Fugue.Theorem.FFMonomialKernel
import Fugue.Theorem.FFMonomialStratification
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **正指数元 `a` 的主理想载体**（`quotientSemigroup
monomialFamily` 的子集）：kernel（全部常数类）∪
指数类被 `a` 整除的正指数类——`r ≡ a·b (mod N−1)`
（`b ≥ 1`）的 `⟦eX^r⟧`。 -/
def posPrincipalIdeal (a : ℕ) :
    Set ↥(quotientSemigroup (monomialFamily (K := K))) :=
  {x | (∃ c : K, x = ⟨(monoFc 0 c : EvalQuotient K), monoClass_mem⟩) ∨
       ∃ e : K, e ≠ 0 ∧ ∃ r : ℕ, 1 ≤ r ∧
         (∃ b : ℕ, 1 ≤ b ∧ r ≡ a * b [MOD Fintype.card K - 1]) ∧
         x = ⟨(monoFc r e : EvalQuotient K), monoClass_mem⟩}

/-- **主理想候选确为双边理想**：kernel 左零且右作用落
常数；倍数块中 `pos×pos` 指数相乘保持 `a`-倍数性，
`pos×const` 经 `evalClass` 落 kernel。 -/
theorem posPrincipalIdeal_isIdeal (a : ℕ) :
    IsTwoSidedIdeal (posPrincipalIdeal (K := K) a) := by
  have h0 : (⟨(monoFc 0 (0 : K) : EvalQuotient K), monoClass_mem⟩ :
        ↥(quotientSemigroup (monomialFamily (K := K)))) ∈
          posPrincipalIdeal (K := K) a :=
    Or.inl ⟨0, rfl⟩
  refine ⟨⟨_, h0⟩, ?_, ?_⟩
  · rintro x (⟨c, rfl⟩ | ⟨e, he, r, hr, ⟨b, hb, hrb⟩, rfl⟩) ⟨s, hs⟩
    · exact Or.inl ⟨c, Subtype.ext (monomial_const_left_zero c s)⟩
    · rcases (mem_monomial_quotient_iff.mp hs) with ⟨d, rfl⟩ |
        ⟨s', d, hs', hd, rfl⟩
      · exact Or.inl ⟨evalClass _ d,
          Subtype.ext (monomial_mul_const_eval _ d)⟩
      · exact Or.inr ⟨e * d ^ r, mul_ne_zero he (pow_ne_zero r hd),
          r * s', Nat.mul_le_mul hr hs',
          ⟨b * s', Nat.mul_le_mul hb hs',
            by have h1 := hrb.mul_right s'; rwa [mul_assoc] at h1⟩,
          Subtype.ext ff_monomial_quotient_mul⟩
  · rintro x (⟨c, rfl⟩ | ⟨e, he, r, hr, ⟨b, hb, hrb⟩, rfl⟩) ⟨s, hs⟩
    · exact Or.inl ⟨evalClass s c,
        Subtype.ext (monomial_mul_const_eval s c)⟩
    · rcases (mem_monomial_quotient_iff.mp hs) with ⟨d, rfl⟩ |
        ⟨s', d, hs', hd, rfl⟩
      · exact Or.inl ⟨d, Subtype.ext (monomial_const_left_zero d _)⟩
      · exact Or.inr ⟨d * e ^ s', mul_ne_zero hd (pow_ne_zero s' he),
          s' * r, Nat.mul_le_mul hs' hr,
          ⟨s' * b, Nat.mul_le_mul hs' hb,
            by have h1 := hrb.mul_left s'; rwa [mul_left_comm] at h1⟩,
          Subtype.ext ff_monomial_quotient_mul⟩

/-- **生成元在主理想中**（`a ≥ 1` 保证 `⟦cX^a⟧` 是正
指数类，`b = 1` 见证倍数性）。 -/
theorem posPrincipalIdeal_mem {a : ℕ} {c : K}
    (ha : 1 ≤ a) (hc : c ≠ 0) :
    (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
        ↥(quotientSemigroup (monomialFamily (K := K)))) ∈
      posPrincipalIdeal (K := K) a :=
  Or.inr ⟨c, hc, a, ha, ⟨1, le_refl 1, by rw [mul_one]⟩, rfl⟩

/-- **主理想最小性**：任何含 `⟦cX^a⟧` 的双边理想都
包含 `posPrincipalIdeal a`——kernel 由
`const_mem_of_two_sided_ideal` 兜底，倍数块经左乘
`⟦e·c^{−b} X^b⟧` 落到 `⟦eX^{ab}⟧ = ⟦eX^r⟧`。 -/
theorem ideal_absorbs_posIdealExp {a : ℕ} {c : K}
    (ha : 1 ≤ a) (hc : c ≠ 0)
    {I : Set ↥(quotientSemigroup (monomialFamily (K := K)))}
    (hI : IsTwoSidedIdeal I)
    (hmem : (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
        ↥(quotientSemigroup (monomialFamily (K := K)))) ∈ I) :
    posPrincipalIdeal (K := K) a ⊆ I := by
  rintro x (⟨d, rfl⟩ | ⟨e, he, r, hr, ⟨b, hb, hrb⟩, rfl⟩)
  · exact const_mem_of_two_sided_ideal hI d
  · have hf : e * (c ^ b)⁻¹ ≠ 0 :=
      mul_ne_zero he (inv_ne_zero (pow_ne_zero b hc))
    have hmul := hI.2.2 _ hmem
      ⟨(monoFc b (e * (c ^ b)⁻¹) : EvalQuotient K), monoClass_mem⟩
    have heq : ((⟨(monoFc b (e * (c ^ b)⁻¹) : EvalQuotient K),
            monoClass_mem⟩ *
          ⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))).1 =
          (monoFc r e : EvalQuotient K)) := by
      show (monoFc b (e * (c ^ b)⁻¹) : EvalQuotient K) *
          (monoFc a c : EvalQuotient K) = _
      rw [ff_monomial_quotient_mul]
      have hcoef : e * (c ^ b)⁻¹ * c ^ b = e := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hc), mul_one]
      rw [hcoef]
      exact (ff_monomial_quotient_iff (K := K) (Nat.mul_le_mul hb ha) hr).mpr
        ⟨rfl, fun _ => (mul_comm b a).symm ▸ hrb.symm⟩
    have hsub : (⟨(monoFc b (e * (c ^ b)⁻¹) : EvalQuotient K),
          monoClass_mem⟩ *
        ⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K)))) =
        ⟨(monoFc r e : EvalQuotient K), monoClass_mem⟩ :=
      Subtype.ext heq
    rwa [hsub] at hmul

end Fugue
