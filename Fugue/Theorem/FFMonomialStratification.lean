  
                                          
                                         
                       

                                          
                                    
                          
                                               
                                       
          

                                      
                                        
                       
  

import Fugue.Theorem.FFMonomialKernel
import Fugue.Theorem.FFMonomialSemidirect
import Fugue.Theorem.FFMonomialCard
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- 零系数单项式类与指数无关：`⟦0·X^a⟧ = ⟦0⟧`——
`monomial a 0` 是零多项式，零类归入常数层。 -/
lemma monoFc_zero_coeff (a : ℕ) :
    (monoFc a (0 : K) : (evalCon K).Quotient) =
      (monoFc 0 (0 : K) : (evalCon K).Quotient) := by
  apply (Con.eq (evalCon K)).mpr
  intro t
  simp [monoFc, PolyComp.eval]

omit [Fintype K] in
/-- **商半群载体刻画**（iff 版分层）：`q` 在单项式族
商半群中 ⟺ `q` 是常数类或正指数类。
`⟹` 是正规形三分归位；`⟸` 是 `monoClass_mem`——
两块都由单项式类组成。 -/
theorem mem_monomial_quotient_iff {q : EvalQuotient K} :
    q ∈ quotientSemigroup (monomialFamily (K := K)) ↔
      q ∈ monomialConstSub (K := K) ∨
        q ∈ monomialPosSub (K := K) := by
  constructor
  · intro hq
    obtain ⟨c, d, hcd⟩ := ff_monomial_normal ⟨q, hq⟩
    by_cases hc : c = 0
    · left
      subst hc
      exact ⟨0, hcd.trans (monoFc_zero_coeff d)⟩
    · by_cases hd : d = 0
      · left
        subst hd
        exact ⟨c, hcd⟩
      · right
        exact ⟨d, c, Nat.one_le_iff_ne_zero.mpr hd, hc, hcd⟩
  · rintro (⟨c, rfl⟩ | ⟨a, c, _, _, rfl⟩) <;> exact monoClass_mem

omit [Fintype K] in
/-- **载体集等式**：`quotientSemigroup monomialFamily`
的载体 = 常数 kernel ∪ 正指数块（`EvalQuotient` 中）。
单项式商结构刻画的收口：`N` 元左零 kernel +
`(N−1)²` 元半直积块，无第三类。 -/
theorem monomial_quotient_carrier :
    (↑(quotientSemigroup (monomialFamily (K := K))) :
        Set (EvalQuotient K)) =
      ↑(monomialConstSub (K := K)) ∪
        ↑(monomialPosSub (K := K)) :=
  Set.ext fun _ => mem_monomial_quotient_iff

end Fugue
