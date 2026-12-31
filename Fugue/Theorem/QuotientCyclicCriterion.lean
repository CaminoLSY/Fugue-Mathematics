  
                                       
                                       

                                           
                                    
                                                  
                                            
                                     

                                                   
                               
                                 
                                    
              

                                                
                                        
                          
                               
                                     
  

import Fugue.Theorem.QuotientRepBackward
import Fugue.Theorem.QuotientCountBound
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- **循环向量判据**：`S.merge v₀` 单射 ⟹ `v₀` 是
`evalFaithfulRep` 的循环向量——轨道
`q ↦ merge(v₀, σ̄q)` 是 `merge(v₀,·)` 与 `quotientState`
两单射的复合。frobenius `v₀ = 0`（`merge 0 = id`）与
单项式 `v₀ = ![1,1]`（merge 左单位）的公共推广。 -/
theorem cyclic_vector_of_merge_injective {D : ℕ}
    (S : FiniteSegmentSummary P D) (hf : S.EvalFaithful)
    (v₀ : Fin D → ZMod p) (hinj : Function.Injective (S.merge v₀)) :
    Function.Injective fun q =>
      (evalFaithfulRep P S hf).toFun q v₀ := by
  intro g h e
  apply quotientState_injective P S
  exact hinj e

/-- **⟸ 闭合判据**：eval-忠实摘要 `S` + 商幺半群退化
`hsub`（`quotientMonoid.toSubsemigroup = quotientSemigroup`，
即商像已含幺）+ merge-单射态 `v₀` ⟹ `D` 维精确摘要
（经 `summary_of_cyclic_rep` 独立路径）。半群版
`evalFaithfulRep` 沿 `hsub` 同体搬运为幺半群版表示
（`.1` 商类不变，`map_mul`/`injective` 随之迁移）。 -/
theorem summary_of_faithful_merge_inj {D : ℕ}
    (S : FiniteSegmentSummary P D) (hf : S.EvalFaithful)
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P)
    (v₀ : Fin D → ZMod p) (hinj : Function.Injective (S.merge v₀)) :
    Nonempty (FiniteSegmentSummary P D) := by
  let rep := evalFaithfulRep P S hf
  refine summary_of_cyclic_rep P
    ⟨fun q v => rep.toFun ⟨q.1, le_of_eq hsub q.2⟩ v, ?_, ?_⟩ v₀ ?_
  · intro g h
    exact rep.map_mul ⟨g.1, le_of_eq hsub g.2⟩
      ⟨h.1, le_of_eq hsub h.2⟩
  · intro g h e
    have hv := rep.injective e
    have hv2 : (⟨g.1, le_of_eq hsub g.2⟩ : quotientSemigroup P).1 =
        (⟨h.1, le_of_eq hsub h.2⟩ : quotientSemigroup P).1 :=
      Subtype.ext_iff.mp hv
    exact Subtype.ext hv2
  · intro g h e
    have e2 := quotientState_injective P S (hinj e)
    have hv : (⟨g.1, le_of_eq hsub g.2⟩ : quotientSemigroup P).1 =
        (⟨h.1, le_of_eq hsub h.2⟩ : quotientSemigroup P).1 :=
      Subtype.ext_iff.mp e2
    exact Subtype.ext hv

end Fugue
