import Mathlib

   
                        

                                 
                                        
                                                  

                            
                                                      
                                                    
                                        
  

namespace Fugue

variable {K : Type*} [Field K]

/-- 多项式序列的复合（按施用顺序折叠；复合的单位元是 `X` 而非 `1`）。 -/
noncomputable def listComp (l : List (Polynomial K)) : Polynomial K :=
  l.foldl (fun acc p => p.comp acc) Polynomial.X

/-- 可分解：`f = A ∘ B` 且两因子次数都 ≥ 2
（次数-1 因子是复合的单位，不计为分解）。 -/
def IsDecomposable (f : Polynomial K) : Prop :=
  ∃ A B : Polynomial K, f = A.comp B ∧ 2 ≤ A.natDegree ∧ 2 ≤ B.natDegree

/-- 不可分解：次数 ≥ 2 且不可分解——Ritt 分解的原子。 -/
def Indecomposable (f : Polynomial K) : Prop :=
  2 ≤ f.natDegree ∧ ¬ IsDecomposable f

/-- 完全分解：因子均不可分解，且按序复合还原 `f`。 -/
structure CompleteDecomposition (f : Polynomial K) where
  /-- 分解因子序列（施用顺序：末因子最外层） -/
  factors : List (Polynomial K)
  /-- 每个因子不可分解 -/
  factors_indecomp : ∀ p ∈ factors, Indecomposable p
  /-- 复合还原 `f` -/
  comp_eq : listComp factors = f

end Fugue
