import Fugue.Def.CompositionSemigroup
import Fugue.Theorem.T3_7_Peeling

   
                              

                                                              
                                
          

   
                                                          
   

                                                
                                  
                                    
         

                              
                                         
  

namespace Fugue
namespace PolynomialStepFamily

open Polynomial

variable (F : PolynomialStepFamily)

/-- 折叠分解（`T3_7_Peeling.foldl_comp` 的同型局部副本）：
把折叠初值换成右复合因子。 -/
private lemma foldl_comp_right (l : List (Polynomial ℝ)) (a : Polynomial ℝ) :
    l.foldl (fun acc p => p.comp acc) a =
      (l.foldl (fun acc p => p.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (p.comp a), ih (p.comp X), comp_X, comp_assoc]

/-- 段映射拼接分解：`ψ_{m+n}(x ⊕ y) = ψ_n(y) ∘ ψ_m(x)`——
先输入的 `x` 段在复合内层（先作用），后输入的 `y` 段在外层。 -/
theorem ψ_append {m n : ℕ} (x : Fin m → F.U) (y : Fin n → F.U) :
    F.ψ (Fin.append x y) = (F.ψ y).comp (F.ψ x) := by
  show (List.ofFn fun i => F.P (Fin.append x y i)).foldl
      (fun acc p => p.comp acc) X = _
  have hof : (List.ofFn fun i => F.P (Fin.append x y i)) =
      (List.ofFn fun i => F.P (x i)) ++ (List.ofFn fun i => F.P (y i)) := by
    have hcomp : (fun i => F.P (Fin.append x y i)) = F.P ∘ Fin.append x y := rfl
    rw [hcomp, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
      List.ofFn_fin_append, List.map_append,
      ← List.ofFn_comp', ← List.ofFn_comp']
  rw [hof, List.foldl_append, foldl_comp_right]
  rfl

/-- 折叠内保区间：若列表中每个多项式都把 `I` 映入 `I`，
则其折叠复合的求值也把 `h ∈ I` 留在 `I` 内。 -/
private lemma foldl_maps_I (l : List (Polynomial ℝ))
    (hl : ∀ p ∈ l, ∀ t ∈ F.I, p.eval t ∈ F.I)
    {h : ℝ} (hh : h ∈ F.I) :
    (l.foldl (fun acc p => p.comp acc) X).eval h ∈ F.I := by
  induction l generalizing h with
  | nil => simpa using hh
  | cons p l ih =>
    simp only [List.foldl_cons, comp_X]
    rw [foldl_comp_right, eval_comp]
    exact ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      (hl p List.mem_cons_self h hh)

/-- **复合段映射保持状态区间**：`(ψ_m x).eval : I → I`——
`P_maps_I` 沿段长归纳提升（求值时内层先作用，逐叶保区间）。 -/
theorem ψ_maps_I {m : ℕ} (x : Fin m → F.U) {h : ℝ} (hh : h ∈ F.I) :
    (F.ψ x).eval h ∈ F.I := by
  show ((List.ofFn fun i => F.P (x i)).foldl
      (fun acc p => p.comp acc) X).eval h ∈ F.I
  apply foldl_maps_I
  · intro p hp t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact F.P_maps_I (x i) t ht
  · exact hh

                                                     
                            
                                                             

                                        
                            
                              
                                  
                   
theorem eval_merge_segments {D : ℕ} (S : ContinuousSegmentSummary F D)
    {m n : ℕ} (x : Fin m → F.U) (y : Fin n → F.U)
    {h : ℝ} (hh : h ∈ F.I) :
    S.eval (S.merge (S.σ m x) (S.σ n y)) h =
      S.eval (S.σ n y) (S.eval (S.σ m x) h) := by
  have hmem : S.eval (S.σ m x) h ∈ F.I := by
    rw [S.exact m x h hh]; exact F.ψ_maps_I x hh
  rw [← S.concat m n x y, S.exact (m + n) (Fin.append x y) h hh,
    F.ψ_append, eval_comp, ← S.exact m x h hh, ← S.exact n y _ hmem]

end PolynomialStepFamily
end Fugue
