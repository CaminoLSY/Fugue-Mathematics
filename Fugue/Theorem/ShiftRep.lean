import Fugue.Def.CompositionSemigroup
import Fugue.Theorem.Q1Collapse

   
                                

                                                
                             

                                                            
                                                  
                                      
                                                         
                                                              

                                                   
                                       
                                        
  

namespace Fugue

open Polynomial

/-- 平移半群元素都是平移：`g ∈ compSemigroup shiftFamily.P` 时
`g.eval t = t + g.eval 0` 对一切 `t` 成立。
生成元 `X + C a` 显然满足；`comp` 保持该形：
`(f*g).eval t = f.eval (g.eval t) = g.eval t + f.eval 0`，
而 `(f*g).eval 0 = g.eval 0 + f.eval 0`——闭包归纳（`t` 泛化）。 -/
lemma shift_semigroup_form {g : PolyComp ℝ}
    (hg : g ∈ compSemigroup shiftFamily.P) (t : ℝ) :
    g.eval t = t + g.eval 0 := by
  induction hg using Subsemigroup.closure_induction generalizing t with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    simp [shiftFamily, PolyComp.eval, eval_add, eval_X, eval_C]
  | mul a b ha hb iha ihb =>
    rw [PolyComp.eval_mul, PolyComp.eval_mul, iha, ihb, iha (b.eval 0)]
    ring

/-- **平移族的忠实表示**：`compSemigroup shiftFamily.P ≅ (ℝ,+)` 经
`t ↦ (s ↦ s + t)` 忠实作用于 `ℝ¹`。
`toFun g` 是 `ℝ¹` 上平移 `g.eval 0` 的自映射；
`map_mul` 即 `eval 0` 在 comp 乘法下的可加性；
忠实性由平移形 `g.eval t = t + g.eval 0` + `Polynomial.funext` 给出。 -/
noncomputable def shiftRep : FaithfulRep shiftFamily.P 1 where
  toFun := fun g => fun s => s + fun _ => (g.1 : PolyComp ℝ).eval 0
  map_mul := fun g h => by
    funext s j
    have hgh : ((g * h).1 : PolyComp ℝ).eval 0
        = (h.1 : PolyComp ℝ).eval 0 + (g.1 : PolyComp ℝ).eval 0 := by
      show ((g.1 * h.1 : PolyComp ℝ)).eval 0 = _
      rw [PolyComp.eval_mul, shift_semigroup_form g.2]
    show s j + ((g * h).1 : PolyComp ℝ).eval 0
        = s j + (h.1 : PolyComp ℝ).eval 0 + (g.1 : PolyComp ℝ).eval 0
    rw [hgh, ← add_assoc]
  injective := fun g h heq => by
    have hev : (g.1 : PolyComp ℝ).eval 0 = (h.1 : PolyComp ℝ).eval 0 := by
      have h0 := congrFun (congrFun heq (fun _ => (0 : ℝ))) 0
      simpa using h0
    have hfun : ∀ r : ℝ, (g.1 : PolyComp ℝ).eval r
        = (h.1 : PolyComp ℝ).eval r := fun r => by
      rw [shift_semigroup_form g.2 r, shift_semigroup_form h.2 r, hev]
    exact Subtype.ext (Polynomial.funext hfun)
  continuous := fun g => continuous_id.add continuous_const

end Fugue
