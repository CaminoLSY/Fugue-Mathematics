import Fugue.Def.SegmentSummary
import Fugue.Theorem.T3_7_Peeling
import Fugue.Theorem.InvarianceOfDomain

   
                                     

                                
                                                   
                                            
      

            

                                                      
                                                           
             
                                               
                                       
                                                
                                                      
                                            
                                
                                               
                                           
  

namespace Fugue

/-- `I` 内蕴非空 ⇒ `I` 含一个实数区间 ⇒ `I` 无限。 -/
lemma I_infinite (F : PolynomialStepFamily) : Set.Infinite F.I := by
  obtain ⟨x, hx⟩ := F.I_interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hbi : (Metric.ball x ε).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  exact Set.Infinite.mono (fun y hy => interior_subset (hball hy)) hbi

/-- **摘要单射（代数部分，全证）**：`σ_m x = σ_m y` ⇒ 两多项式在 `I` 上
逐点一致 ⇒（`I` 无限）`ψ_m x = ψ_m y` ⇒（剥离定理）`x = y`。 -/
lemma σ_injective (F : PolynomialStepFamily) (D : ℕ)
    (S : ContinuousSegmentSummary F D) (m : ℕ) : Function.Injective (S.σ m) := by
  intro x y hxy
  have hpoly : F.ψ x = F.ψ y := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact Set.Infinite.mono
      (fun t ht => by
        show (F.ψ x).eval t = (F.ψ y).eval t
        rw [← S.exact m x t ht, ← S.exact m y t ht, hxy])
      (I_infinite F)
  exact F.theorem_3_7_peeling m hpoly

/-- **Theorem 3.7（维数下界，Borsuk–Ulam 为显式假设）**：在 Theorem 3.7 的
族假设与 Borsuk–Ulam 假设 `hborsuk` 下，
任何对 `F` 精确的连续段摘要的维数 `D` 满足 `D ≥ m` 对一切 `m` 成立。 -/
theorem theorem_3_7_no_summary (hborsuk : BorsukUlam) (F : PolynomialStepFamily) (D : ℕ)
    (S : ContinuousSegmentSummary F D) (m : ℕ) : D ≥ m := by
  by_contra hlt
  push Not at hlt
  -- `V := U^m ⊆ ℝ^m`：有限个开集的乘积，非空（`U` 非空）
  have hV : IsOpen (Set.univ.pi fun _ : Fin m => F.U) :=
    isOpen_set_pi Set.finite_univ fun i _ => F.U_open
  have hVne : (Set.univ.pi fun _ : Fin m => F.U).Nonempty := by
    rw [Set.univ_pi_nonempty_iff]
    exact fun _ => F.U_nonempty
  have hmem : ∀ x : ↥(Set.univ.pi fun _ : Fin m => F.U), ∀ i, x.1 i ∈ F.U :=
    fun x i => Set.mem_univ_pi.mp x.2 i
  -- `g : ↥V → (Fin m → ↥U)`：把开集元素看作输入序列，坐标级连续、单射
  let g : ↥(Set.univ.pi fun _ : Fin m => F.U) → (Fin m → ↥F.U) :=
    fun x i => ⟨x.1 i, hmem x i⟩
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    show Continuous fun x : ↥(Set.univ.pi fun _ : Fin m => F.U) =>
      (⟨x.1 i, hmem x i⟩ : ↥F.U)
    exact Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val)
      fun x => hmem x i
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hxy i)
  -- `σ_m ∘ g : ↥V → ℝ^D` 连续单射，与 `D < m` 矛盾（B–U 假设下的维数下界）
  have hD := dimension_le_of_continuous_injective hborsuk hV hVne
    ((S.σ_cont m).comp hg) ((σ_injective F D S m).comp hg_inj)
  omega

/-- **Theorem 3.7（不存在性，Borsuk–Ulam 为显式假设）**：在 Borsuk–Ulam
假设 `hborsuk` 下，不存在任何有限维的、对 `F` 精确的连续段摘要；
正则（局部 Lipschitz，Definition 3.4 本体）摘要经 `toContinuous` 归入此类，
同样不存在。 -/
theorem theorem_3_7_nonexistence (hborsuk : BorsukUlam) (F : PolynomialStepFamily) :
    ¬ ∃ (D : ℕ) (_ : ContinuousSegmentSummary F D), True := by
  rintro ⟨D, S, _⟩
  exact Nat.not_succ_le_self D (theorem_3_7_no_summary hborsuk F D S (D + 1))

end Fugue
