                                           
                                  

                                                               
                                      
                                           
                                  

                                                      
                                                
                              

                                            
                                        
                                         
                               
                           
import Fugue.Theorem.AffineFamily
import Fugue.Theorem.QuotientRepForward

namespace Fugue

open Polynomial

section

variable {p : ℕ} [Fact p.Prime]

/-- 仿射族的 𝔽_p 实例化缩写。 -/
private noncomputable abbrev aFam : ZMod p × ZMod p → Polynomial (ZMod p) :=
  affineFamily (K := ZMod p)

/-- 仿射 list 的 `foldl` 复合仍是仿射（种子 `X = 1·X+0`）。 -/
private lemma foldl_aff (l : List (Polynomial (ZMod p)))
    (hl : ∀ q ∈ l, ∃ a b, q = C a * X + C b)
    (acc : Polynomial (ZMod p)) (hacc : ∃ a b, acc = C a * X + C b) :
    ∃ a b, l.foldl (fun acc p => p.comp acc) acc = C a * X + C b := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons q l ih =>
    obtain ⟨aq, bq, hq⟩ := hl q List.mem_cons_self
    obtain ⟨aa, ba, ha⟩ := hacc
    simp only [List.foldl_cons]
    apply ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    refine ⟨aq * aa, aq * ba + bq, ?_⟩
    rw [hq, ha]
    exact affPc_comp

/-- 仿射段的 `finψ` 总是仿射：`∃ A B, finψ = C A·X + C B`。 -/
private lemma finψ_aff {m : ℕ} (x : Fin m → ZMod p × ZMod p) :
    ∃ A B, finψ aFam x = C A * X + C B := by
  show ∃ A B, (List.ofFn fun i => aFam (x i)).foldl
    (fun acc p => p.comp acc) X = C A * X + C B
  apply foldl_aff _ _ X ⟨1, 0, by simp⟩
  intro q hq
  rw [List.mem_ofFn] at hq
  obtain ⟨i, rfl⟩ := hq
  exact ⟨(x i).1, (x i).2, rfl⟩

/-- `foldl` 右复合引理（`QuotientRepForward`/`MonomialSummary` 同款）。 -/
private lemma foldl_comp_right (l : List (Polynomial (ZMod p)))
    (a : Polynomial (ZMod p)) :
    l.foldl (fun acc p => p.comp acc) a =
      (l.foldl (fun acc p => p.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (p.comp a), ih (p.comp X), comp_X, comp_assoc]

private lemma finψ_aff_append {m n : ℕ} (x : Fin m → ZMod p × ZMod p)
    (y : Fin n → ZMod p × ZMod p) :
    finψ aFam (Fin.append x y) = (finψ aFam y).comp (finψ aFam x) := by
  show (List.ofFn fun i => aFam (Fin.append x y i)).foldl
    (fun acc p => p.comp acc) X = _
  have hof : (List.ofFn fun i => aFam (Fin.append x y i)) =
      (List.ofFn fun i => aFam (x i)) ++
        (List.ofFn fun i => aFam (y i)) := by
    have hcomp : (fun i => aFam (Fin.append x y i)) =
        aFam ∘ Fin.append x y := rfl
    rw [hcomp, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
      List.ofFn_fin_append, List.map_append,
      ← List.ofFn_comp', ← List.ofFn_comp']
  rw [hof, List.foldl_append, foldl_comp_right]
  rfl

/-- 摘要状态：`finψ` 的截距（`eval 0`）与斜率（`eval 1 − eval 0`）。 -/
private noncomputable def σ2 {m : ℕ} (x : Fin m → ZMod p × ZMod p) :
    Fin 2 → ZMod p :=
  ![ (finψ aFam x).eval 0,
    (finψ aFam x).eval 1 - (finψ aFam x).eval 0 ]

/-- 仿射 merge：`merge (b₁,a₁) (b₂,a₂) = (a₂b₁+b₂, a₂a₁)`
——`(a₂X+b₂) ∘ (a₁X+b₁)` 的坐标实现。 -/
private noncomputable def merge2 (s₁ s₂ : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  ![ s₂ 1 * s₁ 0 + s₂ 0, s₂ 1 * s₁ 1 ]

/-- 点求值 `Eval(b, a, t) = a·t + b`。 -/
private noncomputable def eval2 (s : Fin 2 → ZMod p) (t : ZMod p) : ZMod p :=
  s 1 * t + s 0

private lemma merge2_assoc (s₁ s₂ s₃ : Fin 2 → ZMod p) :
    merge2 (merge2 s₁ s₂) s₃ = merge2 s₁ (merge2 s₂ s₃) := by
  funext i
  fin_cases i <;>
    simp only [merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    ring

private lemma σ2_concat {m n : ℕ} (x : Fin m → ZMod p × ZMod p)
    (y : Fin n → ZMod p × ZMod p) :
    σ2 (Fin.append x y) = merge2 (σ2 x) (σ2 y) := by
  obtain ⟨A₁, B₁, h₁⟩ := finψ_aff x
  obtain ⟨A₂, B₂, h₂⟩ := finψ_aff y
  have happ := finψ_aff_append x y
  funext i
  fin_cases i
  · -- 截距：(ψy∘ψx)(0) = A₂·B₁ + B₂
    simp only [σ2, merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero']
    rw [happ]
    simp only [eval_comp]
    rw [h₁, h₂]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add,
      mul_one]
    ring
  · -- 斜率：(ψy∘ψx)(1) − (ψy∘ψx)(0) = A₂·A₁
    simp only [σ2, merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero', Matrix.cons_val_succ']
    rw [happ]
    simp only [eval_comp]
    rw [h₁, h₂]
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add,
      mul_one]
    ring

private lemma σ2_exact {m : ℕ} (x : Fin m → ZMod p × ZMod p) (t : ZMod p) :
    eval2 (σ2 x) t = (finψ aFam x).eval t := by
  obtain ⟨A, B, h⟩ := finψ_aff x
  simp only [eval2, σ2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add,
    mul_one]
  ring

/-- **仿射族的 `D = 2` 精确摘要**：状态 `(b, a) ∈ 𝔽_p²`，
`merge` 为 `Aff(K)` 半直积律的态实现，`eval` 为 `a·t + b`。
与 `affine_summary_dim_ge_two` 合流：**一切素数 `p`（含 `p = 2`）
最小摘要维数恰为 `D_min = 2`**——计数界第三个紧性实例
（frobenius `D = 1`、单项式 `D = 2` 之后）。 -/
noncomputable def affineSummary :
    FiniteSegmentSummary (affineFamily (K := ZMod p)) 2 where
  merge := merge2
  merge_assoc := merge2_assoc
  eval := eval2
  σ := fun _ x => σ2 x
  concat := fun _ _ x y => σ2_concat x y
  exact := fun _ x t => σ2_exact x t

/-- **仿射族最小摘要维数 `D_min = 2`**：无条件（含 `p = 2`）
——`affine_summary_dim_ge_two` 给下界，`affineSummary` 给见证。 -/
theorem affine_summary_min_dim {p : ℕ} [Fact p.Prime] :
    (∀ {D : ℕ} (_S : FiniteSegmentSummary
        (affineFamily (K := ZMod p)) D), 2 ≤ D) ∧
      Nonempty (FiniteSegmentSummary
        (affineFamily (K := ZMod p)) 2) := by
  refine ⟨?_, ⟨affineSummary⟩⟩
  intro D S
  exact affine_summary_dim_ge_two S

/-- **`affineSummary` 是 eval-忠实的**：`σ` 只读
`(eval 0, eval 1 − eval 0)` 两个 eval-不变量——忠实性
不需要分类定理，比单项式情形更直接。商版 ⟹
（`quotient_rep_of_eval_faithful`）的第三个实例。 -/
theorem affineSummary_eval_faithful :
    (affineSummary (p := p)).EvalFaithful := by
  intro m n x y hev
  show σ2 x = σ2 y
  funext i; fin_cases i
  · simp only [σ2, Matrix.cons_val_zero']
    exact hev 0
  · simp only [σ2, Matrix.cons_val_zero', Matrix.cons_val_succ']
    rw [hev 1, hev 0]

end

end Fugue
