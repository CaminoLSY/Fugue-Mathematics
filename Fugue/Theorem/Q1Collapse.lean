import Mathlib

   
                                                   

                                                                       
                                            
                                                
                                     

                                                             
                          

                                                                
                                                    
                                                              
                                               
                                                     
                                                               
                                                                   
                                                        
                                                    
                                           
                                               

                     

                                                    
                                           
                                   
                          
                                                         
                                             
                                                   
  

namespace Fugue

/-- 仿射步映射族：`PolynomialStepFamily`（`Fugue/Def/PolynomialFamily.lean`）
的 q = 1 平行版本。`I`/`U`/`P` 各字段与其同构，
固定次数换成 `natDegree = 1`（`natDegree = 1` 蕴含首项系数 ≠ 0），
不再携带 `r` 字段——本文件研究的是「仅去掉 q ≥ 2」这一处改动。 -/
structure AffineStepFamily where
  /-- 状态区间 `I ⊆ ℝ`（序连通集，即区间） -/
  I : Set ℝ
  I_ord : Set.OrdConnected I
  I_interior_nonempty : (interior I).Nonempty
  /-- 参数开集 `U ⊆ ℝ`（非空） -/
  U : Set ℝ
  U_open : IsOpen U
  U_nonempty : U.Nonempty
  /-- 步映射族 `x ↦ P_x`，均为 1 次多项式（仿射、非常数） -/
  P : U → Polynomial ℝ
  P_degree : ∀ x : U, (P x).natDegree = 1
  /-- 每张步映射把 `I` 映入 `I` -/
  P_maps_I : ∀ x : U, ∀ h ∈ I, (P x).eval h ∈ I

namespace AffineStepFamily

variable (F : AffineStepFamily)

/-- 段映射 `ψ_m(x) = P_{x_m} ∘ ⋯ ∘ P_{x_1}`——与
`PolynomialStepFamily.ψ`（`Fugue/Def/PolynomialFamily.lean`）逐字同构：
同一 foldl 复合语义、同一复合单位元 `X`（`m = 0` 时为恒等，空复合的正确语义）。 -/
noncomputable def ψ {m : ℕ} (x : Fin m → F.U) : Polynomial ℝ :=
  (List.ofFn fun i => F.P (x i)).foldl (fun acc p => p.comp acc) Polynomial.X

end AffineStepFamily

/-- 平移族：`P_x(h) = h + x`，`I = U = ℝ`。次数恰为 1，把 ℝ 映入 ℝ，
参数域全开。子前导比 `r(x) = c₀/c₁ = x/1 = x` 在 U 上单射。 -/
noncomputable def shiftFamily : AffineStepFamily where
  I := Set.univ
  I_ord := Set.ordConnected_univ
  I_interior_nonempty := ⟨0, by simp⟩
  U := Set.univ
  U_open := isOpen_univ
  U_nonempty := ⟨0, trivial⟩
  P := fun x => Polynomial.X + Polynomial.C (x : ℝ)
  P_degree := fun _ => Polynomial.natDegree_X_add_C _
  P_maps_I := fun _ _ _ => trivial

/-- foldl 泛化引理：从 `X + C s` 起步折叠一列平移多项式得 `X + C (s + Σ l)`。
步进：`P_a ∘ (X + C s) = (X + C s) + C a = X + C (s + a)`。 -/
private lemma foldl_shift_gen (l : List ℝ) :
    ∀ s : ℝ, (l.map fun a => Polynomial.X + Polynomial.C a).foldl
        (fun acc p => p.comp acc) (Polynomial.X + Polynomial.C s) =
      Polynomial.X + Polynomial.C (s + l.sum) := by
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    have hstep : (Polynomial.X + Polynomial.C a).comp
        (Polynomial.X + Polynomial.C s) = Polynomial.X + Polynomial.C (s + a) := by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        add_assoc, ← Polynomial.C_add]
    simp only [List.map_cons, List.foldl_cons, hstep, ih (s + a), List.sum_cons]
    rw [add_assoc]

/-- `foldl_shift_gen` 在 `s = 0`（即初值 `X`）时的形式。 -/
private lemma foldl_shift (l : List ℝ) :
    (l.map fun a => Polynomial.X + Polynomial.C a).foldl
        (fun acc p => p.comp acc) Polynomial.X =
      Polynomial.X + Polynomial.C l.sum := by
  cases l with
  | nil => simp
  | cons a l =>
    have hstep : (Polynomial.X + Polynomial.C a).comp Polynomial.X
        = Polynomial.X + Polynomial.C a := by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp only [List.map_cons, List.foldl_cons, hstep, foldl_shift_gen _ a, List.sum_cons]

/-- 平移族的段映射只记录输入总和：`ψ_m(x) = X + C (∑ i, xᵢ)`。
m 个输入经复合塌缩进 1 个自由度——q ≥ 2 时的次数倍增
（`natDegree_ψ : deg ψ_m = q^m`）在 q = 1 处失效。 -/
lemma shift_ψ {m : ℕ} (x : Fin m → shiftFamily.U) :
    shiftFamily.ψ x = Polynomial.X + Polynomial.C (∑ i, (x i : ℝ)) := by
  have hmap : (List.ofFn fun i => shiftFamily.P (x i))
      = (List.ofFn fun i => (x i : ℝ)).map fun a => Polynomial.X + Polynomial.C a :=
    List.ofFn_comp' (fun i => (x i : ℝ)) (fun a => Polynomial.X + Polynomial.C a)
  show (List.ofFn fun i => shiftFamily.P (x i)).foldl
      (fun acc p => p.comp acc) Polynomial.X = _
  rw [hmap, foldl_shift, Fin.sum_ofFn]

/-- 连续仿射段摘要：`ContinuousSegmentSummary`
（`Fugue/Def/SegmentSummary.lean`）的仿射版七字段镜像——
merge（结合）/ eval / σ / concat（代数性）/ exact（精确性）/ σ_cont（连续性）。
不可直接复用原结构：它绑定 `PolynomialStepFamily`（q ≥ 2），
这正是本文件要平行重建的原因。 -/
structure ContinuousAffineSummary (F : AffineStepFamily) (D : ℕ) where
                                                             
  merge : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  merge_assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  /-- 求值 `Eval : ℝ^D → ℝ → ℝ`（摘要 + 入射状态 → 出射状态） -/
  eval : (Fin D → ℝ) → ℝ → ℝ
  /-- 段摘要 `σ_m`，`m = 1` 时为叶子编码 -/
  σ : (m : ℕ) → (Fin m → F.U) → (Fin D → ℝ)
  /-- 代数性：`q(S₁S₂) = q(S₁) ⊕ q(S₂)` -/
  concat : ∀ (m n : ℕ) (x : Fin m → F.U) (y : Fin n → F.U),
      σ (m + n) (Fin.append x y) = merge (σ m x) (σ n y)
  /-- 精确性：`Eval(σ_m(x), h) = ψ_m(x)(h)` 对一切 `h ∈ I` -/
  exact : ∀ (m : ℕ) (x : Fin m → F.U) (h : ℝ), h ∈ F.I →
      eval (σ m x) h = (F.ψ x).eval h
  /-- 连续类正则性：每个 `σ_m : U^m → ℝ^D` 连续 -/
  σ_cont : ∀ m : ℕ, Continuous (σ m)

/-- 平移族上的 D = 1 精确连续段摘要：摘要 = 输入总和，merge = 逐点加法，
求值 = `s₀ + h`。摘要维数与段长无关——q = 1 时 Theorem 3.7 的
「D ≥ m 对一切 m」整体失效（对照 `theorem_3_7_no_summary`）；
正则（局部 Lipschitz）摘要在此连续摘要之上同样可造。 -/
def shiftSummary : ContinuousAffineSummary shiftFamily 1 where
  merge := fun a b => a + b
  merge_assoc := fun a b c => add_assoc a b c
  eval := fun s h => s 0 + h
  σ := fun _ x => fun _ => ∑ i, (x i : ℝ)
  concat := fun m n x y => by
    funext j
    show (∑ i : Fin (m + n), ((Fin.append x y) i : ℝ))
        = (∑ i : Fin m, (x i : ℝ)) + (∑ i : Fin n, (y i : ℝ))
    simp [Fin.sum_univ_add]
  exact := fun m x h _h => by
    show (∑ i, (x i : ℝ)) + h = (shiftFamily.ψ x).eval h
    rw [shift_ψ, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  σ_cont := fun _ => continuous_pi fun _ =>
    continuous_finsetSum _ fun i _ => continuous_subtype_val.comp (continuous_apply i)

/-- **命题 C（q = 1 塌缩）**：平移族的段映射 `ψ_m` 对一切 `m ≥ 2` 非单射。
证人：`x = (0,1,0,…,0)` 与 `y = (1,0,…,0)`——`∑xᵢ = ∑yᵢ = 1`，
元组在第 0/1 坐标不同，而 `ψ_m x = ψ_m y = X + C 1`。
结合 `shiftSummary`（D = 1 精确连续摘要存在）与
`theorem_3_7_peeling`（q ≥ 2 时 `ψ_m` 单射），说明 T3.7 的 `q ≥ 2`
假设不可削弱到 q = 1。 -/
theorem shift_ψ_not_injective {m : ℕ} (hm : 2 ≤ m) :
    ¬ Function.Injective (shiftFamily.ψ (m := m)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have h01 : (0 : Fin (m' + 2)) ≠ 1 := Fin.zero_ne_one'
  intro hinj
  have keyx : ∀ i : Fin (m' + 2),
      ((if i = 0 then (0:ℝ) else if i = 1 then (1:ℝ) else 0))
        = if i = 1 then (1:ℝ) else 0 := by
    intro i
    by_cases h : i = 0
    · subst h
      simp [h01]
    · simp [h]
  have hsumx : ∑ i : Fin (m' + 2),
      ((fun i : Fin (m' + 2) =>
        (⟨if i = 0 then (0:ℝ) else if i = 1 then (1:ℝ) else 0, trivial⟩ :
          shiftFamily.U)) i : ℝ) = 1 := by
    simp only [keyx]
    simp
  have hsumy : ∑ i : Fin (m' + 2),
      ((fun i : Fin (m' + 2) =>
        (⟨if i = 0 then (1:ℝ) else 0, trivial⟩ : shiftFamily.U)) i : ℝ) = 1 := by
    simp
  have hψ : shiftFamily.ψ (fun i : Fin (m' + 2) =>
      (⟨if i = 0 then (0:ℝ) else if i = 1 then (1:ℝ) else 0, trivial⟩ :
        shiftFamily.U)) =
      shiftFamily.ψ (fun i : Fin (m' + 2) =>
      (⟨if i = 0 then (1:ℝ) else 0, trivial⟩ : shiftFamily.U)) := by
    rw [shift_ψ, shift_ψ, hsumx, hsumy]
  refine absurd (congrFun (hinj hψ) 0) ?_
  intro h0
  have hv : (0:ℝ) = 1 := by
    have := Subtype.ext_iff.mp h0
    simp at this
  exact zero_ne_one hv

end Fugue
