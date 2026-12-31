import Fugue.Def.OrbitFamily
import Fugue.Theorem.InvarianceOfDomain
import Fugue.Theorem.T3_7_NoSummary

   
                                

                                                                             
                                           
                                   

       

   
                                  
                                             
                                     
                                      
                                                     
                                                
                                                                          
                                              
                                                              
   

                

                                         
                                                   
                                                 
                                                      
                                                                           
                                                      
                                                 
                                             
                                         

           

                                                         
                                            
                                              
                                                                    
                                                             
                                       
  

namespace Fugue

/-! ## 维数下界的乘积形式（母定理的拓扑输入） -/

/-- **`DimensionBound`（母定理的拓扑输入，显式假设参数的陈述）**：
`Fin a → Fin b → ℝ` 的任何非空开子集到 `Fin E → ℝ` 的连续单射
迫使 `a * b ≤ E`。这是「Brouwer 区域不变性的维数推论」的乘积形式；
由 `dimension_le_of_continuous_injective_pi` 从 Borsuk–Ulam 假设全证导出，
母定理以假设参数形式携带它，不预设证明来源。 -/
def DimensionBound : Prop :=
  ∀ {a b E : ℕ} {W : Set (Fin a → Fin b → ℝ)},
    IsOpen W → W.Nonempty → ∀ {f : ↥W → (Fin E → ℝ)},
      Continuous f → Function.Injective f → a * b ≤ E

/-! ## 摘要单射（族无关的代数核心） -/

/-- **摘要单射（族无关，全证）**：精确性把 `σ_m x = σ_m y` 放大为
「`ψ_m x` 与 `ψ_m y` 在轨点集上逐点相等」，轨道分离随即给出 `x = y`。
这是 `T3_7_NoSummary.lean` 的 `σ_injective` 中族无关部分的抽象：
原版中 `ψ` 是多项式求值、分离由剥离定理给出，此处两者都换成假设。 -/
theorem orbit_σ_injective {p : ℕ} (F : OrbitFamily p) {D : ℕ} (S : OrbitSummary F D)
    (m : ℕ) : Function.Injective (S.σ m) := by
  intro x y hxy
  refine F.orbit_separated x y fun h hh => ?_
  rw [← S.exact m x h hh, ← S.exact m y h hh, hxy]

/-! ## 坐标展平同胚 -/

/-- 柯里同胚：`(Fin a → Fin b → ℝ) ≃ₜ ((Fin a × Fin b) → ℝ)`，
`φ ↦ (w ↦ φ w.1 w.2)`；连续性逐坐标（`continuous_pi` + `continuous_apply`）。 -/
def homeoCurry (a b : ℕ) : (Fin a → Fin b → ℝ) ≃ₜ ((Fin a × Fin b) → ℝ) where
  toFun φ w := φ w.1 w.2
  invFun ψ i j := ψ (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_pi fun w => (continuous_apply w.2).comp (continuous_apply w.1)
  continuous_invFun :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)

/-- 展平同胚：`(Fin a → Fin b → ℝ) ≃ₜ (Fin (a*b) → ℝ)`——柯里化后
按 `finProdFinEquiv : Fin a × Fin b ≃ Fin (a*b)` 重排坐标。 -/
def piFlattenHomeo (a b : ℕ) : (Fin a → Fin b → ℝ) ≃ₜ (Fin (a * b) → ℝ) :=
  (homeoCurry a b).trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) (finProdFinEquiv (m := a) (n := b)))

/-! ## 维数下界的乘积形式：从 Borsuk–Ulam 假设导出 `DimensionBound` -/

/-- **维数下界的乘积形式（全证）**：在 Borsuk–Ulam 假设 `hborsuk` 下，
`Fin a → Fin b → ℝ` 的非空开集到 `Fin E → ℝ` 的连续单射迫使 `a * b ≤ E`。
证明：经 `piFlattenHomeo` 把开集搬到 `Fin (a*b) → ℝ`（同胚保开、保非空），
`f ∘ H.symm` 仍连续单射，复用 `dimension_le_of_continuous_injective`。 -/
theorem dimension_le_of_continuous_injective_pi (hborsuk : BorsukUlam)
    {a b E : ℕ} {W : Set (Fin a → Fin b → ℝ)}
    (hW : IsOpen W) (hWne : W.Nonempty)
    {f : ↥W → (Fin E → ℝ)} (hf : Continuous f) (hinj : Function.Injective f) :
    a * b ≤ E := by
  have H := piFlattenHomeo a b
  -- 同胚像：开、非空
  have hopen : IsOpen (H '' W) := H.isOpen_image.2 hW
  have hne : (H '' W).Nonempty := by
    obtain ⟨x, hx⟩ := hWne
    exact ⟨H x, Set.mem_image_of_mem _ hx⟩
  -- 搬运后的函数：`f ∘ H.symm` 在像集上连续单射
  have hmem : ∀ y : ↥(H '' W), H.symm y.1 ∈ W := by
    rintro ⟨y, hy⟩
    simp only [Set.mem_image] at hy
    obtain ⟨w, hw, hwH⟩ := hy
    have hsymm : H.symm y = w := by
      rw [← hwH]
      exact H.symm_apply_apply w
    rw [hsymm]
    exact hw
  have hinner : Continuous
      (fun y : ↥(H '' W) => (⟨H.symm y.1, hmem y⟩ : ↥W)) :=
    Continuous.subtype_mk (H.symm.continuous.comp continuous_subtype_val) hmem
  have hf' : Continuous (fun y : ↥(H '' W) => f ⟨H.symm y.1, hmem y⟩) :=
    hf.comp hinner
  have hinj' : Function.Injective (fun y : ↥(H '' W) => f ⟨H.symm y.1, hmem y⟩) := by
    intro y z hyz
    apply Subtype.ext
    exact H.symm.injective (congrArg Subtype.val (hinj hyz))
  exact dimension_le_of_continuous_injective hborsuk hopen hne hf' hinj'

/-! ## 母定理 -/

/-- **母定理（主行，全证）**：轨道分离族上，任何对族精确的连续段摘要
的维数 `D` 满足 `p * m ≤ D` 对一切 `m` 成立。
拓扑输入 `hdim`（非空开集连续单射的维数下界，乘积形式）为显式假设参数；
代数侧只需 `orbit_separated`。证明 = `σ_m` 单射（`orbit_σ_injective`）
+ `V := U^m` 开非空 + `σ_m ∘ g` 连续单射 + `hdim`，与
`T3_7_NoSummary.lean` 的 `theorem_3_7_no_summary` 逐行平行（`p = 1` 特例）。 -/
theorem mother_theorem {p : ℕ} (F : OrbitFamily p) {D : ℕ} (S : OrbitSummary F D)
    (m : ℕ) (hdim : DimensionBound) : p * m ≤ D := by
  by_contra hlt
  push Not at hlt
  -- `V := U^m ⊆ (Fin p → ℝ)^m`：有限个开集的乘积，非空（`U` 非空）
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
  -- `σ_m ∘ g : ↥V → ℝ^D` 连续单射，与 `D < p·m` 矛盾
  have hD := hdim hV hVne ((S.σ_cont m).comp hg) ((orbit_σ_injective F S m).comp hg_inj)
  rw [Nat.mul_comm] at hD
  omega

                                 
                                                
                                                        
                             
theorem mother_theorem_of_borsuk_ulam (hborsuk : BorsukUlam) {p : ℕ}
    (F : OrbitFamily p) {D : ℕ} (S : OrbitSummary F D) (m : ℕ) : p * m ≤ D :=
  mother_theorem F S m (dimension_le_of_continuous_injective_pi hborsuk)

/-- **母定理推论（不存在性，全证）**：参数维 `p ≥ 1` 的轨道分离族
不存在任何有限维的、对族精确的连续段摘要（取 `m = D+1`）。 -/
theorem mother_nonexistence {p : ℕ} (hp : 1 ≤ p) (F : OrbitFamily p)
    (hdim : DimensionBound) : ¬ ∃ (D : ℕ) (_ : OrbitSummary F D), True := by
  rintro ⟨D, S, _⟩
  have h1 : 1 * (D + 1) ≤ p * (D + 1) := Nat.mul_le_mul hp le_rfl
  have h2 := mother_theorem F S (D + 1) hdim
  omega

/-- **母定理推论（不存在性，Borsuk–Ulam 实例化，全证）**。 -/
theorem mother_nonexistence_of_borsuk_ulam (hborsuk : BorsukUlam) {p : ℕ} (hp : 1 ≤ p)
    (F : OrbitFamily p) : ¬ ∃ (D : ℕ) (_ : OrbitSummary F D), True :=
  mother_nonexistence hp F (dimension_le_of_continuous_injective_pi hborsuk)

/-! ## 实例验证：多项式族是 `p = 1` 轨道分离族，母定理回收 Theorem 3.7 -/

/-- **多项式族 ⇒ 轨道分离族（`p = 1` 实例，全证）**：
状态集 `ℝ`、轨点集 `I`、段映射 = 复合多项式求值；
轨道分离 = 「`I` 上求值相等 ⇒ 多项式相等（`I` 无限）⇒ 输入相等（剥离定理）」，
即 `T3_7_NoSummary.lean` 中 `σ_injective` 的族特定内核。 -/
noncomputable def PolynomialStepFamily.toOrbitFamily (F : PolynomialStepFamily) :
    OrbitFamily 1 where
  U := (fun f : Fin 1 → ℝ => f 0) ⁻¹' F.U
  U_open := F.U_open.preimage (continuous_apply 0)
  U_nonempty := by
    obtain ⟨u, hu⟩ := F.U_nonempty
    exact ⟨fun _ => u, hu⟩
  X := ℝ
  orbit := F.I
  ψ := fun {m} x h => (F.ψ fun i => (⟨(x i).1 0, (x i).2⟩ : F.U)).eval h
  orbit_separated := by
    intro m x y hxy
    have hpoly : F.ψ (fun i => (⟨(x i).1 0, (x i).2⟩ : F.U))
        = F.ψ (fun i => (⟨(y i).1 0, (y i).2⟩ : F.U)) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.Infinite.mono ?_ (I_infinite F)
      intro t ht
      show (F.ψ fun i => (⟨(x i).1 0, (x i).2⟩ : F.U)).eval t
          = (F.ψ fun i => (⟨(y i).1 0, (y i).2⟩ : F.U)).eval t
      exact hxy t ht
    have hpeel := F.theorem_3_7_peeling m hpoly
    funext i
    apply Subtype.ext
    funext j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    exact congrArg Subtype.val (congrFun hpeel i)

/-- 多项式族的参数重绑：`U ⊆ ℝ` 经第 0 坐标搬到 `U' ⊆ Fin 1 → ℝ`。 -/
def PolynomialStepFamily.rebind {F : PolynomialStepFamily} {k : ℕ}
    (x : Fin k → ↥((F.toOrbitFamily).U)) : Fin k → F.U :=
  fun i => (⟨(x i).1 0, (x i).2⟩ : F.U)

/-- 重绑与段拼接交换。 -/
lemma PolynomialStepFamily.rebind_append {F : PolynomialStepFamily} {k n : ℕ}
    (x : Fin k → ↥((F.toOrbitFamily).U)) (y : Fin n → ↥((F.toOrbitFamily).U)) :
    PolynomialStepFamily.rebind (Fin.append x y)
      = Fin.append (PolynomialStepFamily.rebind x) (PolynomialStepFamily.rebind y) := by
  funext i
  apply Subtype.ext
  show (Fin.append x y i).1 0 = (Fin.append (PolynomialStepFamily.rebind x)
      (PolynomialStepFamily.rebind y) i).1
  rcases Nat.lt_or_ge i.val k with h | h
  · have hI : i = Fin.castAdd n (⟨i.val, h⟩ : Fin k) := by
      ext
      simp
    rw [hI, Fin.append_left, Fin.append_left]
    rfl
  · have hI : i = Fin.natAdd k (⟨i.val - k, by omega⟩ : Fin n) := by
      ext
      simp
      omega
    rw [hI, Fin.append_right, Fin.append_right]
    rfl

/-- **Definition 3.4 摘要 ⇒ 轨道摘要（逐字段搬运，全证）**。 -/
def ContinuousSegmentSummary.toOrbitSummary {F : PolynomialStepFamily} {D : ℕ}
    (S : ContinuousSegmentSummary F D) : OrbitSummary F.toOrbitFamily D where
  merge := S.merge
  merge_assoc := S.merge_assoc
  eval := fun s h => S.eval s h
  σ := fun m x => S.σ m (PolynomialStepFamily.rebind x)
  concat := fun m n x y => by
    rw [PolynomialStepFamily.rebind_append]
    exact S.concat m n _ _
  exact := fun m x h hh => S.exact m (PolynomialStepFamily.rebind x) h hh
  σ_cont := fun m => by
    have hg : Continuous fun x : Fin m → ↥((F.toOrbitFamily).U) =>
        PolynomialStepFamily.rebind x := by
      apply continuous_pi
      intro i
      have hval : Continuous fun x : Fin m → ↥((F.toOrbitFamily).U) => (x i).1 :=
        continuous_subtype_val.comp (continuous_apply i)
      exact Continuous.subtype_mk
        ((continuous_apply (0 : Fin 1)).comp hval) fun x => (x i).2
    exact (S.σ_cont m).comp hg

/-- **母定理回收 Theorem 3.7 的维数下界（实例验证终点，全证）**：
`p = 1` 实例化给出 `D ≥ m`，与 `theorem_3_7_no_summary` 同一陈述；
此处由母定理（族无关）+ 实例验证（族特定）重组而成。 -/
theorem theorem_3_7_no_summary_of_mother (hborsuk : BorsukUlam) (F : PolynomialStepFamily)
    (D : ℕ) (S : ContinuousSegmentSummary F D) (m : ℕ) : D ≥ m := by
  have h := mother_theorem_of_borsuk_ulam hborsuk F.toOrbitFamily S.toOrbitSummary m
  omega

end Fugue
