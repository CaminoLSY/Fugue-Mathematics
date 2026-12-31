import Mathlib

   
                                  

                                             
                                   

   
                           
                                                
                                                    
                                                                             
   

                                         
                                                  
                         

                       

                                                       
                                           
                                        
                                                    
                                                              
                                               
                                        
                                                    
  

namespace Fugue

/-- 对径点仍在单位球面上：`x ∈ S^{n-1} ⇒ -x ∈ S^{n-1}`（`‖-x‖ = ‖x‖`）。 -/
lemma neg_mem_unit_sphere {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Metric.sphere 0 1) : -x ∈ Metric.sphere 0 1 := by
  simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_neg] using hx

                                                   
                                       
                                  
                                                           
                                                            
def BorsukUlam : Prop :=
  ∀ {n : ℕ} {f : ↥(Metric.sphere (0 : Fin (n + 1) → ℝ) 1) → (Fin n → ℝ)},
    Continuous f → ∃ x : ↥(Metric.sphere (0 : Fin (n + 1) → ℝ) 1),
      f ⟨-x.1, neg_mem_unit_sphere x.2⟩ = f x

/-- **Borsuk–Ulam 推论（假设参数版，余下全证）**：在 Borsuk–Ulam 假设下，
单位球面 `S^{m-1} ⊆ ℝ^m`（`m ≥ 1`）不存在到 `ℝ^{m-1}` 的连续单射。 -/
lemma no_continuous_injective_sphere (hborsuk : BorsukUlam) {m : ℕ} (hm : 1 ≤ m)
    {f : ↥(Metric.sphere (0 : Fin m → ℝ) 1) → (Fin (m - 1) → ℝ)}
    (hf : Continuous f) (hinj : Function.Injective f) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, n + 1 = m := ⟨m - 1, by omega⟩
  obtain ⟨x, hx⟩ := hborsuk hf
  have hxx : (⟨-x.1, neg_mem_unit_sphere x.2⟩ :
      ↥(Metric.sphere (0 : Fin (n + 1) → ℝ) 1)) = x := hinj hx
  have hx0 : x.1 = 0 := by
    funext i
    have hi : -(x.1 i) = x.1 i := congrFun (congrArg Subtype.val hxx) i
    show x.1 i = 0
    linarith
  have hmem := x.2
  rw [hx0] at hmem
  simp at hmem

/-- **维数下界（假设参数版，余下全证）**：在 Borsuk–Ulam 假设下，
非空开集 `V ⊆ ℝ^m` 到 `ℝ^D` 的连续单射迫使 `D ≥ m`。
即 Brouwer 区域不变性的维数推论；本引理即 T3.7 维数下界所需的全部拓扑内容。 -/
lemma dimension_le_of_continuous_injective (hborsuk : BorsukUlam)
    {m D : ℕ} {V : Set (Fin m → ℝ)}
    (hV : IsOpen V) (hVne : V.Nonempty) {f : ↥V → Fin D → ℝ}
    (hf : Continuous f) (hinj : Function.Injective f) : D ≥ m := by
  by_contra hlt
  push Not at hlt
  have hm : 1 ≤ m := by omega
  have hDm : D ≤ m - 1 := by omega
  obtain ⟨x, hx⟩ := hVne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hx
  have hs : 0 < ε / 2 := half_pos hε
  have hsne : (ε / 2 : ℝ) ≠ 0 := ne_of_gt hs
  -- `sphere x (ε/2) ⊆ closedBall x (ε/2) ⊆ ball x ε ⊆ V`
  have hsphereV : Metric.sphere x (ε / 2) ⊆ V := fun y hy =>
    hball (Metric.closedBall_subset_ball (half_lt_self hε)
      (Metric.sphere_subset_closedBall hy))
  -- `g : ↥(sphere x (ε/2)) → ↥V`：子集包含，连续单射
  have hg : Continuous fun y : ↥(Metric.sphere x (ε / 2)) =>
      (⟨y.1, hsphereV y.2⟩ : ↥V) :=
    Continuous.subtype_mk continuous_subtype_val fun y => hsphereV y.2
  have hg_inj : Function.Injective fun y : ↥(Metric.sphere x (ε / 2)) =>
      (⟨y.1, hsphereV y.2⟩ : ↥V) := fun y z hyz =>
    Subtype.ext (congrArg (fun v : ↥V => v.1) hyz)
  -- `φ : ↥(unit sphere) → ↥(sphere x (ε/2))`，`y ↦ x + (ε/2)•y`：连续单射
  have hφmem : ∀ y : ↥(Metric.sphere (0 : Fin m → ℝ) 1),
      x + (ε / 2) • y.1 ∈ Metric.sphere x (ε / 2) := by
    intro y
    have hy : ‖y.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using y.2
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, hy, mul_one]
  have hφ : Continuous fun y : ↥(Metric.sphere (0 : Fin m → ℝ) 1) =>
      (⟨x + (ε / 2) • y.1, hφmem y⟩ : ↥(Metric.sphere x (ε / 2))) := by
    apply Continuous.subtype_mk _ hφmem
    show Continuous fun y : ↥(Metric.sphere (0 : Fin m → ℝ) 1) =>
      x + (ε / 2) • y.1
    fun_prop
  have hφ_inj : Function.Injective fun y : ↥(Metric.sphere (0 : Fin m → ℝ) 1) =>
      (⟨x + (ε / 2) • y.1, hφmem y⟩ : ↥(Metric.sphere x (ε / 2))) := by
    intro y z hyz
    apply Subtype.ext
    have h2 : (ε / 2) • y.1 = (ε / 2) • z.1 :=
      add_left_cancel_iff.mp (congrArg Subtype.val hyz)
    have := congrArg (fun v => (ε / 2)⁻¹ • v) h2
    simp only [smul_smul, inv_mul_cancel₀ hsne, one_smul] at this
    exact this
  -- `pad : ℝ^D ↪ ℝ^{m-1}`（`D ≤ m-1`，末位补零）：连续单射
  have hpad : Continuous fun y : Fin D → ℝ => fun i : Fin (m - 1) =>
      if h : i.val < D then y (Fin.castLT i h) else 0 := by
    apply continuous_pi
    intro i
    by_cases h : i.val < D
    · simp only [dite_eq_left h]
      exact continuous_apply (Fin.castLT i h)
    · simp only [dite_eq_right h]
      exact continuous_const
  have hpad_inj : Function.Injective fun y : Fin D → ℝ => fun i : Fin (m - 1) =>
      if h : i.val < D then y (Fin.castLT i h) else 0 := by
    intro y z hyz
    funext j
    have := congrFun hyz ⟨j.val, by omega⟩
    simp only [dite_eq_left j.2] at this
    exact this
  -- `pad ∘ f ∘ g ∘ φ : S^{m-1} → ℝ^{m-1}` 连续单射，与球面版 B-U 矛盾
  exact no_continuous_injective_sphere hborsuk hm
    (hpad.comp (hf.comp (hg.comp hφ)))
    (hpad_inj.comp (hinj.comp (hg_inj.comp hφ_inj)))

end Fugue
