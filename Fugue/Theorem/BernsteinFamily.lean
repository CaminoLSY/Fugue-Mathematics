import Fugue.Theorem.T3_7_NoSummary

   
                                              

                                                          
                                    
                                         

                                                            
                                                   
                                               
                                                  
                                           
                 
                                  
                                             
                                                             
                                                        
                                       

                                       
                 
  

namespace Fugue

open Polynomial

/-- Bernstein 型步映射本体：`bernP a = C(−a)·X² + C(1+a)·X`，
即 `P_a(t) = −a·t² + (1+a)·t = t + a·t(1−t)`。
首项系数 `−a`（`a > 0` 时非零），一次项系数 `1 + a`。 -/
noncomputable def bernP (a : ℝ) : Polynomial ℝ :=
  C (-a) * X ^ 2 + C (1 + a) * X

/-- `bernP a` 的二次系数为 `−a`。 -/
lemma bernP_coeff_two (a : ℝ) : (bernP a).coeff 2 = -a := by
  have h1 : (C (-a) * X ^ 2 : Polynomial ℝ).coeff 2 = -a := by
    rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  have h2 : (C (1 + a) * X : Polynomial ℝ).coeff 2 = 0 := by
    rw [coeff_C_mul, coeff_X]
    norm_num
  rw [bernP, coeff_add, h1, h2, add_zero]

/-- `bernP a` 的一次系数为 `1 + a`。 -/
lemma bernP_coeff_one (a : ℝ) : (bernP a).coeff 1 = 1 + a := by
  have h1 : (C (-a) * X ^ 2 : Polynomial ℝ).coeff 1 = 0 := by
    rw [coeff_C_mul, coeff_X_pow]
    norm_num
  have h2 : (C (1 + a) * X : Polynomial ℝ).coeff 1 = 1 + a := by
    rw [coeff_C_mul, coeff_X_one, mul_one]
  rw [bernP, coeff_add, h1, h2, zero_add]

/-- `a ≠ 0` 时 `bernP a` 次数恒为 `2`。 -/
lemma bernP_natDegree {a : ℝ} (ha : a ≠ 0) : (bernP a).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have h1 : (C (-a) * X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow 2)
    have h2 : (C (1 + a) * X : Polynomial ℝ).natDegree ≤ 2 := by
      calc (C (1 + a) * X : Polynomial ℝ).natDegree
          ≤ (X : Polynomial ℝ).natDegree := natDegree_C_mul_le _ _
        _ ≤ 1 := natDegree_X_le
        _ ≤ 2 := by norm_num
    exact (natDegree_add_le _ _).trans (max_le_iff.mpr ⟨h1, h2⟩)
  · rw [bernP_coeff_two]
    exact neg_ne_zero.mpr ha

/-- 求值形：`bernP a` 在 `t` 处取值 `t·(1 + a·(1−t))`。 -/
lemma bernP_eval (a t : ℝ) : (bernP a).eval t = t * (1 + a * (1 - t)) := by
  simp [bernP, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- **Bernstein 型有界区间实例族**：`P_x(t) = t + x·t(1−t)`，
`I = [0,1]`、`U = (0,1)`、`q = 2`、`r(x) = (1+x)/(−x)` 单射。
`P_maps_I` 是本族的实质内容：`t·(1+x(1−t)) ≤ 1` 由 `x·t ≤ 1`
与 `1−t ≥ 0` 乘出。 -/
noncomputable def bernsteinFamily : PolynomialStepFamily where
  I := Set.Icc 0 1
  I_ord := Set.ordConnected_Icc
  I_interior_nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by constructor <;> norm_num⟩
  U := Set.Ioo 0 1
  U_open := isOpen_Ioo
  U_nonempty := ⟨1 / 2, by constructor <;> norm_num⟩
  q := 2
  q_two_le := le_rfl
  P := fun x => bernP (x : ℝ)
  P_degree := fun x => bernP_natDegree (ne_of_gt x.2.1)
  P_maps_I := fun x h hh => by
    have hx0 : (0 : ℝ) < x := x.2.1
    have hx1 : (x : ℝ) < 1 := x.2.2
    have hh0 : 0 ≤ h := hh.1
    have hh1 : h ≤ 1 := hh.2
    rw [bernP_eval]
    have hnonneg : 0 ≤ 1 - h := sub_nonneg.mpr hh1
    have hxh : (x : ℝ) * h ≤ 1 := by
      have := mul_le_mul hx1.le hh1 hh0 zero_le_one
      simpa using this
    have hsub : (x : ℝ) * h * (1 - h) ≤ 1 - h := by
      have := mul_le_mul_of_nonneg_right hxh hnonneg
      simpa using this
    constructor
    · nlinarith [mul_nonneg (mul_nonneg hx0.le hh0) hnonneg, hh0]
    · nlinarith [hsub, hh0]
  r := fun x => (1 + (x : ℝ)) / -(x : ℝ)
  r_eq := fun x => by
    show (1 + (x : ℝ)) / -(x : ℝ) = (bernP (x : ℝ)).coeff 1 / (bernP (x : ℝ)).coeff 2
    rw [bernP_coeff_one, bernP_coeff_two]
  r_injective := fun x y h => by
    have hx0 : (x : ℝ) ≠ 0 := ne_of_gt x.2.1
    have hy0 : (y : ℝ) ≠ 0 := ne_of_gt y.2.1
    apply Subtype.ext
    show (x : ℝ) = y
    field_simp [hx0, hy0, neg_ne_zero.mpr hx0, neg_ne_zero.mpr hy0] at h
    nlinarith

/-- **剥离定理的具体化（Bernstein 族）**：对 `P_x(t) = t + x·t(1−t)`
（`x ∈ (0,1)`），长度 `m` 的输入序列由 `ψ_m` 无压缩地决定。 -/
theorem peeling_bernstein (m : ℕ) :
    Function.Injective (bernsteinFamily.ψ (m := m)) :=
  bernsteinFamily.theorem_3_7_peeling m

/-- **维数下界的具体化（Bernstein 族，B–U 为显式假设）**：
对 `P_x(t) = t + x·t(1−t)` 的任何精确连续段摘要，
在 `hborsuk` 下维数 `D ≥ m` 对一切 `m` 成立。 -/
theorem no_summary_bernstein (hborsuk : BorsukUlam) (D : ℕ)
    (S : ContinuousSegmentSummary bernsteinFamily D)
    (m : ℕ) : D ≥ m :=
  theorem_3_7_no_summary hborsuk bernsteinFamily D S m

end Fugue
