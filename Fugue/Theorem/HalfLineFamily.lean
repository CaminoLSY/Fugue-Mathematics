import Fugue.Theorem.T3_7_NoSummary

   
                              

                                                       
                                       
                           

                                               
                                               
                                                   
                              
                  
                                           
                                   
                                              
                                                   
                                          

                                       
                 
  

namespace Fugue

open Polynomial

/-- 半直线步映射本体：`halfP a = C a·X² + X`，
即 `P_a(t) = a·t² + t`。首项系数 `a`（`a > 0` 时非零，携带参数），
一次项系数 `1`。 -/
noncomputable def halfP (a : ℝ) : Polynomial ℝ :=
  C a * X ^ 2 + X

/-- `halfP a` 的二次系数为 `a`。 -/
lemma halfP_coeff_two (a : ℝ) : (halfP a).coeff 2 = a := by
  have h1 : (C a * X ^ 2 : Polynomial ℝ).coeff 2 = a := by
    rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  have h2 : (X : Polynomial ℝ).coeff 2 = 0 := by
    rw [coeff_X]
    norm_num
  rw [halfP, coeff_add, h1, h2, add_zero]

/-- `halfP a` 的一次系数为 `1`。 -/
lemma halfP_coeff_one (a : ℝ) : (halfP a).coeff 1 = 1 := by
  have h1 : (C a * X ^ 2 : Polynomial ℝ).coeff 1 = 0 := by
    rw [coeff_C_mul, coeff_X_pow]
    norm_num
  have h2 : (X : Polynomial ℝ).coeff 1 = 1 := coeff_X_one
  rw [halfP, coeff_add, h1, h2, zero_add]

/-- `a ≠ 0` 时 `halfP a` 次数恒为 `2`。 -/
lemma halfP_natDegree {a : ℝ} (ha : a ≠ 0) : (halfP a).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have h1 : (C a * X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow 2)
    have h2 : (X : Polynomial ℝ).natDegree ≤ 2 :=
      natDegree_X_le.trans (by norm_num)
    exact (natDegree_add_le _ _).trans (max_le_iff.mpr ⟨h1, h2⟩)
  · rw [halfP_coeff_two]
    exact ha

/-- 求值形：`halfP a` 在 `t` 处取值 `a·t² + t`。 -/
lemma halfP_eval (a t : ℝ) : (halfP a).eval t = a * t ^ 2 + t := by
  simp [halfP, eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- **半直线非平凡首项系数实例族**：`P_x(t) = x·t² + t`，
`I = [0,∞)`、`U = (0,∞)`、`q = 2`、`r(x) = 1/x` 单射。
首项系数 `x` 随参数变化且非零——`P_degree` 字段的非平凡使用。 -/
noncomputable def halfLineFamily : PolynomialStepFamily where
  I := Set.Ici 0
  I_ord := Set.ordConnected_Ici
  I_interior_nonempty := by
    rw [interior_Ici]
    exact ⟨1, by norm_num⟩
  U := Set.Ioi 0
  U_open := isOpen_Ioi
  U_nonempty := ⟨1, by norm_num⟩
  q := 2
  q_two_le := le_rfl
  P := fun x => halfP (x : ℝ)
  P_degree := fun x => halfP_natDegree (ne_of_gt x.2)
  P_maps_I := fun x h hh => by
    show 0 ≤ (halfP (x : ℝ)).eval h
    rw [halfP_eval]
    exact add_nonneg (mul_nonneg x.2.le (pow_two_nonneg h)) hh
  r := fun x => 1 / (x : ℝ)
  r_eq := fun x => by
    show 1 / (x : ℝ) = (halfP (x : ℝ)).coeff 1 / (halfP (x : ℝ)).coeff 2
    rw [halfP_coeff_one, halfP_coeff_two]
  r_injective := fun x y h => by
    apply Subtype.ext
    show (x : ℝ) = y
    change 1 / (x : ℝ) = 1 / (y : ℝ) at h
    rw [one_div, one_div] at h
    exact inv_inj.mp h

/-- **剥离定理的具体化（半直线族）**：对 `P_x(t) = x·t² + t`
（`x > 0`），长度 `m` 的输入序列由 `ψ_m` 无压缩地决定。 -/
theorem peeling_halfline (m : ℕ) :
    Function.Injective (halfLineFamily.ψ (m := m)) :=
  halfLineFamily.theorem_3_7_peeling m

/-- **维数下界的具体化（半直线族，B–U 为显式假设）**：
对 `P_x(t) = x·t² + t` 的任何精确连续段摘要，
在 `hborsuk` 下维数 `D ≥ m` 对一切 `m` 成立。 -/
theorem no_summary_halfline (hborsuk : BorsukUlam) (D : ℕ)
    (S : ContinuousSegmentSummary halfLineFamily D)
    (m : ℕ) : D ≥ m :=
  theorem_3_7_no_summary hborsuk halfLineFamily D S m

end Fugue
