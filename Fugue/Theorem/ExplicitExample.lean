import Mathlib
import Fugue.Theorem.T3_7_NoSummary

   
                                                

                                                                         
                               

                                                     
                                   
                                          
                                          
                              
                                          
                               
                                   

                                        
                                          
                                     
                                                        
                  
                                           
  

namespace Fugue

/-- 实例族的步映射本体：`quadP a = X² + C a · X`，即 `P_a(t) = t² + a·t`。
首项系数恒为 `1`，一次项系数恰为参数 `a`。 -/
noncomputable def quadP (a : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X

/-- `quadP a` 的次数恒为 `2`：`X²` 次数为 `2`，`C a · X` 次数 `≤ 1`
（`a = 0` 时多项式为 `0`，次数 `0`），两者不碰撞。 -/
lemma quadP_natDegree (a : ℝ) : (quadP a).natDegree = 2 := by
  show (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X : Polynomial ℝ).natDegree = 2
  have hX2 : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have h1 : (Polynomial.C a * Polynomial.X : Polynomial ℝ).natDegree
      < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    by_cases ha : a = 0
    · rw [ha, Polynomial.C_0, zero_mul, Polynomial.natDegree_zero, hX2]
      exact Nat.zero_lt_two
    · rw [Polynomial.natDegree_C_mul_X a ha, hX2]
      exact Nat.one_lt_two
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, hX2]

/-- `quadP a` 的一次项系数恰为 `a`。 -/
lemma quadP_coeff_one (a : ℝ) : (quadP a).coeff 1 = a := by
  simp [quadP, Polynomial.coeff_add, Polynomial.coeff_X_pow]

/-- `quadP a` 的首项（二次）系数恒为 `1`。 -/
lemma quadP_coeff_two (a : ℝ) : (quadP a).coeff 2 = 1 := by
  simp [quadP, Polynomial.coeff_add, Polynomial.coeff_X_pow]

/-- **显式二次实例族**：Thm 3.7 的全部假设对 `P_x(t) = t² + x·t` 逐条成立——
`I = U = ℝ`（区间、内蕴非空、开、非全占为平凡），`q = 2`，
次数恒 `2`，多项式把 `ℝ` 映入 `ℝ` 平凡成立，
子前导比 `r(x) = c₁(x)/c₂(x) = x/1 = x` 为恒等映射故单射。 -/
noncomputable def quadraticFamily : PolynomialStepFamily where
  I := Set.univ
  I_ord := Set.ordConnected_univ
  I_interior_nonempty := by rw [interior_univ]; exact Set.univ_nonempty
  U := Set.univ
  U_open := isOpen_univ
  U_nonempty := Set.univ_nonempty
  q := 2
  q_two_le := le_rfl
  P := fun x => quadP (x : ℝ)
  P_degree := fun x => quadP_natDegree _
  P_maps_I := fun _ _ _ => Set.mem_univ _
  r := fun x => (x : ℝ)
  r_eq := fun x => by
    show (x : ℝ) = (quadP (x : ℝ)).coeff 1 / (quadP (x : ℝ)).coeff 2
    rw [quadP_coeff_one, quadP_coeff_two, div_one]
  r_injective := Subtype.val_injective

/-- **剥离定理的具体化（二次族）**：对 `P_x(t) = t² + x·t`，
长度 `m` 的实输入序列由其复合多项式 `ψ_m` 无压缩地决定。
由 `theorem_3_7_peeling` 复合坐标嵌入
`(Fin m → ℝ) → (Fin m → ↥U)`（`U = ℝ` 上的恒等嵌入）而得。 -/
theorem peeling_quadratic (m : ℕ) :
    Function.Injective (fun x : Fin m → ℝ => quadraticFamily.ψ (fun i => ⟨x i, trivial⟩)) := by
  intro x y h
  have hembed : (fun i : Fin m => (⟨x i, trivial⟩ : quadraticFamily.U)) =
      fun i : Fin m => (⟨y i, trivial⟩ : quadraticFamily.U) :=
    quadraticFamily.theorem_3_7_peeling m h
  funext i
  exact congrArg Subtype.val (congrFun hembed i)

/-- **维数下界的具体化（二次族，Borsuk–Ulam 为显式假设）**：
对 `P_x(t) = t² + x·t` 的任何精确连续段摘要，在 B–U 假设 `hborsuk` 下
维数 `D ≥ m` 对一切 `m` 成立——即二次族不存在长度无关的有限维摘要。
直接套用 `theorem_3_7_no_summary`，公理依赖与之相同（仅 Lean 标准三公理）。 -/
theorem no_summary_quadratic (hborsuk : BorsukUlam) (D : ℕ)
    (S : ContinuousSegmentSummary quadraticFamily D)
    (m : ℕ) : D ≥ m :=
  theorem_3_7_no_summary hborsuk quadraticFamily D S m

end Fugue
