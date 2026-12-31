import Mathlib

   
                                   

                                                                 
                                                                    
                                    
                                                      

                                                                   
                                                        
                      
                                                               
                          
                                                              
                                                  
                             

                                                                 
                                    
                                              
                                                         
  

namespace Fugue

/-- 有限域上的多项式步映射族：参数域 `U ⊆ 𝔽_p` 非空、固定次数 `q ≥ 2`、
每张步映射 `P_x ∈ 𝔽_p[X]` 次数为 `q`、子前导比 `r` 在 `U` 上单射。 -/
structure FiniteStepFamily (p : ℕ) [Fact p.Prime] where
  /-- 参数域 `U ⊆ 𝔽_p`（非空：空域使计数下界平凡失效） -/
  U : Set (ZMod p)
  U_nonempty : U.Nonempty
  /-- 固定次数 `q ≥ 2` -/
  q : ℕ
  q_two_le : 2 ≤ q
  /-- 步映射族 `x ↦ P_x`，均为 `q` 次多项式 -/
  P : U → Polynomial (ZMod p)
  P_degree : ∀ x : U, (P x).natDegree = q
  /-- 子前导比 `r(x) = c_{q-1}(x) / c_q(x)` -/
  r : U → ZMod p
  r_eq : ∀ x : U, r x = (P x).coeff (q - 1) / (P x).coeff q
  r_injective : Function.Injective r

/-- 段映射 `finψ_m(x) = P_{x_m} ∘ ⋯ ∘ P_{x_1}`：从 `Polynomial.X` 起步
向左复合（`Polynomial.comp_X`），`m = 0` 时为恒等多项式。
与 `PolynomialStepFamily.ψ` 逐字同构；显式以 `P` 为参数以便
`FiniteStepFamily` 与裸族（B2 反例）共用。 -/
noncomputable def finψ {K : Type*} [Field K] {U : Type*}
    (P : U → Polynomial K) {m : ℕ} (x : Fin m → U) : Polynomial K :=
  (List.ofFn fun i => P (x i)).foldl (fun acc p => p.comp acc) Polynomial.X

/-- **𝔽_p 段摘要**（Definition 3.4 的有限域函数语义版）：
摘要空间 `𝔽_p^D` 与段长无关；代数性 = 段拼接对应 merge；
精确性 = `eval(σ_m(x), t) = (finψ_m x)(t)` 对一切 `t : 𝔽_p`。
相对 `ContinuousSegmentSummary` 删去 `σ_cont`——有限离散集上连续性平凡。 -/
structure FiniteSegmentSummary {p : ℕ} [Fact p.Prime] {U : Type*}
    (P : U → Polynomial (ZMod p)) (D : ℕ) where
  /-- 摘要合并 `⊕ : 𝔽_p^D → 𝔽_p^D → 𝔽_p^D` -/
  merge : (Fin D → ZMod p) → (Fin D → ZMod p) → (Fin D → ZMod p)
  /-- merge 结合 -/
  merge_assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  /-- 求值 `Eval : 𝔽_p^D → 𝔽_p → 𝔽_p` -/
  eval : (Fin D → ZMod p) → (ZMod p) → (ZMod p)
  /-- 段摘要 `σ_m` -/
  σ : (m : ℕ) → (Fin m → U) → (Fin D → ZMod p)
  /-- 代数性：`σ(S₁S₂) = σ(S₁) ⊕ σ(S₂)` -/
  concat : ∀ (m n : ℕ) (x : Fin m → U) (y : Fin n → U),
    σ (m + n) (Fin.append x y) = merge (σ m x) (σ n y)
  /-- 精确性：`Eval(σ_m(x), t) = (finψ_m x)(t)` 对一切 `t : 𝔽_p` -/
  exact : ∀ (m : ℕ) (x : Fin m → U) (t : ZMod p),
    eval (σ m x) t = (finψ P x).eval t

end Fugue
