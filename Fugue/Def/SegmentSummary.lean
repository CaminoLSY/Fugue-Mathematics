import Mathlib
import Fugue.Def.PolynomialFamily

   
                       

                                               
                                                 
                                                                               

                                            
                                              
                                                    
  

namespace Fugue

/-- 连续段摘要（Definition 3.4 的连续类）。摘要空间固定为 `ℝ^D`：
`σ m x` 是长度 `m` 的输入段 `x` 的摘要（`σ 1` 即叶子编码 `L`）；
代数性 = 段拼接对应 merge；精确性 = `Eval` 在 `I` 上重现段映射 `ψ`；
正则性 = 每个 `σ_m` 连续。 -/
structure ContinuousSegmentSummary (F : PolynomialStepFamily) (D : ℕ) where
                                                             
  merge : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  merge_assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  /-- 求值 `Eval : ℝ^D → ℝ → ℝ`（摘要 + 入射状态 → 出射状态） -/
  eval : (Fin D → ℝ) → ℝ → ℝ
  /-- 段摘要 `σ_m`，`m = 1` 时为叶子编码 `L(x) = q([P_x])` -/
  σ : (m : ℕ) → (Fin m → F.U) → (Fin D → ℝ)
  /-- 代数性：`q(S₁S₂) = q(S₁) ⊕ q(S₂)` -/
  concat : ∀ (m n : ℕ) (x : Fin m → F.U) (y : Fin n → F.U),
      σ (m + n) (Fin.append x y) = merge (σ m x) (σ n y)
  /-- 精确性：`Eval(σ_m(x), h) = ψ_m(x)(h)` 对一切 `h ∈ I` -/
  exact : ∀ (m : ℕ) (x : Fin m → F.U) (h : ℝ), h ∈ F.I →
      eval (σ m x) h = (F.ψ x).eval h
  /-- 连续类正则性：每个 `σ_m : U^m → ℝ^D` 连续 -/
  σ_cont : ∀ m : ℕ, Continuous (σ m)

                                                 
                                                      
                      
structure RegularSegmentSummary (F : PolynomialStepFamily) (D : ℕ) where
  /-- 底层连续段摘要 -/
  toContinuous : ContinuousSegmentSummary F D
  /-- merge（视为 `ℝ^D × ℝ^D` 上的映射）局部 Lipschitz -/
  merge_lipschitz :
      LocallyLipschitz (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
        toContinuous.merge p.1 p.2)
  /-- 叶子编码 `L = σ 1` 局部 Lipschitz -/
  leaf_lipschitz : LocallyLipschitz (toContinuous.σ 1)

end Fugue
