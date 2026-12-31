import Mathlib

   
                               

                                                                             
                                           

                                 
                                                        
                                                       

                                                              
                                                          
                                                        

                                       
                                        
                                              
                                                    
                                        
                                                      
  

namespace Fugue

/-- **轨道分离族（母定理的对象侧）**：参数空间 `U ⊆ ℝ^p` 开非空；
状态集 `X`、轨点集 `orbit ⊆ X`、段映射 `ψ_m : U^m → (X → X)`；
核心假设是轨道分离——长度相同的两个输入段，若其段映射在轨点集上
逐点一致，则输入段本身相等。这是 Theorem 3.7 中由剥离定理承担的
「输入可从输出恢复」刚性的抽象化，不涉及任何多项式结构。 -/
structure OrbitFamily (p : ℕ) where
  /-- 参数空间 `U ⊆ ℝ^p`（开：维数论证需要 `U^m` 内有非空开集） -/
  U : Set (Fin p → ℝ)
  /-- `U` 开 -/
  U_open : IsOpen U
  /-- `U` 非空（否则维数下界对空域平凡失效） -/
  U_nonempty : U.Nonempty
  /-- 状态集（无拓扑：证明只用摘要侧 `σ_m` 的连续性，`eval` 不需要连续） -/
  X : Type
  /-- 轨点集 `orbit ⊆ X`：精确性与轨道分离的量化域 -/
  orbit : Set X
  /-- 段映射 `ψ_m(x₁,…,x_m) : X → X`，`m` 为段长（`m = 0` 语义由实例自定） -/
  ψ : {m : ℕ} → (Fin m → U) → (X → X)
  /-- 轨道分离：`ψ_m x` 与 `ψ_m y` 在轨点集上逐点相等 ⇒ `x = y` -/
  orbit_separated : ∀ {m : ℕ} (x y : Fin m → U),
    (∀ h, h ∈ orbit → ψ x h = ψ y h) → x = y

/-- **轨道摘要（Definition 3.4 的族无关版本，连续类）**：
摘要空间 `ℝ^D` 与段长无关；`σ m x` 是长度 `m` 的输入段的摘要；
代数性 = 段拼接对应 merge；精确性 = `eval` 在轨点集上重现段映射；
正则性 = 每个 `σ_m : U^m → ℝ^D` 连续。
与 `Fugue/Def/SegmentSummary.lean` 的 `ContinuousSegmentSummary` 逐字段平行，
仅把 `Polynomial ℝ` 的求值换成一般状态集上的 `ψ`。 -/
structure OrbitSummary {p : ℕ} (F : OrbitFamily p) (D : ℕ) where
  /-- 摘要合并 `⊕ : ℝ^D → ℝ^D → ℝ^D`（取全局结合） -/
  merge : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  /-- merge 结合 -/
  merge_assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  /-- 求值 `Eval : ℝ^D → X → X`（摘要 + 入射状态 → 出射状态） -/
  eval : (Fin D → ℝ) → F.X → F.X
  /-- 段摘要 `σ_m` -/
  σ : (m : ℕ) → (Fin m → F.U) → (Fin D → ℝ)
  /-- 代数性：`q(S₁S₂) = q(S₁) ⊕ q(S₂)` -/
  concat : ∀ (m n : ℕ) (x : Fin m → F.U) (y : Fin n → F.U),
      σ (m + n) (Fin.append x y) = merge (σ m x) (σ n y)
  /-- 精确性：`Eval(σ_m(x), h) = ψ_m(x)(h)` 对一切轨点 `h` -/
  exact : ∀ (m : ℕ) (x : Fin m → F.U) (h : F.X), h ∈ F.orbit →
      eval (σ m x) h = F.ψ x h
  /-- 连续类正则性：每个 `σ_m : U^m → ℝ^D` 连续 -/
  σ_cont : ∀ m : ℕ, Continuous (σ m)

end Fugue
