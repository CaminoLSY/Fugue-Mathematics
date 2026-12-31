import Mathlib
import Fugue.Def.PolynomialFamily
import Fugue.Def.SegmentSummary

   
                        

                                           
                             
                                             
          

                                             
                                            
                   
                                             
                                       
                     
                                           
                                            
                                        
                           

                        
                                        
  

namespace Fugue

/-- 复合单子：`Polynomial K` 在 `comp` 下的单子结构
（幺元 `X`，乘法 `p * q = p.comp q`）。 -/
def PolyComp (K : Type*) [CommSemiring K] := Polynomial K

namespace PolyComp

open Polynomial

variable {K : Type*} [CommSemiring K]

noncomputable instance : Mul (PolyComp K) := ⟨fun p q => p.comp q⟩

noncomputable instance : One (PolyComp K) := ⟨Polynomial.X⟩

noncomputable instance : Monoid (PolyComp K) where
  mul_assoc := comp_assoc
  one_mul := fun _ => X_comp
  mul_one := fun _ => comp_X

/-- `PolyComp` 层面求值（转发 `Polynomial.eval`）——别名是 `def`，
`Polynomial` 的 `.eval`/`.comp` 点标记法在 `PolyComp` 元上不解析，
统一走本层包装以保证 rw 模式类型对齐。 -/
def eval {K : Type*} [CommSemiring K] (p : PolyComp K) (t : K) : K :=
  Polynomial.eval t p

/-- `comp` 乘法下的求值律（转发 `Polynomial.eval_comp`）。 -/
theorem eval_mul {K : Type*} [CommSemiring K] (p q : PolyComp K) (t : K) :
    (p * q).eval t = p.eval (q.eval t) := Polynomial.eval_comp

end PolyComp

/-- **参数化族生成的复合半群**：`{P_x : x ∈ U}` 在 `comp` 下生成的
`PolyComp` 子半群。只依赖步映射 `P` 本身——`PolynomialStepFamily`
与 `AffineStepFamily`（q = 1 平行族）的 `P` 字段都可实例化；
每个段映射 `ψ_m(x)` 是 `m` 个生成元的复合，故 `ψ` 的像落于此半群。 -/
noncomputable def compSemigroup {K : Type*} [CommSemiring K] {U : Type*}
    (P : U → Polynomial K) : Subsemigroup (PolyComp K) :=
  Subsemigroup.closure (Set.range fun x : U => (P x : PolyComp K))

/-- **`D` 维连续忠实表示**：`P` 生成的复合半群到 `ℝ^D` 上连续自映射
（以函数复合为乘法）的单射乘法保持映射。
`map_mul` 的方向取 `toFun (g * h) = toFun g ∘ toFun h`，
与 `merge` 的反序复合律（`SummaryMergeAction`）相容。
系数域 `K` 任意——𝔽_p 族的复合半群亦可表示到 `ℝ^D` 自映射。 -/
structure FaithfulRep {K : Type*} [CommSemiring K] {U : Type*}
    (P : U → Polynomial K) (D : ℕ) where
  /-- 表示映射：半群元 ↦ `ℝ^D` 自映射 -/
  toFun : compSemigroup P → (Fin D → ℝ) → (Fin D → ℝ)
  /-- 乘法保持：`g * h = g.comp h` 映为函数复合 -/
  map_mul : ∀ g h : compSemigroup P, toFun (g * h) = toFun g ∘ toFun h
  /-- 忠实性：不同半群元给出不同作用 -/
  injective : Function.Injective toFun
  /-- 每个像自映射连续 -/
  continuous : ∀ g, Continuous (toFun g)

namespace PolynomialStepFamily

variable (F : PolynomialStepFamily)

/-- 摘要状态的半群结构载体：以给定 `merge` 运算为乘法的类型别名。
（`_m` 为幻影参数：同一 `Fin D → ℝ` 依不同 `merge` 区分乘法结构。） -/
def MergeState (D : ℕ) (_m : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)) :=
  Fin D → ℝ

instance {D : ℕ} {m : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)} :
    Mul (MergeState D m) := ⟨m⟩

/-- **摘要半群**：叶子编码 `{σ₁(x) : x ∈ U}` 在 `merge` 下生成的
子半群。`concat`（`σ(x⊕y) = merge(σx, σy)`）归纳给出每个
`σ_m(x)` 都是 `m` 个叶子的 merge 折叠，故所有段摘要态都在其中。 -/
noncomputable def summarySemigroup {D : ℕ} (S : ContinuousSegmentSummary F D) :
    Subsemigroup (MergeState D S.merge) :=
  Subsemigroup.closure (Set.range fun x : F.U => S.σ 1 (fun _ => x))

                                          
                                      

               
                                           
                                            
                                        
                                       
                            
def PositiveMotherConjecture (F : PolynomialStepFamily) : Prop :=
  (∃ D : ℕ, Nonempty (ContinuousSegmentSummary F D)) ↔
    (∃ D : ℕ, Nonempty (FaithfulRep F.P D))

end PolynomialStepFamily
end Fugue
