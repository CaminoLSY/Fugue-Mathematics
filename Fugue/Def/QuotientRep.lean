  
                                             

                           

                                               
                                  
                                                  
                                   
                                               
                        

               

                                                       
                        
                                                                       
                                         
                                 
                                                      
                                                 
                                         
                       
                                                          
  

import Fugue.Def.EvalQuotient
import Fugue.Def.FiniteFamily
import Mathlib

namespace Fugue

/-- **半群的 eval-商像**：`compSemigroup P` 经 `⟦·⟧`
（`Con.mk'`）映入 `EvalQuotient K` 的子半群。修正版母定理中
"摘要"的代数身份——所有 eval-不可区分的信息已被商掉。 -/
noncomputable def quotientSemigroup {K : Type*} [CommSemiring K] {U : Type*}
    (P : U → Polynomial K) : Subsemigroup (EvalQuotient K) :=
  (compSemigroup P).map (Con.mk' (evalCon K)).toMulHom

/-- **复合幺半群**：生成元在 `comp` 下生成的子幺半群——
含单位元 `X`（空段 `finψ ∅ = X` 的归属地；`compSemigroup`
不含单位元使 `σ₀` 无对应商元，⟸ 方向须在此幺半群上取表示）。 -/
noncomputable def compMonoid {K : Type*} [CommSemiring K] {U : Type*}
    (P : U → Polynomial K) : Submonoid (PolyComp K) :=
  Submonoid.closure (Set.range fun x : U => (P x : PolyComp K))

/-- **幺半群的 eval-商像**：`compMonoid P` 经 `⟦·⟧` 映入
`EvalQuotient K` 的子幺半群——含 `⟦X⟧`（商的单位元）。 -/
noncomputable def quotientMonoid {K : Type*} [CommSemiring K] {U : Type*}
    (P : U → Polynomial K) : Submonoid (EvalQuotient K) :=
  (compMonoid P).map (Con.mk' (evalCon K))

/-- **`K^D` 忠实表示**：`EvalQuotient K` 的子半群 `S`（典型取
`quotientSemigroup P` 或 `quotientMonoid P`）到 `K^D → K^D`
（函数复合）半群的单射乘法保持映射。与 `FaithfulRep`
（ℝ^D 连续自映射）平行——表示范畴与摘要状态域 `K^D` 对齐；
`map_mul` 方向 `toFun (g*h) = toFun g ∘ toFun h` 与 `FaithfulRep`、
`merge` 反序复合律一致。 -/
structure KFaithfulRep {K : Type*} [CommSemiring K]
    (S : Subsemigroup (EvalQuotient K)) (D : ℕ) where
  /-- 表示映射：商半群元 ↦ `K^D` 自映射 -/
  toFun : S → (Fin D → K) → (Fin D → K)
  /-- 乘法保持：商中的 comp 映为函数复合 -/
  map_mul : ∀ g h : S, toFun (g * h) = toFun g ∘ toFun h
  /-- 忠实性：不同商元给出不同作用 -/
  injective : Function.Injective toFun

/-- **循环忠实表示**：忠实表示外加一个能分离商元的状态。

这里把“表示维数”和“摘要能否读出商元”分开记录：`injective` 只说明
不同商元给出不同自映射，`cyclic` 才说明固定状态 `v₀` 的轨道已经足以
区分所有商元。这正是从表示回到有限维精确摘要时不可省略的条件。 -/
structure KFaithfulCyclicRep {K : Type*} [CommSemiring K]
    (S : Subsemigroup (EvalQuotient K)) (D : ℕ) where
  rep : KFaithfulRep S D
  v₀ : Fin D → K
  cyclic : Function.Injective (fun q => rep.toFun q v₀)

/-- **eval-忠实摘要**：eval 相等的段给出相同摘要态——摘要只看见
复合函数的函数值而非段结构。三个正例摘要均满足：
frobenius（`σ = ∑`，eval-等价 ⟺ 和相等）、shift/scale
（无限域上 evalCon = 等式，`QuotientFaithful`）。非平凡条件：
向 σ 注入段长奇偶等冗余坐标可构造**非** eval-忠实的精确摘要
——本条件恰是"真摘要"与"填充摘要"的分界，也是 ⟹ 方向
（摘要 → `KFaithfulRep`）所需的关键假设
（`Theorem/QuotientRepForward.lean`）。 -/
def FiniteSegmentSummary.EvalFaithful {p : ℕ} [Fact p.Prime] {U : Type*}
    {P : U → Polynomial (ZMod p)} {D : ℕ} (S : FiniteSegmentSummary P D) :
    Prop :=
  ∀ {m n : ℕ} (x : Fin m → U) (y : Fin n → U),
    (∀ t : ZMod p, (finψ P x).eval t = (finψ P y).eval t) →
      S.σ m x = S.σ n y

/-- **可观测摘要见证**：摘要下降到 eval-商，并且存在一个状态使
`merge` 在所有可达摘要态上分离观察商。只要求可达态上的分离，避免
把反向构造人为加强为整个 `𝔽_p^D` 上的全局单射。
后续 `SummaryReachableSeparation.lean` 已证明空段摘要态总满足分离条件；
给定 `EvalFaithful` 后，该见证的存在性不再增加额外限制。 -/
structure FaithfulSummaryWitness {p : ℕ} [Fact p.Prime] {U : Type*}
    (P : U → Polynomial (ZMod p)) (D : ℕ) where
  summary : FiniteSegmentSummary P D
  eval_faithful : summary.EvalFaithful
  v₀ : Fin D → ZMod p
  separating_on_reachable : ∀ {m n : ℕ} (x : Fin m → U) (y : Fin n → U),
    summary.merge v₀ (summary.σ m x) =
        summary.merge v₀ (summary.σ n y) →
      ∀ t : ZMod p, (finψ P x).eval t = (finψ P y).eval t

/-- **修正版母命题的存在性外壳（有限域陈述层）**：对 𝔽_p 上的步映射族 `P`，
"∃D 精确段摘要（`FiniteSegmentSummary`，状态 `𝔽_p^D`）"
⟺ "eval-商半群有 D 维 `𝔽_p^D` 忠实表示"。

相对 `PositiveMotherConjecture` 的两处修正：
- 右项取 `quotientSemigroup`——摘要只看见 eval-商；
- 表示目标为 `K^D`——与摘要状态域同范畴（`(ZMod p,+)` 在 ℝ¹
  无忠实表示但在 𝔽_p¹ 忠实，`frobenius_quotient_rep`）。

完整的同维桥接需要额外的 `EvalFaithful` 和循环态条件，见
`Theorem/ObservableComposition.lean`. -/
def QuotientMotherConjecture {p : ℕ} [Fact p.Prime] {U : Type*}
    (P : U → Polynomial (ZMod p)) : Prop :=
  (∃ D : ℕ, Nonempty (FiniteSegmentSummary P D)) ↔
    (∃ D : ℕ, Nonempty (KFaithfulRep (quotientSemigroup P) D))

end Fugue
