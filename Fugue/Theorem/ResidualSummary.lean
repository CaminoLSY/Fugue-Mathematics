import Fugue.Theorem.ResidualQuotient
import Fugue.Def.QuotientRep
import Mathlib

/-!
# ResidualSummary：有限域摘要落到残差商

`ResidualQuotient` 给出与具体观察系统无关的最小语义商。本文件把有限域
`FiniteSegmentSummary` 接回这个商：段摘要 `σ` 在 `EvalFaithful` 下下降到
残差商，下面先以 `FaithfulSummaryWitness` 包装其单射性。后续
`SummaryReachableSeparation.lean` 已直接由 `exact` 证明残差完备性，
并只用 `EvalFaithful` 得到该因子单射，无需另加分离见证的存在性假设。
-/

namespace Fugue

open Polynomial

abbrev SegmentState (U : Type*) := Σ m : ℕ, Fin m → U

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- 把有限域多项式段看成观察系统：观察者选择 `t : 𝔽ₚ`，后缀索引退化为
`Unit`，输出就是段复合多项式在 `t` 处的值。 -/
noncomputable def segmentObservationSystem :
    ObservationSystem (SegmentState U) (ZMod p) (ZMod p) Unit where
  observe := fun t _ s => (finψ P s.2).eval t

/-- 段摘要在不依赖段长度的总和类型上的包装。 -/
def segmentSummaryMap {D : ℕ}
    (S : FiniteSegmentSummary P D) : SegmentState U → (Fin D → ZMod p) :=
  fun s => S.σ s.1 s.2

/-- `EvalFaithful` 正好说明摘要对残差等价类常值，因此可以下降到残差商。 -/
theorem segmentSummaryMap_residual_respects {D : ℕ}
    (S : FiniteSegmentSummary P D) (hfaith : S.EvalFaithful) :
    ∀ x y : SegmentState U,
      ResidualEquiv (segmentObservationSystem P) x y →
        segmentSummaryMap P S x = segmentSummaryMap P S y := by
  intro x y hxy
  rcases x with ⟨m, x⟩
  rcases y with ⟨n, y⟩
  apply hfaith
  intro t
  simpa [segmentObservationSystem] using hxy t ()

/-- 摘要的残差商因子：这是 `σ` 的规范语义版本。 -/
noncomputable def residualSummaryFactor {D : ℕ}
    (S : FiniteSegmentSummary P D) (hfaith : S.EvalFaithful) :
    ResidualQuotient (segmentObservationSystem P) → (Fin D → ZMod p) :=
  residualFactor (segmentObservationSystem P) (segmentSummaryMap P S)
    (segmentSummaryMap_residual_respects P S hfaith)

@[simp] theorem residualSummaryFactor_mk {D : ℕ}
    (S : FiniteSegmentSummary P D) (hfaith : S.EvalFaithful)
    (s : SegmentState U) :
    residualSummaryFactor P S hfaith
        (residualQuotientMk (segmentObservationSystem P) s) =
      segmentSummaryMap P S s := by
  exact residualFactor_mk _ _ _ _

/-- `FaithfulSummaryWitness` 的可达态分离条件，改写成摘要映射的残差完备性：
摘要一旦碰撞，所有观察值都相同。 -/
theorem faithfulSummary_residual_complete {D : ℕ}
    (W : FaithfulSummaryWitness P D) :
    ResidualComplete (segmentObservationSystem P)
      (segmentSummaryMap P W.summary) := by
  intro x y hxy
  rcases x with ⟨m, x⟩
  rcases y with ⟨n, y⟩
  intro t h
  have hmerge :
      W.summary.merge W.v₀ (W.summary.σ m x) =
        W.summary.merge W.v₀ (W.summary.σ n y) := by
    change W.summary.σ m x = W.summary.σ n y at hxy
    rw [hxy]
  simpa [segmentObservationSystem] using
    W.separating_on_reachable x y hmerge t

/-- 规范因子在完备摘要见证下单射：残差商类恰好由摘要状态分离。 -/
theorem faithfulSummary_residual_factor_injective {D : ℕ}
    (W : FaithfulSummaryWitness P D) :
    Function.Injective
      (residualSummaryFactor P W.summary W.eval_faithful) := by
  apply residualFactor_injective
    (segmentObservationSystem P)
    (segmentSummaryMap P W.summary)
    (segmentSummaryMap_residual_respects P W.summary W.eval_faithful)
  exact faithfulSummary_residual_complete P W

end Fugue
