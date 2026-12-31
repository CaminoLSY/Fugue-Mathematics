import Fugue.Theorem.SegmentQuotientResidual
import Fugue.Theorem.FiniteCyclicRep
import Fugue.Theorem.QuotientRepBackward
import Fugue.Theorem.EvalQuotientFinite
import Mathlib

/-!
# ResidualCapacity：残差商上的集合层精确容量定律

`SegmentQuotientResidual` 已把有限段残差商规范等同于 `quotientMonoid P`。
本文件把这一等价直接运输到有限状态空间，证明带有
`FaithfulSummaryWitness` 的精确摘要满足无条件的集合层容量 iff：

\[
  \exists\,D\text{-维完备摘要}
  \quad\Longleftrightarrow\quad
  |\operatorname{ResidualQuotient}| \le p^D.
\]

与旧的 `finite_summary_iff_card_le` 不同，这里不要求
`quotientMonoid P = quotientSemigroup P`；单位元已经被残差商的规范等价
完整保留。受限范畴的额外维数仍留给仿射/线性层。
-/

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

set_option linter.style.haveILetI false in
theorem faithful_summary_iff_residual_card_le
    {D : ℕ} :
    Nonempty (FaithfulSummaryWitness P D) ↔
      Nat.card (quotientMonoid P) ≤ p ^ D := by
  letI : Finite (EvalQuotient (ZMod p)) := evalQuotient_finite_of_finite
  letI : Fintype (EvalQuotient (ZMod p)) := Fintype.ofFinite _
  letI : Fintype (quotientMonoid P) := Fintype.ofFinite _
  constructor
  · rintro ⟨W⟩
    let e : ResidualQuotient (segmentObservationSystem P) ≃ quotientMonoid P :=
      segmentResidualEquiv P
    let f : quotientMonoid P → (Fin D → ZMod p) :=
      (residualSummaryFactor P W.summary W.eval_faithful) ∘
        e.symm
    have hf : Function.Injective f := by
      intro q r hqr
      have hres : e.symm q = e.symm r := by
        apply faithfulSummary_residual_factor_injective P W
        simpa [f, Function.comp_def] using hqr
      exact e.symm.injective hres
    have hcard :
        Nat.card (quotientMonoid P) ≤ Nat.card (Fin D → ZMod p) :=
      Nat.card_le_card_of_injective f hf
    calc
      Nat.card (quotientMonoid P) ≤ Nat.card (Fin D → ZMod p) := hcard
      _ = p ^ D := by
        rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  · intro hcard
    have hcardM :
        Nat.card (quotientMonoid P) ≤ Nat.card (Fin D → ZMod p) := by
      calc
        Nat.card (quotientMonoid P) ≤ p ^ D := hcard
        _ = Nat.card (Fin D → ZMod p) := by
          rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
    have hcardM' :
        Fintype.card (quotientMonoid P) ≤
          Fintype.card (Fin D → ZMod p) := by
      simpa only [Nat.card_eq_fintype_card] using hcardM
    obtain ⟨R⟩ := finiteCyclicRep_of_card_le
      (M := quotientMonoid P) (K := ZMod p) D hcardM'
    let toM : (quotientMonoid P).toSubsemigroup → quotientMonoid P := fun q =>
      ⟨q.1, q.2⟩
    have htoM_mul (g h : (quotientMonoid P).toSubsemigroup) :
        toM (g * h) = toM g * toM h := by
      apply Subtype.ext
      rfl
    let rep : KFaithfulRep ((quotientMonoid P).toSubsemigroup) D := {
      toFun := fun q v => R.toFun (toM q) v
      map_mul := by
        intro g h
        rw [htoM_mul]
        exact R.map_mul (toM g) (toM h)
      injective := by
        intro g h e
        apply Subtype.ext
        have e' : R.toFun (toM g) = R.toFun (toM h) := by
          funext v
          exact congrFun e v
        have he := R.injective e'
        exact congrArg Subtype.val he
    }
    have hcyc : Function.Injective
        (fun q => rep.toFun q R.v₀) := by
      intro g h e
      apply Subtype.ext
      have e' : R.toFun (toM g) R.v₀ = R.toFun (toM h) R.v₀ := e
      have he := R.cyclic e'
      exact congrArg Subtype.val he
    exact faithful_summary_of_cyclic_rep P rep R.v₀ hcyc

end Fugue
