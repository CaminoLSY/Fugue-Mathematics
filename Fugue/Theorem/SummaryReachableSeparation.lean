/-
# SummaryReachableSeparation: the empty segment supplies separation

For an exact segment summary, equality after merging the empty-segment state
implies equality of every point observation. Thus the separating-state field of
FaithfulSummaryWitness adds no existence restriction once EvalFaithful is given.
Canonicality itself is not derived from exactness.
-/

import Fugue.Theorem.ObservableComposition

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
    (P : U → Polynomial (ZMod p))

private theorem finpsi_empty_prepend {m : ℕ} (x : Fin m → U) :
    finψ P (Fin.append (fun i : Fin 0 => i.elim0) x) = finψ P x := by
  unfold finψ
  have he : (fun i => P (Fin.append (fun j : Fin 0 => j.elim0) x i)) =
      P ∘ Fin.append (fun j : Fin 0 => j.elim0) x := rfl
  rw [he, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
    List.ofFn_fin_append, List.ofFn_zero, List.nil_append]
  rw [← List.ofFn_comp']

/-- Only concatenation and exact evaluation are needed; neither global merge
injectivity nor canonicality is used. -/
theorem FiniteSegmentSummary.empty_state_separates {D : ℕ}
    (S : FiniteSegmentSummary P D) {m n : ℕ} (x : Fin m → U) (y : Fin n → U)
    (h : S.merge (S.σ 0 (fun i => i.elim0)) (S.σ m x) =
      S.merge (S.σ 0 (fun i => i.elim0)) (S.σ n y)) :
    ∀ t, (finψ P x).eval t = (finψ P y).eval t := by
  rw [← S.concat, ← S.concat] at h
  intro t
  have he := congrArg (fun v => S.eval v t) h
  rw [S.exact, S.exact, finpsi_empty_prepend, finpsi_empty_prepend] at he
  exact he

def FiniteSegmentSummary.toFaithfulSummaryWitness {D : ℕ}
    (S : FiniteSegmentSummary P D) (hf : S.EvalFaithful) :
    FaithfulSummaryWitness P D where
  summary := S
  eval_faithful := hf
  v₀ := S.σ 0 (fun i => i.elim0)
  separating_on_reachable := S.empty_state_separates P

theorem faithful_summary_iff_eval_faithful_summary {D : ℕ} :
    Nonempty (FaithfulSummaryWitness P D) ↔
      ∃ S : FiniteSegmentSummary P D, S.EvalFaithful := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.summary, W.eval_faithful⟩
  · rintro ⟨S, hf⟩
    exact ⟨S.toFaithfulSummaryWitness P hf⟩

theorem eval_faithful_summary_iff_cyclic_rep {D : ℕ}
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    (∃ S : FiniteSegmentSummary P D, S.EvalFaithful) ↔
      Nonempty (KFaithfulCyclicRep ((quotientMonoid P).toSubsemigroup) D) :=
  (faithful_summary_iff_eval_faithful_summary P).symm.trans
    (faithful_summary_iff_cyclic_rep P hsub)

/-- Exact observations alone already imply residual completeness. -/
theorem FiniteSegmentSummary.residual_complete {D : ℕ}
    (S : FiniteSegmentSummary P D) :
    ResidualComplete (segmentObservationSystem P) (segmentSummaryMap P S) := by
  intro x y hxy t _
  change S.σ x.1 x.2 = S.σ y.1 y.2 at hxy
  change (finψ P x.2).eval t = (finψ P y.2).eval t
  rw [← S.exact, ← S.exact, hxy]

theorem eval_faithful_residual_factor_injective {D : ℕ}
    (S : FiniteSegmentSummary P D) (hf : S.EvalFaithful) :
    Function.Injective (residualSummaryFactor P S hf) := by
  apply residualFactor_injective (segmentObservationSystem P)
    (segmentSummaryMap P S) (segmentSummaryMap_residual_respects P S hf)
  exact S.residual_complete P

end Fugue
