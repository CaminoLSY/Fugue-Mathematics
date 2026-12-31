/-
# CanonicalTransformationCapacity: transfer to an exact continuation task

A summary stores a canonical state for a finite transformation, answers every
point query, and updates that state linearly under left composition. Operators
need not satisfy multiplication laws outside the reachable span. The results
concern this task and do not assert lower bounds for arbitrary history-dependent
summaries, nonlinear updates, restricted queries, or merge implementation cost.
-/

import Fugue.Theorem.CanonicalLinearSummary
import Fugue.Theorem.CanonicalLinearStream
import Fugue.Theorem.FullTransformationFiveExact

namespace Fugue

/-- The observation is the whole function: equality of observations means
agreement on every point of the domain. -/
abbrev CanonicalTransformationSummary (K : Type*) [Field K] (n D : ℕ) :=
  CanonicalLinearSummary (Function.End (Fin n)) K (Fin n → Fin n) id D

theorem canonical_transformation_query_correct
    {K : Type*} [Field K] {n D : ℕ}
    (S : CanonicalTransformationSummary K n D) (f : Function.End (Fin n))
    (x : Fin n) : S.decode (S.encode f) x = f x :=
  congrFun (S.exact_observation f) x

theorem canonical_transformation_summary_dimension_eq
    (K : Type*) [Field K] (n : ℕ) :
    canonicalLinearSummaryDimension (Function.End (Fin n)) K (Fin n → Fin n) id =
      linearCyclicDimension (Function.End (Fin n)) K :=
  canonical_linear_summary_dimension_eq Function.injective_id

/-- A lower bound on all operational schemes, including those whose update
operators obey representation laws only on reachable directions. -/
theorem canonical_transformation_five_extension_lower_bound
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n D : ℕ} (hn : 2 ≤ n)
    (S : CanonicalTransformationSummary K n D) :
    (n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 ≤ D := by
  have h := full_transformation_five_extension_dimension_lower_bound_exact hn
    (S.toLinearCyclicRep Function.injective_id)
  exact h.trans S.reachable_finrank_le

/-- The existing five-field representation formula now gives an exact
capacity for the separately specified continuation-and-query task. -/
theorem canonical_transformation_five_extension_dimension_exact
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ} (hn : 2 ≤ n) :
    canonicalLinearSummaryDimension (Function.End (Fin n)) K (Fin n → Fin n) id =
      (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 : ℕ) : WithTop ℕ) := by
  rw [canonical_transformation_summary_dimension_eq]
  exact full_transformation_five_extension_linear_dimension_exact hn

theorem canonical_transformation_five_nine_dimension_exact :
    canonicalLinearSummaryDimension (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) id = (41 : WithTop ℕ) := by
  rw [canonical_transformation_summary_dimension_eq]
  exact full_transformation_five_nine_linear_dimension_exact

theorem canonical_transformation_five_nine_lower_bound {D : ℕ}
    (S : CanonicalTransformationSummary (ZMod 5) 9 D) : 41 ≤ D := by
  have h := canonical_transformation_five_extension_lower_bound
    (by decide : 2 ≤ 9) S
  norm_num [Nat.ceilDiv_eq_add_pred_div] at h
  exact h

theorem canonical_transformation_five_nine_optimal :
    Nonempty (CanonicalTransformationSummary (ZMod 5) 9 41) ∧
      ∀ D < 41, ¬ Nonempty (CanonicalTransformationSummary (ZMod 5) 9 D) :=
  minimumDimension_eq_coe_iff.mp canonical_transformation_five_nine_dimension_exact

/-- The same exact formula applies when only generators receive primitive
linear updates, provided their interpretation generates every transformation. -/
theorem canonical_transformation_five_extension_stream_dimension_exact
    {A K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ} (hn : 2 ≤ n)
    (interpret : FreeMonoid A →* Function.End (Fin n))
    (hgen : Function.Surjective interpret) :
    canonicalLinearStreamDimension A (Function.End (Fin n)) K (Fin n → Fin n)
      interpret id =
      (((n - 1) * (n ⌈/⌉ (2 * Module.finrank (ZMod 5) K)) + 1 : ℕ) : WithTop ℕ) := by
  exact (canonical_linear_stream_dimension_eq (K := K)
    (observe := (id : Function.End (Fin n) → (Fin n → Fin n)))
    hgen (fun _ _ h => h)).trans
    (full_transformation_five_extension_linear_dimension_exact hn)

theorem canonical_transformation_five_nine_stream_optimal
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    Nonempty (CanonicalLinearStream A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id 41) ∧
      ∀ D < 41, ¬ Nonempty (CanonicalLinearStream A (Function.End (Fin 9))
        (ZMod 5) (Fin 9 → Fin 9) interpret id D) := by
  have he : canonicalLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id = (41 : WithTop ℕ) := by
    exact (canonical_linear_stream_dimension_eq (K := ZMod 5)
      (observe := (id : Function.End (Fin 9) → (Fin 9 → Fin 9)))
      hgen (fun _ _ h => h)).trans full_transformation_five_nine_linear_dimension_exact
  exact minimumDimension_eq_coe_iff.mp he

end Fugue
