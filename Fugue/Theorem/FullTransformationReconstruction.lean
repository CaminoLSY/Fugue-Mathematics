/-
# FullTransformationReconstruction

Below the pair-defect threshold, a separating orbit reconstructs an
n-weight dissociated family in the local coefficient image.
-/

import Fugue.Theorem.FullTransformationDefect
import Fugue.Theorem.DissociatedExtension

namespace Fugue

open scoped BigOperators
namespace TransformationCut

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

/-- Additive pointed cuts and a negative local flip separate the constant
difference from every sum of two tail subset sums. -/
theorem binary_additive_sum_separation
    (A : Function.End (Fin (k + 1)) →* Module.End K V) (o : Fin k)
    (v₀ : V) (hcyc : Function.Injective (fun g => A g v₀))
    (hadd : ∀ s : Finset (Fin k), binaryDefect A o s = 0)
    (hneg : ∀ y, y ∈ localImage A o → localFlip A o y = -y)
    (s t : Finset (Fin k)) :
    A (transformationConstant o.succ) v₀ - A zeroMap v₀ ≠
      (∑ i ∈ s, probe A o i v₀) + ∑ i ∈ t, probe A o i v₀ := by
  classical
  intro he
  let wa := A zeroMap v₀
  let wb := A (transformationConstant o.succ) v₀
  have horbit (r : Finset (Fin k)) :
      A (cutMap o r) v₀ = wa + ∑ i ∈ r, probe A o i v₀ := by
    have hb : binaryCut A o r = ∑ i ∈ r, probe A o i := sub_eq_zero.mp (hadd r)
    have hv := congrArg (fun f : Module.End K V => f v₀) hb
    change A (cutMap o r) v₀ - wa = (∑ i ∈ r, probe A o i) v₀ at hv
    simp only [LinearMap.sum_apply] at hv
    simpa [add_comm] using (sub_eq_iff_eq_add.mp hv)
  let f := flipMap o * cutMap o t
  have hcomp : A (cutMap o t) + A f = A zeroMap + A (transformationConstant o.succ) := by
    apply binary_complement_operator_identity A o hneg
    intro x
    dsimp [cutMap]
    split_ifs <;> simp
  have hcompv := congrArg (fun q : Module.End K V => q v₀) hcomp
  change A (cutMap o t) v₀ + A f v₀ = wa + wb at hcompv
  have hforbit : A f v₀ = wb - ∑ i ∈ t, probe A o i v₀ := by
    rw [horbit] at hcompv
    apply eq_sub_of_add_eq
    apply add_left_cancel (a := wa)
    calc
      wa + (A f v₀ + ∑ i ∈ t, probe A o i v₀) =
          (wa + ∑ i ∈ t, probe A o i v₀) + A f v₀ := by abel
      _ = wa + wb := hcompv
  have hsum : (∑ i ∈ s, probe A o i v₀) =
      (wb - wa) - ∑ i ∈ t, probe A o i v₀ := eq_sub_of_add_eq he.symm
  have hcollision : A (cutMap o s) v₀ = A f v₀ := by
    rw [horbit, hforbit, hsum]
    abel
  have hmaps : cutMap o s = f := hcyc hcollision
  have hz := congrFun hmaps 0
  change cutMap o s 0 = flipMap o (cutMap o t 0) at hz
  simp [flipMap, Ne.symm (Fin.succ_ne_zero o)] at hz

theorem linearCyclic_zeroMap_ne_zero {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin (k + 1))) K D) (o : Fin k) :
    linearCyclicModuleAction R zeroMap R.v₀ ≠ 0 := by
  have hn : transformationConstant o.succ ≠ (zeroMap : Function.End (Fin (k + 1))) := by
    intro h
    exact Fin.succ_ne_zero o (congrFun h 0)
  exact linear_cyclic_left_zero_orbit_ne_zero R zeroMap
    (transformationConstant o.succ) rfl hn

noncomputable def constantDifference
    (A : Function.End (Fin (k + 1)) →* Module.End K V) (o : Fin k) (v₀ : V) :
    localImage A o :=
  ⟨A (transformationConstant o.succ) v₀ - A zeroMap v₀,
    constants_difference_mem_image A o v₀⟩

/-- The extra weight is the constant difference minus the total of the tail. -/
noncomputable def reconstructedWeights
    (A : Function.End (Fin (k + 1)) →* Module.End K V) (o : Fin k) (v₀ : V) :
    Fin (k + 1) → localImage A o :=
  Fin.lastCases (constantDifference A o v₀ - ∑ i, tailWeights A o v₀ i)
    (tailWeights A o v₀)

theorem reconstructedWeights_dissociated
    (A : Function.End (Fin (k + 1)) →* Module.End K V) (o : Fin k)
    (v₀ : V) (hcyc : Function.Injective (fun g => A g v₀))
    (hadd : ∀ s : Finset (Fin k), binaryDefect A o s = 0)
    (hneg : ∀ y, y ∈ localImage A o → localFlip A o y = -y) :
    HasDistinctSubsetSums (reconstructedWeights A o v₀) := by
  classical
  apply dissociated_append_of_not_sum _ (tailWeights_dissociated A o v₀ hcyc hadd)
  intro s t he
  have hv := congrArg (Submodule.subtype (localImage A o)) he
  simp only [map_sum, map_add] at hv
  change A (transformationConstant o.succ) v₀ - A zeroMap v₀ =
    (∑ i ∈ s, probe A o i v₀) + ∑ i ∈ t, probe A o i v₀ at hv
  exact (binary_additive_sum_separation A o v₀ hcyc hadd hneg s t) hv

theorem low_dimension_reconstructedWeights_dissociated [FiniteDimensional K V]
    (A : Function.End (Fin (k + 1)) →* Module.End K V) (o : Fin k)
    (v₀ : V) (hcyc : Function.Injective (fun g => A g v₀))
    (hw₀ : A zeroMap v₀ ≠ 0) (h2 : (2 : K) ≠ 0)
    (hdim : Module.finrank K V <
      k * Module.finrank K (localImage A o) + k.choose 2 + 1) :
    HasDistinctSubsetSums (reconstructedWeights A o v₀) := by
  exact reconstructedWeights_dissociated A o v₀ hcyc
    (binaryDefect_eq_zero_of_dimension_lt A o v₀ hw₀ hdim)
    (localFlip_negation_of_dimension_lt A o v₀ hw₀ h2 hdim)

theorem low_dimension_dissociatedRank_bound [FiniteDimensional K V]
    (A : Function.End (Fin (k + 1)) →* Module.End K V) (o : Fin k)
    (v₀ : V) (hcyc : Function.Injective (fun g => A g v₀))
    (hw₀ : A zeroMap v₀ ≠ 0) (h2 : (2 : K) ≠ 0)
    (hdim : Module.finrank K V <
      k * Module.finrank K (localImage A o) + k.choose 2 + 1) :
    dissociatedRank K (k + 1) ≤ (Module.finrank K (localImage A o) : WithTop ℕ) := by
  exact dissociated_rank_le_finrank_of_weights _
    (low_dimension_reconstructedWeights_dissociated A o v₀ hcyc hw₀ h2 hdim)

end TransformationCut

/-- Any separating orbit either supplies the full additive coefficient rank
or pays the independent pair cost. -/
theorem full_transformation_reconstruction_or_pair_cost
    {K : Type*} [Field K] {k D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin (k + 1))) K D) (o : Fin k)
    (h2 : (2 : K) ≠ 0) :
    let d := Module.finrank K (TransformationCut.localImage (linearCyclicModuleAction R) o)
    (dissociatedRank K (k + 1) ≤ (d : WithTop ℕ) ∧ k * d + 1 ≤ D) ∨
      k * d + k.choose 2 + 1 ≤ D := by
  let A := linearCyclicModuleAction R
  let d := Module.finrank K (TransformationCut.localImage A o)
  change (dissociatedRank K (k + 1) ≤ (d : WithTop ℕ) ∧ k * d + 1 ≤ D) ∨
    k * d + k.choose 2 + 1 ≤ D
  have hw₀ : A TransformationCut.zeroMap R.v₀ ≠ 0 :=
    TransformationCut.linearCyclic_zeroMap_ne_zero R o
  have hb := TransformationCut.signed_dimension_bound A o R.v₀ hw₀ h2
  simp [Module.finrank_pi_fintype] at hb
  have hbase : k * d + 1 ≤ D := by
    change k * d + k.choose 2 *
      Module.finrank K (TransformationCut.positiveImage A o) + 1 ≤ D at hb
    omega
  by_cases hp : k * d + k.choose 2 + 1 ≤ D
  · exact Or.inr hp
  · apply Or.inl
    refine ⟨?_, hbase⟩
    apply TransformationCut.low_dimension_dissociatedRank_bound A o R.v₀ R.cyclic hw₀ h2
    simpa [Module.finrank_pi_fintype] using
      (by omega : D < k * d + k.choose 2 + 1)

/-- The ordinary Boolean lower bound gains a pair layer unless the full
additive rank is already paid for. -/
theorem full_transformation_pair_capacity_lower_bound
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 2 ≤ n) (h2 : (2 : K) ≠ 0) :
    min (((n - 1 : ℕ) : WithTop ℕ) * dissociatedRank K n + 1)
      (((n - 1 : ℕ) : WithTop ℕ) * booleanCodeRank K n +
        (((n - 1).choose 2 : ℕ) : WithTop ℕ) + 1) ≤
      linearCyclicDimension (Function.End (Fin n)) K := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    let o : Fin k := ⟨0, by omega⟩
    have hfeas : ∃ D, Nonempty (LinearCyclicRep (Function.End (Fin (k + 1))) K D) :=
      ⟨k * (k + 1) + 1, full_transformation_vector_weight_cyclic_exists hn
        (Pi.basisFun K (Fin (k + 1)))
        (distinct_subset_sums_of_linearIndependent _ (Pi.basisFun K (Fin (k + 1))).linearIndependent)⟩
    change min ((k : WithTop ℕ) * dissociatedRank K (k + 1) + 1)
      ((k : WithTop ℕ) * booleanCodeRank K (k + 1) + (k.choose 2 : WithTop ℕ) + 1) ≤
      minimumDimension (fun D => Nonempty (LinearCyclicRep (Function.End (Fin (k + 1))) K D))
    rw [minimumDimension_of_exists hfeas]
    obtain ⟨R⟩ := Nat.find_spec hfeas
    let A := linearCyclicModuleAction R
    let d := Module.finrank K (TransformationCut.localImage A o)
    have hβ : booleanCodeRank K (k + 1) ≤ (d : WithTop ℕ) :=
      (booleanCodeRank_le_iff_card (k + 1) d).mpr
        (TransformationCut.localImage_card_bound A o R.v₀ R.cyclic)
    rcases full_transformation_reconstruction_or_pair_cost R o h2 with ⟨hm, hb⟩ | hp
    · have hmul := mul_le_mul_of_nonneg_left hm (by positivity : (0 : WithTop ℕ) ≤ k)
      have hdim : (k : WithTop ℕ) * (d : WithTop ℕ) + 1 ≤ (Nat.find hfeas : WithTop ℕ) := by
        exact_mod_cast hb
      have hu : (k : WithTop ℕ) * dissociatedRank K (k + 1) + 1 ≤
          (Nat.find hfeas : WithTop ℕ) := by
        have hstep : (k : WithTop ℕ) * dissociatedRank K (k + 1) + 1 ≤
            (k : WithTop ℕ) * (d : WithTop ℕ) + 1 := by
          simpa [add_comm] using add_le_add_right hmul 1
        exact hstep.trans hdim
      exact (min_le_left _ _).trans hu
    · have hmul := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : WithTop ℕ) ≤ k)
      have hdim : (k : WithTop ℕ) * (d : WithTop ℕ) + (k.choose 2 : WithTop ℕ) + 1 ≤
          (Nat.find hfeas : WithTop ℕ) := by exact_mod_cast hp
      have hstep : (k : WithTop ℕ) * booleanCodeRank K (k + 1) +
          (k.choose 2 : WithTop ℕ) + 1 ≤
          (k : WithTop ℕ) * (d : WithTop ℕ) + (k.choose 2 : WithTop ℕ) + 1 := by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right (add_le_add_right hmul (k.choose 2 : WithTop ℕ)) 1
      exact (min_le_right _ _).trans (hstep.trans hdim)

/-- A pair-cost comparison closes the additive capacity formula even when
the Boolean and dissociated coefficient ranks differ. -/
theorem full_transformation_capacity_eq_of_pair_cost_dominates
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 2 ≤ n) (h2 : (2 : K) ≠ 0)
    (hcost : ((n - 1 : ℕ) : WithTop ℕ) * dissociatedRank K n ≤
      ((n - 1 : ℕ) : WithTop ℕ) * booleanCodeRank K n +
        (((n - 1).choose 2 : ℕ) : WithTop ℕ)) :
    linearCyclicDimension (Function.End (Fin n)) K =
      ((n - 1 : ℕ) : WithTop ℕ) * dissociatedRank K n + 1 := by
  apply le_antisymm
  · exact (full_transformation_capacity_boolean_dissociated_bracket hn).2
  · have hb := full_transformation_pair_capacity_lower_bound hn h2
    have hc : ((n - 1 : ℕ) : WithTop ℕ) * dissociatedRank K n + 1 ≤
        ((n - 1 : ℕ) : WithTop ℕ) * booleanCodeRank K n +
          (((n - 1).choose 2 : ℕ) : WithTop ℕ) + 1 := by
      simpa [add_comm] using add_le_add_right hcost 1
    rw [min_eq_left hc] at hb
    exact hb

end Fugue

