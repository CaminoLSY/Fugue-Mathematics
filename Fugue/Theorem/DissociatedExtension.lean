/-
# DissociatedExtension

Adjoining a weight outside the subset-sum difference set preserves
subset-sum separation. The argument uses only an additive commutative group.
-/

import Fugue.Theorem.DissociatedRankCapacity

namespace Fugue

open scoped BigOperators
private def tailFinset {k : ℕ} (s : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun j => j.castSucc ∈ s)

private lemma sum_tail_lastCases {V : Type*} [AddCommGroup V] {k : ℕ}
    (w : Fin k → V) (y : V)
    (s : Finset (Fin (k + 1))) (hs : Fin.last k ∉ s) :
    (∑ i ∈ s, Fin.lastCases y w i) =
      ∑ j ∈ tailFinset s, w j := by
  let r := tailFinset s
  apply Finset.sum_bij (s := s) (t := r)
    (f := fun i => Fin.lastCases y w i) (g := w)
    (fun i hi => i.castPred (by
      intro hlast
      exact hs (by simpa [hlast] using hi)))
  · intro i hi
    change i.castPred _ ∈ Finset.univ.filter (fun j => j.castSucc ∈ s)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.castSucc_castPred]
    exact hi
  · intro i₁ hi₁ i₂ hi₂ he
    have h1 : i₁ = (i₁.castPred (by
      intro hlast
      exact hs (by simpa [hlast] using hi₁))).castSucc := by
      symm
      exact Fin.castSucc_castPred i₁ (by
        intro hlast
        exact hs (by simpa [hlast] using hi₁))
    have h2 : i₂ = (i₂.castPred (by
      intro hlast
      exact hs (by simpa [hlast] using hi₂))).castSucc := by
      symm
      exact Fin.castSucc_castPred i₂ (by
        intro hlast
        exact hs (by simpa [hlast] using hi₂))
    apply Fin.ext
    have hc :
        (i₁.castPred (by
          intro hlast
          exact hs (by simpa [hlast] using hi₁))).castSucc =
          (i₂.castPred (by
            intro hlast
            exact hs (by simpa [hlast] using hi₂))).castSucc :=
      congrArg Fin.castSucc he
    exact congrArg Fin.val (h1.trans (hc.trans h2.symm))
    
  · intro j hj
    have hj' : j.castSucc ∈ s := by
      simpa [r, tailFinset] using hj
    refine ⟨j.castSucc, hj', ?_⟩
    apply Fin.ext
    simp
  · intro i hi
    have hne : i ≠ Fin.last k := by
      intro hlast
      exact hs (by simpa [hlast] using hi)
    have hi' : i = (i.castPred hne).castSucc :=
      (Fin.castSucc_castPred i hne).symm
    calc
      Fin.lastCases y w i =
          Fin.lastCases y w ((i.castPred hne).castSucc) := congrArg _ hi'
      _ = w (i.castPred hne) := Fin.lastCases_castSucc _

private lemma tailFinset_injective {k : ℕ}
    {s t : Finset (Fin (k + 1))}
    (hs : Fin.last k ∉ s) (ht : Fin.last k ∉ t)
    (h : tailFinset s = tailFinset t) : s = t := by
  apply Finset.ext
  intro i
  by_cases hil : i = Fin.last k
  · subst i
    exact iff_of_false hs ht
  · have hmem_s : i.castPred hil ∈ tailFinset s ↔ i ∈ s := by
      simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.castSucc_castPred]
    have hmem_t : i.castPred hil ∈ tailFinset t ↔ i ∈ t := by
      simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.castSucc_castPred]
    exact hmem_s.symm.trans ((Finset.ext_iff.mp h (i.castPred hil)).trans hmem_t)

theorem dissociated_append_of_not_difference {V : Type*} [AddCommGroup V] {k : ℕ}
    (w : Fin k → V)
    (hw : HasDistinctSubsetSums w)
    (y : V)
    (hy : ∀ s t : Finset (Fin k),
      y ≠ (∑ i ∈ s, w i) - ∑ i ∈ t, w i) :
    HasDistinctSubsetSums (Fin.lastCases y w) := by
  classical
  let f : Fin (k + 1) → V := Fin.lastCases y w
  intro s t hst
  change (∑ i ∈ s, f i) = ∑ i ∈ t, f i at hst
  by_cases hs : Fin.last k ∈ s
  · by_cases ht : Fin.last k ∈ t
    · let s' : Finset (Fin (k + 1)) := s.erase (Fin.last k)
      let t' : Finset (Fin (k + 1)) := t.erase (Fin.last k)
      have hsne : Fin.last k ∉ s' := by simp [s']
      have htne : Fin.last k ∉ t' := by simp [t']
      have hsume := Finset.sum_erase_add s f hs
      have htume := Finset.sum_erase_add t f ht
      have hss : (∑ i ∈ s', f i) = ∑ i ∈ t', f i := by
        apply add_right_cancel (b := f (Fin.last k))
        calc
          (∑ i ∈ s', f i) + f (Fin.last k) = ∑ i ∈ s, f i := by
            simpa [s'] using hsume
          _ = ∑ i ∈ t, f i := hst
          _ = (∑ i ∈ t', f i) + f (Fin.last k) := by
            simpa [t'] using htume.symm
      have htail := hss
      rw [sum_tail_lastCases w y s' hsne,
        sum_tail_lastCases w y t' htne] at htail
      have htail_eq : tailFinset s' = tailFinset t' := by
        apply hw
        exact htail
      have hst' : s' = t' := tailFinset_injective hsne htne htail_eq
      apply Finset.ext
      intro i
      by_cases hil : i = Fin.last k
      · subst i
        exact iff_of_true hs ht
      · have hi_s : i ∈ s' ↔ i ∈ s := by
          constructor
          · intro hi
            exact (Finset.mem_erase.mp hi).2
          · intro hi
            exact Finset.mem_erase.mpr ⟨hil, hi⟩
        have hi_t : i ∈ t' ↔ i ∈ t := by
          constructor
          · intro hi
            exact (Finset.mem_erase.mp hi).2
          · intro hi
            exact Finset.mem_erase.mpr ⟨hil, hi⟩
        exact hi_s.symm.trans ((Finset.ext_iff.mp hst' i).trans hi_t)
    · let s' : Finset (Fin (k + 1)) := s.erase (Fin.last k)
      have hsne : Fin.last k ∉ s' := by simp [s']
      have hsume := Finset.sum_erase_add s f hs
      have hsum_s : (∑ i ∈ s, f i) = y + ∑ i ∈ s', f i := by
        have hfl : f (Fin.last k) = y := by
          dsimp [f]
          exact Fin.lastCases_last
        calc
          (∑ i ∈ s, f i) = (∑ i ∈ s', f i) + f (Fin.last k) := by
            simpa [s'] using hsume.symm
          _ = y + ∑ i ∈ s', f i := by rw [hfl]; abel
      have htail := hst
      rw [hsum_s, sum_tail_lastCases w y s' hsne,
        sum_tail_lastCases w y t ht] at htail
      have hdiff : y = (∑ i ∈ tailFinset t, w i) -
          ∑ i ∈ tailFinset s', w i := eq_sub_of_add_eq (by
            simpa [add_comm] using htail)
      exact False.elim (hy _ _ hdiff)
  · by_cases ht : Fin.last k ∈ t
    · let t' : Finset (Fin (k + 1)) := t.erase (Fin.last k)
      have htne : Fin.last k ∉ t' := by simp [t']
      have htume := Finset.sum_erase_add t f ht
      have hsum_t : (∑ i ∈ t, f i) = y + ∑ i ∈ t', f i := by
        have hfl : f (Fin.last k) = y := by
          dsimp [f]
          exact Fin.lastCases_last
        calc
          (∑ i ∈ t, f i) = (∑ i ∈ t', f i) + f (Fin.last k) := by
            simpa [t'] using htume.symm
          _ = y + ∑ i ∈ t', f i := by rw [hfl]; abel
      have htail := hst
      rw [hsum_t, sum_tail_lastCases w y s hs,
        sum_tail_lastCases w y t' htne] at htail
      have hdiff : y = (∑ i ∈ tailFinset s, w i) -
          ∑ i ∈ tailFinset t', w i := eq_sub_of_add_eq (by
            simpa [add_comm] using htail.symm)
      exact False.elim (hy _ _ hdiff)
    · rw [sum_tail_lastCases w y s hs,
        sum_tail_lastCases w y t ht] at hst
      exact tailFinset_injective hs ht (hw hst)


/-- A vector separated from two subset sums supplies the extra weight after
subtracting the total of the old family. -/
theorem dissociated_append_of_not_sum {V : Type*} [AddCommGroup V] {k : ℕ}
    (w : Fin k → V) (hw : HasDistinctSubsetSums w) (δ : V)
    (hδ : ∀ s t : Finset (Fin k), δ ≠ (∑ i ∈ s, w i) + ∑ i ∈ t, w i) :
    HasDistinctSubsetSums (Fin.lastCases (δ - ∑ i, w i) w) := by
  classical
  apply dissociated_append_of_not_difference w hw
  intro s t he
  apply hδ s tᶜ
  have hcomp : (∑ i ∈ tᶜ, w i) = (∑ i, w i) - ∑ i ∈ t, w i := by
    apply eq_sub_of_add_eq
    simpa [add_comm] using Finset.sum_add_sum_compl t w
  calc
    δ = (δ - ∑ i, w i) + ∑ i, w i := by abel
    _ = ((∑ i ∈ s, w i) - ∑ i ∈ t, w i) + ∑ i, w i := by rw [he]
    _ = (∑ i ∈ s, w i) + ∑ i ∈ tᶜ, w i := by rw [hcomp]; abel

/-- A dissociated family in any finite-dimensional coefficient space bounds
the coordinate invariant after choosing a basis. -/
theorem dissociated_rank_le_finrank_of_weights
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (w : Fin n → V)
    (hw : HasDistinctSubsetSums w) :
    dissociatedRank K n ≤ (Module.finrank K V : WithTop ℕ) := by
  let B := Module.finBasis K V
  let coord := fun i => B.equivFun (w i)
  apply minimumDimension_le_of_feasible
  refine ⟨coord, ?_⟩
  intro s t hst
  apply hw
  apply B.equivFun.injective
  simpa only [map_sum, coord] using hst

end Fugue

