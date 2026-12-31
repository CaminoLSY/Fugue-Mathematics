/-
# FiniteGroupZeroSum: finite prefix sums and the star aggregation obstruction

A list at least as long as a finite additive group admits a nonempty
contiguous zero sum. For indexed weights in an additive commutative group,
the same argument gives a nonempty subset of leaf indices. In particular, the
five weights in the six-point star argument cannot have all nonempty subset
sums nonzero.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

namespace Fugue

/-- A list of length at least the group order has a nonempty contiguous zero
sum. The endpoints are half-open and belong to the list's boundary positions. -/
theorem finite_addGroup_exists_zero_sum_interval
    {G : Type*} [AddGroup G] [Fintype G] (xs : List G)
    (hcard : Fintype.card G ≤ xs.length) :
    ∃ i j : ℕ, i < j ∧ j ≤ xs.length ∧ ((xs.drop i).take (j - i)).sum = 0 := by
  let partialSum : Fin (xs.length + 1) → G := fun i => (xs.take i.val).sum
  have hsize : Fintype.card G < Fintype.card (Fin (xs.length + 1)) := by
    simpa using Nat.lt_succ_of_le hcard
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt partialSum hsize
  have interval {i j : Fin (xs.length + 1)} (hij : i.val < j.val)
      (hp : partialSum i = partialSum j) :
      i.val < j.val ∧ j.val ≤ xs.length ∧ ((xs.drop i.val).take (j.val - i.val)).sum = 0 := by
    have hsplit : xs.take i.val ++ (xs.drop i.val).take (j.val - i.val) = xs.take j.val := by
      rw [← List.take_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
    have hsum := congrArg List.sum hsplit
    rw [List.sum_append] at hsum
    change partialSum i + ((xs.drop i.val).take (j.val - i.val)).sum = partialSum j at hsum
    have hcancel : partialSum i + ((xs.drop i.val).take (j.val - i.val)).sum = partialSum i + 0 := by
      simpa only [add_zero, hp] using hsum
    exact ⟨hij, Nat.le_of_lt_succ j.isLt, add_left_cancel hcancel⟩
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a.val, b.val, interval h heq⟩
  · exact ⟨b.val, a.val, interval h heq.symm⟩

/-- Indexed weights in a finite additive commutative group have a nonempty
zero-sum subset once the number of indices reaches the group order. -/
theorem finite_addCommGroup_exists_nonempty_zero_sum
    {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}
    (w : Fin m → G) (hcard : Fintype.card G ≤ m) :
    ∃ leaves : Finset (Fin m), leaves.Nonempty ∧ ∑ i ∈ leaves, w i = 0 := by
  let before (i : Fin (m + 1)) : Finset (Fin m) := Finset.univ.filter fun k => k.val < i.val
  let partialSum (i : Fin (m + 1)) : G := ∑ k ∈ before i, w k
  have hsize : Fintype.card G < Fintype.card (Fin (m + 1)) := by
    simpa using Nat.lt_succ_of_le hcard
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt partialSum hsize
  have interval {i j : Fin (m + 1)} (hij : i.val < j.val) (hp : partialSum i = partialSum j) :
      ∃ leaves : Finset (Fin m), leaves.Nonempty ∧ ∑ k ∈ leaves, w k = 0 := by
    have hsub : before i ⊆ before j := by
      intro k hk
      have hki : k.val < i.val := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki.trans hij⟩
    have him : i.val < m := hij.trans_le (Nat.le_of_lt_succ j.isLt)
    let k : Fin m := ⟨i.val, him⟩
    have hne : (before j \ before i).Nonempty := by
      refine ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hij⟩, ?_⟩⟩
      exact fun hk => (Nat.lt_irrefl i.val) (Finset.mem_filter.mp hk).2
    have hsum : (∑ k ∈ before j \ before i, w k) + partialSum i = partialSum j :=
      Finset.sum_sdiff hsub
    have hcancel : (∑ k ∈ before j \ before i, w k) + partialSum i = 0 + partialSum i := by
      simpa only [zero_add, hp] using hsum
    exact ⟨before j \ before i, hne, add_right_cancel hcancel⟩
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact interval h heq
  · exact interval h heq.symm

/-- The subset-sum contradiction used by the five-leaf historical star. -/
theorem five_star_leaf_zero_sum (w : Fin 5 → ZMod 5) :
    ∃ leaves : Finset (Fin 5), leaves.Nonempty ∧ ∑ i ∈ leaves, w i = 0 :=
  finite_addCommGroup_exists_nonempty_zero_sum w (by simp [ZMod.card])

section StarTransfer

variable {I X G : Type*} [AddCommGroup G]

private theorem foldl_sink_coordinate
    (sink : I) (read : I → X → G) (gain : I → G → G) (transfer : I → X → X)
    (hsink : ∀ j, j ≠ sink → ∀ x,
      read sink (transfer j x) = read sink x + gain j (read j x))
    (hother : ∀ j k, j ≠ sink → k ≠ j → k ≠ sink → ∀ x, read k (transfer j x) = read k x)
    (order : List I) (hnodup : order.Nodup) (hnot : sink ∉ order) (x : X) :
    read sink (order.foldl (fun state j => transfer j state) x) =
      read sink x + (order.map fun j => gain j (read j x)).sum := by
  induction order generalizing x with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨hjrest, hrest⟩ := List.nodup_cons.mp hnodup
    have hj : j ≠ sink := fun h => hnot (List.mem_cons.mpr (Or.inl h.symm))
    have hnotRest : sink ∉ rest := fun h => hnot (List.mem_cons.mpr (Or.inr h))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih hrest hnotRest, hsink j hj]
    have hmap : (rest.map fun k => gain k (read k (transfer j x))) =
        rest.map (fun k => gain k (read k x)) := by
      apply List.map_congr_left
      intro k hk
      have hkj : k ≠ j := fun h => hjrest (h ▸ hk)
      have hksink : k ≠ sink := fun h => hnotRest (h ▸ hk)
      rw [hother j k hj hkj hksink]
    rw [hmap, add_assoc]

variable [DecidableEq I]

/-- Apply the sink erasure when the sink is not selected, then transfer each
other selected coordinate once. No order independence of the states is assumed. -/
noncomputable def starSelectedTransfer
    (sink : I) (eraseSink : X → X) (transfer : I → X → X)
    (selected : Finset I) (x : X) : X :=
  (selected.erase sink).toList.foldl (fun state j => transfer j state)
    (if sink ∈ selected then x else eraseSink x)

/-- Independently of changes to any unobserved part of the state, the sink
coordinate after selected transfers is the corresponding subset sum. -/
theorem starSelectedTransfer_sink_coordinate
    (sink : I) (read : I → X → G) (gain : I → G → G)
    (eraseSink : X → X) (transfer : I → X → X)
    (herase : ∀ x, read sink (eraseSink x) = 0)
    (heraseOther : ∀ j, j ≠ sink → ∀ x, read j (eraseSink x) = read j x)
    (hsink : ∀ j, j ≠ sink → ∀ x,
      read sink (transfer j x) = read sink x + gain j (read j x))
    (hother : ∀ j k, j ≠ sink → k ≠ j → k ≠ sink → ∀ x, read k (transfer j x) = read k x)
    (selected : Finset I) (x : X) :
    read sink (starSelectedTransfer sink eraseSink transfer selected x) =
      ∑ j ∈ selected, if j = sink then read sink x else gain j (read j x) := by
  let sources := selected.erase sink
  let start := if sink ∈ selected then x else eraseSink x
  have hnot : sink ∉ sources.toList := by simp [sources]
  have hsum := foldl_sink_coordinate sink read gain transfer hsink hother
    sources.toList sources.nodup_toList hnot start
  change read sink (starSelectedTransfer sink eraseSink transfer selected x) = _ at hsum
  rw [hsum]
  rw [← List.sum_toFinset _ sources.nodup_toList, Finset.toList_toFinset]
  have hsources : (∑ j ∈ sources, gain j (read j start)) =
      ∑ j ∈ sources, if j = sink then read sink x else gain j (read j x) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjsink : j ≠ sink := (Finset.mem_erase.mp hj).1
    by_cases hsel : sink ∈ selected
    · simp [start, hsel, hjsink]
    · simp [start, hsel, hjsink, heraseOther j hjsink]
  rw [hsources]
  by_cases hsel : sink ∈ selected
  · have hsplit := Finset.add_sum_erase selected
      (fun j => if j = sink then read sink x else gain j (read j x)) hsel
    simp only at hsplit
    rw [show start = x by simp [start, hsel]]
    exact hsplit
  · simp [start, hsel, herase, sources]

/-- A complete family of selected-transfer words over a finite group contains
a nonempty selection whose final sink coordinate vanishes. -/
theorem finite_star_transfer_exists_zero_coordinate
    [Fintype G] {m : ℕ} (hcard : Fintype.card G ≤ m)
    (sink : Fin m) (read : Fin m → X → G) (gain : Fin m → G → G)
    (eraseSink : X → X) (transfer : Fin m → X → X)
    (herase : ∀ x, read sink (eraseSink x) = 0)
    (heraseOther : ∀ j, j ≠ sink → ∀ x, read j (eraseSink x) = read j x)
    (hsink : ∀ j, j ≠ sink → ∀ x,
      read sink (transfer j x) = read sink x + gain j (read j x))
    (hother : ∀ j k, j ≠ sink → k ≠ j → k ≠ sink → ∀ x, read k (transfer j x) = read k x)
    (x : X) :
    ∃ selected : Finset (Fin m), selected.Nonempty ∧
      read sink (starSelectedTransfer sink eraseSink transfer selected x) = 0 := by
  obtain ⟨selected, hnonempty, hzero⟩ := finite_addCommGroup_exists_nonempty_zero_sum
    (fun j => if j = sink then read sink x else gain j (read j x)) hcard
  refine ⟨selected, hnonempty, ?_⟩
  rw [starSelectedTransfer_sink_coordinate sink read gain eraseSink transfer
    herase heraseOther hsink hother, hzero]

end StarTransfer

end Fugue
