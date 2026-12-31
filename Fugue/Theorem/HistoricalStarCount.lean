/-
# HistoricalStarCount: counting rank-one star states

The finite certificates count the allowed coordinate tuples and a small
family of query semantics that reaches every leaf.
-/

import Fugue.Theorem.HistoricalStarIncidence
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Equiv.Fin.Basic

namespace Fugue

/-- A weight vector has no zero sum on any nonempty selection. -/
def StarNonzeroSubsets {K : Type*} [AddCommMonoid K] {m : ℕ} (w : Fin m → K) : Prop :=
  ∀ selected : Finset (Fin m), selected.Nonempty → ∑ j ∈ selected, w j ≠ 0

instance {K : Type*} [AddCommMonoid K] [DecidableEq K] {m : ℕ} (w : Fin m → K) :
    Decidable (StarNonzeroSubsets w) :=
  inferInstanceAs (Decidable (∀ selected : Finset (Fin m),
    selected.Nonempty → ∑ j ∈ selected, w j ≠ 0))

/-- Every selected label occurs among a specified block of inputs. -/
abbrev HistoricalLeafBlock (inputs m : ℕ) :=
  {f : Fin inputs → Fin (m + 1) // ∀ j : Fin m, ∃ i, f i = j.succ}

/-- The four-input block used in the initial small-corner certificates. -/
abbrev HistoricalLeafPrefix (m : ℕ) := HistoricalLeafBlock 4 m

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem historical_three_leaf_weight_count :
    Fintype.card {w : Fin 3 → ZMod 5 // StarNonzeroSubsets w} = 16 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem historical_four_leaf_weight_count :
    Fintype.card {w : Fin 4 → ZMod 5 // StarNonzeroSubsets w} = 4 := by decide

theorem historical_three_leaf_prefix_count : Fintype.card (HistoricalLeafPrefix 3) = 60 := by decide

theorem historical_four_leaf_prefix_count : Fintype.card (HistoricalLeafPrefix 4) = 24 := by decide

private abbrev ThreeInputBlock := Fin 3 → Fin 5

private def coveredLeaves (f : ThreeInputBlock) : Finset (Fin 4) :=
  Finset.univ.filter fun j => ∃ i, f i = j.succ

private abbrev SixInputParts :=
  Σ s : Finset (Fin 4), {f : ThreeInputBlock // coveredLeaves f = s} ×
    {g : ThreeInputBlock // ∀ j, j ∉ s → ∃ i, g i = j.succ}

private def joinCoveringBlocks (part : SixInputParts) : HistoricalLeafBlock 6 4 := by
  let join : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  refine ⟨fun i => (join.symm i).elim part.2.1.val part.2.2.val, ?_⟩
  intro j
  by_cases h : j ∈ part.1
  · rw [← part.2.1.prop, coveredLeaves, Finset.mem_filter] at h
    obtain ⟨i, hi⟩ := h.2
    exact ⟨join (Sum.inl i), by simpa only [join.symm_apply_apply, Sum.elim_inl] using hi⟩
  · obtain ⟨i, hi⟩ := part.2.2.prop j h
    exact ⟨join (Sum.inr i), by simpa only [join.symm_apply_apply, Sum.elim_inr] using hi⟩

private theorem joinCoveringBlocks_injective : Function.Injective joinCoveringBlocks := by
  rintro ⟨s, l, r⟩ ⟨t, l', r'⟩ h
  let join : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hf : (joinCoveringBlocks ⟨s, l, r⟩).val = (joinCoveringBlocks ⟨t, l', r'⟩).val :=
    congrArg Subtype.val h
  have hl : l.val = l'.val := by
    funext i
    simpa only [joinCoveringBlocks, join, Equiv.symm_apply_apply, Sum.elim_inl] using
      congrFun hf (join (Sum.inl i))
  have hr : r.val = r'.val := by
    funext i
    simpa only [joinCoveringBlocks, join, Equiv.symm_apply_apply, Sum.elim_inr] using
      congrFun hf (join (Sum.inr i))
  have hmask : s = t := l.prop.symm.trans ((congrArg coveredLeaves hl).trans l'.prop)
  subst t
  have hleft : l = l' := Subtype.ext hl
  have hright : r = r' := Subtype.ext hr
  subst l'
  subst r'
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private theorem sixInputParts_count : Fintype.card SixInputParts = 3360 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod]
  decide

/-- At least 3360 six-position blocks use all four designated leaves.
The calculation is split into two three-position blocks by their coverage. -/
theorem historical_six_input_four_leaf_count :
    3360 ≤ Fintype.card (HistoricalLeafBlock 6 4) := by
  have hb := Fintype.card_le_of_injective joinCoveringBlocks joinCoveringBlocks_injective
  rwa [sixInputParts_count] at hb

section WeightCoordinates

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

                                                                             
                                                                            
theorem rank_one_star_weight_coordinates {m : ℕ} (sink : Fin m)
    (erase transfer : Fin m → Module.End K V)
    (herase : ∀ j, IsIdempotentElem (erase j))
    (heraseDim : ∀ j, Module.finrank K (erase j).ker = 1)
    (heraseInc : ∀ j k, k ≠ j → (erase j).ker ≤ (erase k).range)
    (htransfer : ∀ j, j ≠ sink → IsIdempotentElem (transfer j))
    (hsource : ∀ j, j ≠ sink → (transfer j).range = (erase j).range)
    (htransferInc : ∀ j k, j ≠ sink → k ≠ j → k ≠ sink →
      (transfer j).ker ≤ (erase k).range)
    {T : Type*} (reachable : V → Prop) (label : V → T → Option (Fin m))
    (heraseClosed : ∀ y, reachable y → reachable (erase sink y))
    (htransferClosed : ∀ j, j ≠ sink → ∀ y, reachable y → reachable (transfer j y))
    (heraseLabel : ∀ y, reachable y → ∀ t,
      label (erase sink y) t = if label y t = some sink then none else label y t)
    (htransferLabel : ∀ j, j ≠ sink → ∀ y, reachable y → ∀ t,
      label (transfer j y) t = if label y t = some j then some sink else label y t)
    (x : V) (hx : reachable x) (honto : ∀ j, ∃ t, label x t = some j) :
    ∃ w : V →ₗ[K] (Fin m → K), Function.Surjective w ∧
      ∀ y, reachable y → (∀ j, ∃ t, label y t = some j) → StarNonzeroSubsets (w y) := by
  classical
  choose φ u hu hunit hker heraseApply using fun j : Fin m =>
    idempotent_one_dimensional_kernel_coordinate (erase j) (herase j) (heraseDim j)
  have vanishes (j : Fin m) {y : V} (hy : y ∈ (erase j).range) : φ j y = 0 :=
    LinearMap.mem_ker.mp ((hker j).symm ▸ hy)
  let d (j : Fin m) := u j - transfer j (u j)
  have transferFormula (j : Fin m) (hj : j ≠ sink) :
      d j ∈ (transfer j).ker ∧ ∀ y, transfer j y = y - φ j y • d j :=
    same_range_idempotent_coordinate (erase j) (transfer j) (htransfer j hj) (hsource j hj)
      (φ j) (u j) (heraseApply j)
  let α (j : Fin m) : K := if j = sink then 1 else -φ sink (d j)
  let w : V →ₗ[K] (Fin m → K) := LinearMap.pi fun j => α j • φ j
  have wApply (y : V) (j : Fin m) : w y j = α j * φ j y := rfl
  have hgood (y : V) (hy : reachable y) (hlabels : ∀ j, ∃ t, label y t = some j) :
      StarNonzeroSubsets (w y) := by
    intro selected hnonempty hz
    let z := starSelectedTransfer sink (erase sink) (fun j v => transfer j v) selected y
    have hsum := starSelectedTransfer_sink_coordinate sink
      (fun j v => φ j v) (fun j a => -(a * φ sink (d j))) (erase sink)
      (fun j v => transfer j v)
      (fun v => vanishes sink (LinearMap.mem_range_self (erase sink) v))
      (by
        intro j hj v
        rw [heraseApply sink, map_sub, map_smul, vanishes j (heraseInc sink j hj (hu sink)),
          smul_zero, sub_zero])
      (by
        intro j hj v
        rw [(transferFormula j hj).2, map_sub, map_smul, smul_eq_mul, sub_eq_add_neg])
      (by
        intro j k hj hkj hksink v
        rw [(transferFormula j hj).2, map_sub, map_smul,
          vanishes k (htransferInc j k hj hkj hksink (transferFormula j hj).1),
          smul_zero, sub_zero]) selected y
    have hsumEq : (∑ j ∈ selected, if j = sink then φ sink y else -(φ j y * φ sink (d j))) =
        ∑ j ∈ selected, w y j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = sink
      · subst j
        simp [wApply, α]
      · simp [wApply, α, hj, mul_comm]
    have hz0 : φ sink z = 0 := hsum.trans (hsumEq.trans hz)
    have hzRange : z ∈ (erase sink).range := by
      rw [← hker sink, LinearMap.mem_ker]
      exact hz0
    have hfix : erase sink z = z := (LinearMap.IsIdempotentElem.mem_range_iff (herase sink)).mp hzRange
    obtain ⟨j, hj⟩ := hnonempty
    obtain ⟨t, ht⟩ := hlabels j
    have hret := starSelectedTransfer_routes_included_leaf sink (erase sink)
      (fun j v => transfer j v) reachable (fun v => label v t) heraseClosed htransferClosed
      (fun v hv => heraseLabel v hv t) (fun j hj v hv => htransferLabel j hj v hv t)
      selected j hj y hy ht
    change reachable z ∧ label z t = some sink at hret
    have hafter := heraseLabel z hret.1 t
    rw [hfix, hret.2] at hafter
    simp at hafter
  have hα (j : Fin m) : α j ≠ 0 := by
    intro hz
    have hs := hgood x hx honto {j} (Finset.singleton_nonempty j)
    simp [wApply, hz] at hs
  refine ⟨w, ?_, hgood⟩
  intro target
  let y : V := ∑ j : Fin m, ((α j)⁻¹ * target j) • u j
  refine ⟨y, funext fun i => ?_⟩
  have hcalc : φ i y = (α i)⁻¹ * target i := by
    dsimp only [y]
    rw [map_sum, Finset.sum_eq_single i]
    · simp [hunit]
    · intro j _ hji
      rw [map_smul, vanishes i (heraseInc j i hji.symm (hu j)), smul_zero]
    · simp
  rw [wApply, hcalc, ← mul_assoc, mul_inv_cancel₀ (hα i), one_mul]

/-- Weight coordinates split off their kernel. Every allowed tuple counts at
most one full kernel fiber in an injectively encoded finite set. -/
theorem card_le_of_injective_star_weights [Fintype K] [DecidableEq K] [Finite V]
    {X : Type*} [Fintype X] {m : ℕ} (w : V →ₗ[K] (Fin m → K))
    (hw : Function.Surjective w) (encode : X → V) (hinj : Function.Injective encode)
    (hgood : ∀ x, StarNonzeroSubsets (w (encode x))) :
    Fintype.card X ≤ Fintype.card {z : Fin m → K // StarNonzeroSubsets z} *
      Fintype.card K ^ (Module.finrank K V - m) := by
  classical
  let preimage := Function.surjInv hw
  let pack (x : X) : {z : Fin m → K // StarNonzeroSubsets z} × w.ker :=
    ⟨⟨w (encode x), hgood x⟩, ⟨encode x - preimage (w (encode x)), by
      rw [LinearMap.mem_ker, map_sub, Function.surjInv_eq hw, sub_self]⟩⟩
  have hp : Function.Injective pack := by
    intro x y h
    have hweight : w (encode x) = w (encode y) :=
      congrArg (fun v => v.1.val) h
    have hdiff : encode x - preimage (w (encode x)) = encode y - preimage (w (encode y)) :=
      congrArg (fun v => v.2.val) h
    rw [hweight] at hdiff
    exact hinj (sub_left_injective hdiff)
  have hrange := w.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hw, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrange
  have hker : Module.finrank K w.ker = Module.finrank K V - m := by omega
  let : Fintype w.ker := Fintype.ofFinite _
  calc
    Fintype.card X ≤ Fintype.card ({z : Fin m → K // StarNonzeroSubsets z} × w.ker) :=
      Fintype.card_le_of_injective pack hp
    _ = _ := by rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := K) (V := w.ker), hker]

end WeightCoordinates

end Fugue
