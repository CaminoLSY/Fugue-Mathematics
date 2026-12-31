/-
# HistoricalStarIncidence: linear kernel incidence and selected transfers

The rank-one kernel incidence test is linear algebra. Given compatible
idempotents, the test leads to a rank-one coordinate update, and the finite
group argument produces a nonempty transfer word fixed by the sink erasure.
-/

import Fugue.Theorem.FiniteGroupZeroSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

namespace Fugue

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A product loses rank relative to its right factor precisely when the
left factor's one-dimensional kernel lies in the right factor's range. -/
theorem one_dimensional_kernel_le_range_iff_comp_finrank_lt
    (A B : Module.End K V) (hA : Module.finrank K A.ker = 1) :
    A.ker ≤ B.range ↔ Module.finrank K (A.comp B).range < Module.finrank K B.range := by
  let restricted := A.domRestrict B.range
  have hrange : restricted.range = (A.comp B).range := by
    change (A.domRestrict B.range).range = (A.comp B).range
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have hnullity := restricted.finrank_range_add_finrank_ker
  rw [hrange] at hnullity
  have hdrop : (Module.finrank K (A.comp B).range < Module.finrank K B.range) ↔
      restricted.ker ≠ ⊥ := by
    constructor
    · intro hlt hbot
      have hzero : Module.finrank K restricted.ker = 0 := Submodule.finrank_eq_zero.mpr hbot
      omega
    · intro hne
      have hn : Module.finrank K restricted.ker ≠ 0 := fun hz =>
        hne (Submodule.finrank_eq_zero.mp hz)
      omega
  rw [hdrop]
  constructor
  · intro hinc hbot
    have hAne : A.ker ≠ ⊥ := by
      intro h
      have hzero : Module.finrank K A.ker = 0 := Submodule.finrank_eq_zero.mpr h
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
    let y : B.range := ⟨x, hinc hx⟩
    have hy : y ∈ restricted.ker := by
      rw [LinearMap.mem_ker]
      exact LinearMap.mem_ker.mp hx
    exact hx0 (congrArg Subtype.val (by simpa [hbot] using hy : y = 0))
  · intro hne
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hx : (y : V) ∈ A.ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy)
    have hx0 : (y : V) ≠ 0 := fun h => hy0 (Subtype.ext h)
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hA hx hx0]
    exact (Submodule.span_singleton_le_iff_mem (y : V) B.range).mpr y.property

/-- A rank-one idempotent complement gives a scalar coordinate and a
normalized kernel vector. The scalar vanishes precisely on the range. -/
theorem idempotent_one_dimensional_kernel_coordinate
    (P : Module.End K V) (hP : IsIdempotentElem P) (hker : Module.finrank K P.ker = 1) :
    ∃ φ : V →ₗ[K] K, ∃ u : V,
      u ∈ P.ker ∧ φ u = 1 ∧ φ.ker = P.range ∧ ∀ x, P x = x - φ x • u := by
  let complement : V →ₗ[K] P.ker := (LinearMap.id - P).codRestrict P.ker (by
    intro x
    have hfix := (LinearMap.IsIdempotentElem.mem_range_iff hP).mp (LinearMap.mem_range_self P x)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hfix, sub_self])
  let e : P.ker ≃ₗ[K] K := LinearEquiv.ofFinrankEq P.ker K (by rw [hker, Module.finrank_self])
  let u : P.ker := e.symm 1
  let φ : V →ₗ[K] K := e.toLinearMap.comp complement
  refine ⟨φ, u, u.property, ?_, ?_, ?_⟩
  · have hu : complement u = u := by
      apply Subtype.ext
      change (u : V) - P u = u
      rw [LinearMap.mem_ker.mp u.property, sub_zero]
    change e (complement u) = 1
    rw [hu]
    exact e.apply_symm_apply 1
  · ext x
    rw [LinearMap.mem_ker, LinearMap.IsIdempotentElem.mem_range_iff hP]
    change e (complement x) = 0 ↔ P x = x
    constructor
    · intro hz
      have hzero : complement x = 0 := e.injective (hz.trans e.map_zero.symm)
      exact (sub_eq_zero.mp (congrArg Subtype.val hzero)).symm
    · intro hfix
      have hzero : complement x = 0 := by
        apply Subtype.ext
        change x - P x = 0
        rw [hfix, sub_self]
      rw [hzero, map_zero]
  · intro x
    have hscale : complement x = φ x • u := by
      apply e.injective
      rw [map_smul]
      change φ x = φ x * e (e.symm 1)
      rw [e.apply_symm_apply, mul_one]
    have hdiff : x - P x = φ x • (u : V) := congrArg Subtype.val hscale
    calc
      P x = x - (x - P x) := (sub_sub_cancel x (P x)).symm
      _ = x - φ x • (u : V) := by rw [hdiff]

omit [FiniteDimensional K V] in
/-- Equal-range idempotents share the same source covector. Their kernel
vectors differ by applying the new complement to the old kernel vector. -/
theorem same_range_idempotent_coordinate
    (P Q : Module.End K V) (hQ : IsIdempotentElem Q) (hRange : Q.range = P.range)
    (φ : V →ₗ[K] K) (u : V) (hP : ∀ x, P x = x - φ x • u) :
    u - Q u ∈ Q.ker ∧ ∀ x, Q x = x - φ x • (u - Q u) := by
  have hfix (x : V) : Q (P x) = P x := (LinearMap.IsIdempotentElem.mem_range_iff hQ).mp
    (hRange.symm ▸ LinearMap.mem_range_self P x)
  have hu : Q (Q u) = Q u :=
    (LinearMap.IsIdempotentElem.mem_range_iff hQ).mp (LinearMap.mem_range_self Q u)
  refine ⟨by rw [LinearMap.mem_ker, map_sub, hu, sub_self], ?_⟩
  intro x
  have hsplit : x = P x + φ x • u := by rw [hP, sub_add_cancel]
  calc
    Q x = Q (P x + φ x • u) := congrArg Q hsplit
    _ = P x + φ x • Q u := by rw [map_add, map_smul, hfix]
    _ = x - φ x • (u - Q u) := by
      rw [hP, smul_sub]
      abel

/-- Pairwise kernel-to-range incidence and equal source ranges suffice for
the star aggregation obstruction. A nonempty selected transfer word ends at
a state fixed by the sink erasure. -/
theorem rank_one_star_exists_sink_fixed_word
    [Fintype K] {m : ℕ} (hcard : Fintype.card K ≤ m) (sink : Fin m)
    (erase transfer : Fin m → Module.End K V)
    (herase : ∀ j, IsIdempotentElem (erase j))
    (heraseDim : ∀ j, Module.finrank K (erase j).ker = 1)
    (heraseInc : ∀ j k, k ≠ j → (erase j).ker ≤ (erase k).range)
    (htransfer : ∀ j, j ≠ sink → IsIdempotentElem (transfer j))
    (hsource : ∀ j, j ≠ sink → (transfer j).range = (erase j).range)
    (htransferInc : ∀ j k, j ≠ sink → k ≠ j → k ≠ sink →
      (transfer j).ker ≤ (erase k).range)
    (x : V) :
    ∃ selected : Finset (Fin m), selected.Nonempty ∧
      erase sink (starSelectedTransfer sink (erase sink) (fun j y => transfer j y) selected x) =
        starSelectedTransfer sink (erase sink) (fun j y => transfer j y) selected x := by
  choose φ u hu _hunit hker heraseApply using fun j : Fin m =>
    idempotent_one_dimensional_kernel_coordinate (erase j) (herase j) (heraseDim j)
  have vanishes (j : Fin m) {y : V} (hy : y ∈ (erase j).range) : φ j y = 0 :=
    LinearMap.mem_ker.mp ((hker j).symm ▸ hy)
  let d (j : Fin m) := u j - transfer j (u j)
  have transferFormula (j : Fin m) (hj : j ≠ sink) :
      d j ∈ (transfer j).ker ∧ ∀ y, transfer j y = y - φ j y • d j :=
    same_range_idempotent_coordinate (erase j) (transfer j) (htransfer j hj) (hsource j hj)
      (φ j) (u j) (heraseApply j)
  obtain ⟨selected, hnonempty, hz⟩ := finite_star_transfer_exists_zero_coordinate hcard sink
    (fun j y => φ j y) (fun j a => -(a * φ sink (d j))) (erase sink)
    (fun j y => transfer j y)
    (fun y => vanishes sink (LinearMap.mem_range_self (erase sink) y))
    (by
      intro j hj y
      rw [heraseApply sink, map_sub, map_smul, vanishes j (heraseInc sink j hj (hu sink)),
        smul_zero, sub_zero])
    (by
      intro j hj y
      rw [(transferFormula j hj).2, map_sub, map_smul, smul_eq_mul, sub_eq_add_neg])
    (by
      intro j k hj hkj hksink y
      rw [(transferFormula j hj).2, map_sub, map_smul,
        vanishes k (htransferInc j k hj hkj hksink (transferFormula j hj).1),
        smul_zero, sub_zero]) x
  refine ⟨selected, hnonempty, ?_⟩
  apply (LinearMap.IsIdempotentElem.mem_range_iff (herase sink)).mp
  rw [← hker sink, LinearMap.mem_ker]
  exact hz

section StarSemantics

variable {I X : Type*} [DecidableEq I]

private theorem foldl_transfer_routes_leaf
    (sink : I) (transfer : I → X → X) (reachable : X → Prop) (label : X → Option I)
    (hclosed : ∀ j, j ≠ sink → ∀ y, reachable y → reachable (transfer j y))
    (hlabel : ∀ j, j ≠ sink → ∀ y, reachable y →
      label (transfer j y) = if label y = some j then some sink else label y)
    (order : List I) (hnot : sink ∉ order) (x : X) (hx : reachable x)
    (source : I) (hsource : source = sink ∨ source ∈ order) (hstart : label x = some source) :
    reachable (order.foldl (fun y j => transfer j y) x) ∧
      label (order.foldl (fun y j => transfer j y) x) = some sink := by
  induction order generalizing x source with
  | nil =>
    have hs : source = sink := by simpa using hsource
    exact ⟨hx, hstart.trans (congrArg some hs)⟩
  | cons j rest ih =>
    have hj : j ≠ sink := fun h => hnot (List.mem_cons.mpr (Or.inl h.symm))
    have hrest : sink ∉ rest := fun h => hnot (List.mem_cons.mpr (Or.inr h))
    have hnext := hclosed j hj x hx
    change reachable (rest.foldl _ (transfer j x)) ∧
      label (rest.foldl _ (transfer j x)) = some sink
    by_cases h : source = j
    · apply ih hrest (transfer j x) hnext sink (Or.inl rfl)
      simp [hlabel j hj x hx, hstart, h]
    · have hs : source = sink ∨ source ∈ rest := hsource.imp id fun hs =>
        (List.mem_cons.mp hs).resolve_left h
      apply ih hrest (transfer j x) hnext source hs
      simp [hlabel j hj x hx, hstart, h]

/-- A leaf in the nonempty selection supplies a sink label after the selected
word. This uses the label rules only at states in the reachable set. -/
theorem starSelectedTransfer_routes_included_leaf
    (sink : I) (eraseSink : X → X) (transfer : I → X → X)
    (reachable : X → Prop) (label : X → Option I)
    (heraseClosed : ∀ y, reachable y → reachable (eraseSink y))
    (htransferClosed : ∀ j, j ≠ sink → ∀ y, reachable y → reachable (transfer j y))
    (heraseLabel : ∀ y, reachable y →
      label (eraseSink y) = if label y = some sink then none else label y)
    (htransferLabel : ∀ j, j ≠ sink → ∀ y, reachable y →
      label (transfer j y) = if label y = some j then some sink else label y)
    (selected : Finset I) (source : I) (hsource : source ∈ selected)
    (x : X) (hx : reachable x) (hlabel : label x = some source) :
    reachable (starSelectedTransfer sink eraseSink transfer selected x) ∧
      label (starSelectedTransfer sink eraseSink transfer selected x) = some sink := by
  let start := if sink ∈ selected then x else eraseSink x
  have hstart : reachable start ∧ label start = some source := by
    by_cases hs : sink ∈ selected
    · simp [start, hs, hx, hlabel]
    · have hne : source ≠ sink := fun h => hs (h ▸ hsource)
      simp [start, hs, heraseClosed x hx, heraseLabel x hx, hlabel, hne]
  have hroute : source = sink ∨ source ∈ (selected.erase sink).toList := by
    by_cases hs : source = sink
    · exact Or.inl hs
    · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hs, hsource⟩))
  exact foldl_transfer_routes_leaf sink transfer reachable label htransferClosed htransferLabel
    _ (by simp) start hstart.1 source hroute hstart.2

end StarSemantics

/-- The incidence-based fixed word is incompatible with the leaf semantics of
the same erasures and transfers on reachable states. -/
theorem no_finite_rank_one_star_with_leaf_semantics
    [Fintype K] {m : ℕ} (hcard : Fintype.card K ≤ m) (sink : Fin m)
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
    (x : V) (hx : reachable x) (honto : ∀ j, ∃ t, label x t = some j) : False := by
  obtain ⟨selected, ⟨source, hselected⟩, hfixed⟩ := rank_one_star_exists_sink_fixed_word
    hcard sink erase transfer herase heraseDim heraseInc htransfer hsource htransferInc x
  obtain ⟨t, ht⟩ := honto source
  let y := starSelectedTransfer sink (erase sink) (fun j v => transfer j v) selected x
  have hy : reachable y ∧ label y t = some sink := starSelectedTransfer_routes_included_leaf
    sink (erase sink) (fun j v => transfer j v) reachable (fun v => label v t)
    heraseClosed htransferClosed (fun v hv => heraseLabel v hv t)
    (fun j hj v hv => htransferLabel j hj v hv t) selected source hselected x hx ht
  have hfix : erase sink y = y := hfixed
  have hafter := heraseLabel y hy.1 t
  rw [hfix, hy.2] at hafter
  simp at hafter

end Fugue
