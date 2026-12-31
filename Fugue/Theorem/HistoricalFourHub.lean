import Fugue.Theorem.HistoricalRankOnePrefix

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem historical_four_hub_weight_count :
    Fintype.card {w : Fin 4 → Z5 // PrefixHubWeights 0 w} = 16 := by decide

abbrev FiveInputFourLabelCovers := {f : Fin 5 → Fin 4 // ∀ j : Fin 4, ∃ i : Fin 5, f i = j}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem historical_five_input_four_label_count :
    Fintype.card FiveInputFourLabelCovers = 240 := by decide

private abbrev WitnessInput := FiveInputFourLabelCovers × (Fin 4 → Fin 4)

/-- Dimension nine and four surjective hub coordinates leave only 50,000
legal states, too few for the 61,440 explicitly indexed full-label semantics. -/
theorem no_nine_dimensional_four_hub_encoding {V : Type*}
    [AddCommGroup V] [Module Z5 V] [FiniteDimensional Z5 V] [Finite V]
    (rank : Module.finrank Z5 V = 9) (weight : V →ₗ[Z5] (Fin 4 → Z5))
    (onto : Function.Surjective weight)
    (encode : WitnessInput → V) (hinj : Function.Injective encode)
    (weights : ∀ x, PrefixHubWeights 0 (weight (encode x))) : False := by
  have cap := card_le_of_injective_prefix_weights (PrefixHubWeights 0) weight onto encode hinj weights
  change Fintype.card (FiveInputFourLabelCovers × (Fin 4 → Fin 4)) ≤ _ at cap
  rw [Fintype.card_prod, historical_five_input_four_label_count, Fintype.card_fun,
    Fintype.card_fin, historical_four_hub_weight_count, ZMod.card, rank] at cap
  exact (by decide : ¬ (240 * 4^4 ≤ 16 * 5^5)) cap

private def fourLabel (j : Fin 4) : Fin 9 := historicalPrefixLabel (by decide) j

/-- An actual nine-dimensional four-label corner supplies the requisite
61,440 distinct source meanings for the hub-coordinate obstruction. -/
theorem stream_rank_nine_no_four_hub_coordinates
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : S.transitionMeaning Function.injective_id p = prefixRetraction (by decide) 4)
    (rank : Module.finrank Z5 p.val.range = 9)
    (weight : p.val.range →ₗ[Z5] (Fin 4 → Z5)) (onto : Function.Surjective weight)
    (qualified : ∀ x : S.reachableIn p.val.range,
      (∀ j : Fin 4, ∃ i : Fin 9, S.reachedMeaning Function.injective_id x i = fourLabel j) →
      PrefixHubWeights 0 (weight x.val)) : False := by
  classical
  let split : Fin 5 ⊕ Fin 4 ≃ Fin 9 := finSumFinEquiv
  let semantics (a : WitnessInput) : Function.End (Fin 9) :=
    fun x => fourLabel ((split.symm x).elim a.1.val a.2)
  have source (a : WitnessInput) : ∃ x : S.reachableIn p.val.range,
      S.reachedMeaning Function.injective_id x = semantics a := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    change S.transitionMeaning Function.injective_id p (semantics a i) = semantics a i
    rw [hp]
    exact ite_eq_left (((split.symm i).elim a.1.val a.2).isLt)
  let encode (a : WitnessInput) := (source a).choose.val
  have hinj : Function.Injective encode := by
    intro a b h
    have hpoints : (source a).choose = (source b).choose := Subtype.ext h
    have hsem : semantics a = semantics b := (source a).choose_spec.symm.trans
      ((congrArg (S.reachedMeaning Function.injective_id) hpoints).trans (source b).choose_spec)
    have injectLabel : Function.Injective fourLabel := Fin.castLE_injective (by decide : 4 ≤ 9)
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply injectLabel
      simpa only [semantics, split.symm_apply_apply, Sum.elim_inl] using
        congrFun hsem (split (Sum.inl i))
    · funext i
      apply injectLabel
      simpa only [semantics, split.symm_apply_apply, Sum.elim_inr] using
        congrFun hsem (split (Sum.inr i))
  apply no_nine_dimensional_four_hub_encoding rank weight onto encode hinj
  intro a
  apply qualified (source a).choose
  intro j
  obtain ⟨i, hi⟩ := a.1.prop j
  refine ⟨split (Sum.inl i), ?_⟩
  rw [(source a).choose_spec]
  simp only [semantics, split.symm_apply_apply, Sum.elim_inl, hi]

end Fugue
