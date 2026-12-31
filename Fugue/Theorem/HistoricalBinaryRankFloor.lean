import Fugue.Theorem.HistoricalRankOnePrefix

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem historical_three_hub_weight_count :
    Fintype.card {w : Fin 3 → Z5 // PrefixHubWeights 0 w} = 24 := by decide

section BinaryRank

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rank(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

/-- A rank-seven ternary prefix excludes a uniform rank-six floor for actual
operators reaching two labels. -/
theorem historical_rank_seven_ternary_excludes_binary_rank_six
    (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 3)
    (hpp : p * p = p) (hp7 : rank(p) = 7) (low : HistoricalImageRankFloor S 2 6) : False := by
  classical
  let label := historicalPrefixLabel (by decide : (2 + 1) ≤ 9)
  obtain ⟨weight, onto, qualified⟩ := historical_rank_one_prefix_hub_weights S
    (bounded := by decide) (by decide : 0 < 2) hgen p hp hpp hp7 low
  let semantic (a : NineTernarySurjections) : Function.End (Fin 9) := label ∘ a.val
  have source (a : NineTernarySurjections) : ∃ x : S.reachableIn p.val.range,
      S.reachedMeaning Function.injective_id x = semantic a := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    change sem p (label (a.val i)) = label (a.val i)
    rw [hp]
    exact ite_eq_left (a.val i).isLt
  let encode (a : NineTernarySurjections) := (source a).choose.val
  have hinj : Function.Injective encode := by
    intro a b h
    have hpoints : (source a).choose = (source b).choose := Subtype.ext h
    have hsem : semantic a = semantic b := (source a).choose_spec.symm.trans
      ((congrArg (S.reachedMeaning Function.injective_id) hpoints).trans (source b).choose_spec)
    apply Subtype.ext
    funext i
    exact (Fin.castLE_injective (by decide : (2 + 1) ≤ 9)) (congrFun hsem i)
  have legal (a : NineTernarySurjections) : PrefixHubWeights 0 (weight (encode a)) := by
    apply qualified (source a).choose
    intro j
    obtain ⟨i, hi⟩ := a.prop j
    exact ⟨i, (congrFun (source a).choose_spec i).trans (congrArg label hi)⟩
  let : Fintype NineTernarySurjections := Fintype.ofFinite _
  have cap := card_le_of_injective_prefix_weights (PrefixHubWeights 0) weight onto encode hinj legal
  rw [historical_three_hub_weight_count, ZMod.card, hp7] at cap
  have lower := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  rw [Nat.card_eq_fintype_card] at lower
  exact (by decide : ¬ 18147 ≤ 24 * 5 ^ (7 - (2 + 1))) (lower.trans cap)

/-- An actual rank-seven ternary prefix forces a binary prefix with rank
four or five. The rank-four endpoint is the remaining lower-rank branch. -/
theorem historical_binary_prefix_rank_four_or_five_of_rank_seven
    (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 3)
    (hpp : p * p = p) (hp7 : rank(p) = 7) :
    ∃ q : S.transitionMonoid, sem q = prefixRetraction (by decide) 2 ∧ q * q = q ∧
      4 ≤ rank(q) ∧ rank(q) ≤ 5 := by
  by_contra hnone
  apply historical_rank_seven_ternary_excludes_binary_rank_six S hgen p hp hpp hp7
  intro b labels hlabels
  obtain ⟨q, hq, hqq, hle⟩ := exact_transformation_prefix_below_semantic_embedding
    (k := 2) (by decide) (by decide) hgen S b labels hlabels
  let two : Fin 2 ↪ Fin 9 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  have htwo (i : Fin 2) : two i ∈ Set.range (sem q) := by
    refine ⟨two i, ?_⟩
    rw [show sem q = prefixRetraction (by decide) 2 from hq]
    exact ite_eq_left i.isLt
  have hbound := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S q two htwo
  rw [ZMod.card] at hbound
  have hfour : 4 ≤ rank(q) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 3 < 2 ^ 9).trans hbound)
  have hnot : ¬ rank(q) ≤ 5 := fun h => hnone ⟨q, hq, hqq, hfour, h⟩
  omega

end BinaryRank

end Fugue
