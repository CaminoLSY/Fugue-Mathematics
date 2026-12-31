import Fugue.Theorem.HistoricalFourHub

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rank(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

/-- Under the rank-eight ternary floor, the generic codimension-one
merge theorem forces too few states in the rank-nine four-label corner. -/
theorem historical_four_corner_not_ternary_rank_eight
    (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 4)
    (hpp : p * p = p) (hp9 : rank(p) = 9) (low : HistoricalImageRankFloor S 3 8) : False := by
  obtain ⟨weight, onto, qualified⟩ := historical_rank_one_prefix_hub_weights S
    (bounded := by decide) (by decide : 0 < 3) hgen p hp hpp hp9 low
  exact stream_rank_nine_no_four_hub_coordinates S hgen p hp hp9 weight onto qualified

/-- A rank-nine four-label prefix forces an actual rank-seven three-label
prefix. No prescribed lift or faithful linear action on all vectors is used. -/
theorem historical_rank_seven_prefix_three_of_rank_nine_prefix_four
    (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 4)
    (hpp : p * p = p) (hp9 : rank(p) = 9) :
    ∃ q : S.transitionMonoid, sem q = prefixRetraction (by decide) 3 ∧ q * q = q ∧ rank(q) = 7 := by
  by_contra hnone
  apply historical_four_corner_not_ternary_rank_eight S hgen p hp hpp hp9
  intro b labels hlabels
  obtain ⟨q, hq, hqq, hle⟩ := exact_transformation_prefix_below_semantic_embedding
    (k := 3) (by decide) (by decide) hgen S b labels hlabels
  let three : Fin 3 ↪ Fin 9 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  have hthree (i : Fin 3) : three i ∈ Set.range (sem q) := by
    refine ⟨three i, ?_⟩
    rw [show sem q = prefixRetraction (by decide) 3 from hq]
    exact ite_eq_left i.isLt
  have hbound := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S q three hthree
  rw [ZMod.card] at hbound
  have hseven := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 6 < 3 ^ 9).trans hbound)
  have hneq : rank(q) ≠ 7 := fun h => hnone ⟨q, hq, hqq, h⟩
  omega

end Actual

end Fugue
