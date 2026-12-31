import Fugue.Theorem.HistoricalExactCycleOrder
import Fugue.Theorem.HistoricalCyclicWordAbsorption
import Fugue.Theorem.HistoricalActualPairDescent

namespace Fugue

local notation "Z5" => ZMod 5
local instance historicalSameCyclePrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

/-- Choose the rank-five erasures using the very same actual order-three
units that occur in the exchange square and the pair record identity. -/
theorem historical_rank_seven_ternary_cyclic_erasures_with_pair_identities
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7) :
    ∃ d : HistoricalCyclicRankFiveErasures S p,
      d.advance * d.advance = d.reverse ∧
      (∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ
        (((d.first.word * d.reverse * d.first.word) ^ 2).val x) =
          (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x) ∧
      (∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ
        (d.third.word.val (d.advance.val x)) =
          (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x) := by
  obtain ⟨u, v, hu, hv, huL, huR, hvL, hvR, huv, hvu, hu2⟩ :=
    historical_rank_seven_ternary_cycle_lift_exact S hgen p hp hpp hp7
  obtain ⟨d, hadvance, hreverse⟩ :=
    historical_rank_seven_ternary_cyclic_erasures_of_units S hgen p hp hpp hp7
      u v hu hv huL huR hvL hvR huv hvu
  have hOrder : d.advance * d.advance = d.reverse := by
    rw [hadvance, hreverse, hu2]
  have absorption := (historical_cyclic_word_absorption_from_actual_erasures S hgen p hp hpp hp7 d).2
  exact ⟨d, hOrder,
    historical_cyclic_pair_square_identity_of_word_absorption S hgen p hp hpp hp7 d hOrder absorption,
    historical_cyclic_third_after_advance_identity S hgen p hp hpp hp7 d hOrder absorption⟩

end Actual

end Fugue
