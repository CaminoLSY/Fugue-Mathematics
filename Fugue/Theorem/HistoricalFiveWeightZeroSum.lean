import Fugue.Theorem.HistoricalUpperForbiddenCorners
import Fugue.Theorem.FiniteGroupZeroSum

namespace Fugue
local notation "Z5" => ZMod 5

/-- No zero-sum-free five-tuple of weights over Z5 exists: six prefix sums
collide in a five-element group. This is the arithmetic content of excluding
the two-dimensional forbidden branch at a six-label corner. -/
theorem historical_five_zero_sum_free_weight_count :
    Fintype.card {w : Fin 5 → Z5 // HistoricalZeroSumFreeWeights w} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨leaves, hnon, hsum⟩ :=
    finite_addCommGroup_exists_nonempty_zero_sum w (by simp [ZMod.card])
  exact hw leaves hnon hsum

end Fugue
