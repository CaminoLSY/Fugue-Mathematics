import Fugue.Theorem.HistoricalCyclicKernelSum

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private abbrev ternaryIdentity : Function.End (Fin 9) := prefixRetraction (by decide) 3

/-- A semantic permutation of the ternary prefix has an actual inverse in
the rank-seven corner of the finite transition monoid. -/
theorem historical_rank_seven_ternary_units_lift
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = ternaryIdentity) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (f g : Function.End (Fin 9))
    (fl : ternaryIdentity * f = f) (fr : f * ternaryIdentity = f)
    (fg : f * g = ternaryIdentity) (gl : ternaryIdentity * g = g) :
    ∃ u v : S.transitionMonoid, sem u = f ∧ sem v = g ∧ p * u = u ∧ u * p = u ∧
      p * v = v ∧ v * p = v ∧ u * v = p ∧ v * u = p := by
  obtain ⟨raw, hraw⟩ := S.transitionMeaning_surjective hgen Function.injective_id f
  let u := p * raw * p
  have hu : sem u = f := by
    change sem (p * raw * p) = f
    rw [map_mul, map_mul, hp, hraw, fl, fr]
  have huL : p * u = u := by
    change p * (p * raw * p) = p * raw * p
    rw [← mul_assoc, ← mul_assoc, hpp]
  have huR : u * p = u := by
    change p * raw * p * p = p * raw * p
    rw [mul_assoc, hpp]
  let labels : Fin 3 ↪ Fin 9 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  have hit (i : Fin 3) : labels i ∈ Set.range (sem u) := by
    refine ⟨g (labels i), ?_⟩
    rw [hu]
    exact (congrFun fg (labels i)).trans (ite_eq_left i.isLt)
  have hcount := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S u labels hit
  rw [ZMod.card] at hcount
  have hu7 : 7 ≤ rnk(u) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 6 < 3 ^ 9).trans hcount)
  have hrange : u.val.range ≤ p.val.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨u.val x, congrArg (fun t : S.transitionMonoid => t.val x) huL⟩
  have hr : u.val.range = p.val.range :=
    Submodule.eq_of_le_of_finrank_le hrange (hp7.le.trans hu7)
  obtain ⟨n, hn, hpw⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb
    p.val u.val hr (congrArg Subtype.val huR)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have powP : u ^ (k + 1) = p := Subtype.ext hpw
  let v := u ^ k * p
  have hvR : v * p = v := by
    change (u ^ k * p) * p = u ^ k * p
    rw [mul_assoc, hpp]
  have huv : u * v = p := by
    change u * (u ^ k * p) = p
    rw [← mul_assoc, ← pow_succ', powP, hpp]
  have hvu : v * u = p := by
    change (u ^ k * p) * u = p
    rw [mul_assoc, huL, ← pow_succ, powP]
  have hvL : p * v = v := by
    rw [← hvu, mul_assoc, huv, hvR]
  have hvf : sem v * f = ternaryIdentity := by rw [← hu, ← map_mul, hvu, hp]
  have hvFix : sem v * ternaryIdentity = sem v := by rw [← hp, ← map_mul, hvR]
  have hv : sem v = g := by
    calc
      sem v = sem v * ternaryIdentity := hvFix.symm
      _ = sem v * (f * g) := by rw [fg]
      _ = (sem v * f) * g := by rw [mul_assoc]
      _ = g := by rw [hvf, gl]
  exact ⟨u, v, hu, hv, huL, huR, hvL, hvR, huv, hvu⟩

private theorem rank_le_middle (u x v : S.transitionMonoid) : rnk(u * x * v) ≤ rnk(x) := by
  change Module.finrank Z5 (u.val * x.val * v.val).range ≤ _
  rw [mul_assoc]
  have hr : Module.finrank Z5 (u.val * (x.val * v.val)).range ≤
      Module.finrank Z5 (x.val * v.val).range :=
    Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right (x.val * v.val) u.val)
      (Module.rank_lt_aleph0 _ _)
  exact hr.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range v.val x.val))

/-- Conjugation by both sides of an actual corner inverse preserves
idempotence, both absorption laws, and exact image rank. -/
theorem historical_corner_conjugation_preserves
    (p x u v : S.transitionMonoid) (hxx : x * x = x)
    (px : p * x = x) (xp : x * p = x) (pu : p * u = u) (vp : v * p = v)
    (vu : v * u = p) :
    let y := u * x * v
    y * y = y ∧ p * y = y ∧ y * p = y ∧ rnk(y) = rnk(x) := by
  let y := u * x * v
  have hyy : y * y = y := by
    change (u * x * v) * (u * x * v) = u * x * v
    calc
      (u * x * v) * (u * x * v) = u * (x * (v * u) * x) * v := by simp only [mul_assoc]
      _ = u * x * v := by rw [vu, xp, hxx]
  have hpy : p * y = y := by
    change p * (u * x * v) = u * x * v
    rw [← mul_assoc, ← mul_assoc, pu]
  have hyp : y * p = y := by
    change u * x * v * p = u * x * v
    rw [mul_assoc, vp]
  have undo : v * y * u = x := by
    calc
      v * y * u = (v * u) * x * (v * u) := by simp only [y, mul_assoc]
      _ = x := by rw [vu, px, xp]
  have upper : rnk(y) ≤ rnk(x) := rank_le_middle S u x v
  have lower : rnk(x) ≤ rnk(y) := by rw [← undo]; exact rank_le_middle S v y u
  exact ⟨hyy, hpy, hyp, le_antisymm upper lower⟩

/-- Forward cycling of the labels retained by the ternary prefix. -/
def forwardTernaryCycle : Function.End (Fin 9) := fun i =>
  let j := ternaryIdentity i
  if j = 0 then 1 else if j = 1 then 2 else 0

private def swapFirstTernaryLabels : Function.End (Fin 9) := fun i =>
  let j := ternaryIdentity i
  if j = 0 then 1 else if j = 1 then 0 else 2

/-- A minimum-rank actual erasure with a specified semantic merge. -/
structure HistoricalRankFiveCornerErasure (p : S.transitionMonoid) (source target : Fin 9) where
  word : S.transitionMonoid
  meaning : sem word = ternaryErasure source target
  idempotent : word * word = word
  leftAbsorbed : p * word = word
  rightAbsorbed : word * p = word
  imageRank : rnk(word) = 5

/-- The actual cyclic erasures and unit lifts used by the subsequent pair
and quotient arguments. -/
structure HistoricalCyclicRankFiveErasures (p : S.transitionMonoid) where
  first : HistoricalRankFiveCornerErasure S p 2 1
  second : HistoricalRankFiveCornerErasure S p 0 2
  third : HistoricalRankFiveCornerErasure S p 1 0
  advance : S.transitionMonoid
  reverse : S.transitionMonoid
  advanceMeaning : sem advance = forwardTernaryCycle
  reverseMeaning : sem reverse = inverseTernaryCycle
  advanceLeft : p * advance = advance
  advanceRight : advance * p = advance
  reverseLeft : p * reverse = reverse
  reverseRight : reverse * p = reverse
  advanceReverse : advance * reverse = p
  reverseAdvance : reverse * advance = p
  firstToSecond : advance * first.word * reverse = second.word
  secondToThird : advance * second.word * reverse = third.word
  kernelSum :
    5 ≤ Module.finrank Z5
      ((first.word.val.ker.comap p.val.range.subtype ⊔ second.word.val.ker.comap p.val.range.subtype) ⊔
        third.word.val.ker.comap p.val.range.subtype : Submodule Z5 p.val.range)

set_option maxHeartbeats 1400000 in
/-- Build the three rank-five cyclic erasures using the specified actual
inverse lifts. This preserves the chosen operators in the resulting record. -/
theorem historical_rank_seven_ternary_cyclic_erasures_of_units
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = ternaryIdentity) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (u v : S.transitionMonoid) (hu : sem u = forwardTernaryCycle)
    (hv : sem v = inverseTernaryCycle)
    (huL : p * u = u) (huR : u * p = u) (hvL : p * v = v) (hvR : v * p = v)
    (huv : u * v = p) (hvu : v * u = p) :
    ∃ d : HistoricalCyclicRankFiveErasures S p, d.advance = u ∧ d.reverse = v := by
  obtain ⟨q, hq, hqq, hqL, hqR, hq5⟩ :=
    historical_rank_five_binary_prefix_inside_rank_seven_ternary S hgen p hp hpp hp7
  obtain ⟨swap, si, hs, hi, hsL, _, _, hiR, _, his⟩ :=
    historical_rank_seven_ternary_units_lift S hgen p hp hpp hp7
      swapFirstTernaryLabels swapFirstTernaryLabels
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
  let a := swap * q * si
  have ha : sem a = ternaryErasure 2 1 := by
    change sem (swap * q * si) = _
    rw [map_mul, map_mul, hs, hq, hi]
    funext i
    fin_cases i <;> decide
  obtain ⟨haa, haL, haR, haRank⟩ :=
    historical_corner_conjugation_preserves S p q swap si hqq hqL hqR hsL hiR his
  have ha5 : rnk(a) = 5 := haRank.trans hq5
  let b := u * a * v
  have hb : sem b = ternaryErasure 0 2 := by
    change sem (u * a * v) = _
    rw [map_mul, map_mul, hu, ha, hv]
    funext i
    fin_cases i <;> decide
  obtain ⟨hbb, hbL, hbR, hbRank⟩ :=
    historical_corner_conjugation_preserves S p a u v haa haL haR huL hvR hvu
  have hb5 : rnk(b) = 5 := hbRank.trans ha5
  let c := u * b * v
  have hc : sem c = ternaryErasure 1 0 := by
    change sem (u * b * v) = _
    rw [map_mul, map_mul, hu, hb, hv]
    funext i
    fin_cases i <;> decide
  obtain ⟨hcc, hcL, hcR, hcRank⟩ :=
    historical_corner_conjugation_preserves S p b u v hbb hbL hbR huL hvR hvu
  have hc5 : rnk(c) = 5 := hcRank.trans hb5
  have hsum := historical_cyclic_erasure_kernel_sum_dim_ge_five S hgen p a b c hp hpp ha hb hc
    haa hbb hcc haR hbR hcR hp7 ha5 hb5
  exact ⟨{
    first := ⟨a, ha, haa, haL, haR, ha5⟩
    second := ⟨b, hb, hbb, hbL, hbR, hb5⟩
    third := ⟨c, hc, hcc, hcL, hcR, hc5⟩
    advance := u
    reverse := v
    advanceMeaning := hu
    reverseMeaning := hv
    advanceLeft := huL
    advanceRight := huR
    reverseLeft := hvL
    reverseRight := hvR
    advanceReverse := huv
    reverseAdvance := hvu
    firstToSecond := rfl
    secondToThird := rfl
    kernelSum := hsum }, rfl, rfl⟩

set_option maxHeartbeats 1400000 in
/-- From an actual rank-seven ternary prefix, choose all three required
rank-five erasures as actual conjugates and obtain the five-dimensional
relative kernel-sum lower bound. -/
theorem historical_rank_seven_ternary_select_cyclic_rank_five_erasures
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = ternaryIdentity) (hpp : p * p = p) (hp7 : rnk(p) = 7) :
    Nonempty (HistoricalCyclicRankFiveErasures S p) := by
  obtain ⟨u, v, hu, hv, huL, huR, hvL, hvR, huv, hvu⟩ :=
    historical_rank_seven_ternary_units_lift S hgen p hp hpp hp7
      forwardTernaryCycle inverseTernaryCycle
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
  obtain ⟨d, _, _⟩ := historical_rank_seven_ternary_cyclic_erasures_of_units S hgen p hp hpp hp7
    u v hu hv huL huR hvL hvR huv hvu
  exact ⟨d⟩

end Actual

end Fugue