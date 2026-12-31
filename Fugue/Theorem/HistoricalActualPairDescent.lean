import Fugue.Theorem.HistoricalActualCyclicLifts

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

set_option maxHeartbeats 950000 in
/-- One cross-kernel containment is enough for the actual exchange square to
act identically on the pair quotient. Right absorption kills the first kernel,
and the rank floor makes the descended quotient map bijective. -/
theorem historical_cyclic_pair_square_identity_of_kernel_stability
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p)
    (hStable : ∀ x ∈ d.second.word.val.ker,
      ((d.first.word * d.reverse * d.first.word) ^ 2).val x ∈
        d.first.word.val.ker ⊔ d.second.word.val.ker) :
    ∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ
      (((d.first.word * d.reverse * d.first.word) ^ 2).val x) =
        (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x := by
  let a := d.first.word
  let b := d.second.word
  let sq := (a * d.reverse * a) ^ 2
  let J := a.val.ker ⊔ b.val.ker
  let : Finite ((Fin D → Z5) ⧸ J) := Finite.of_surjective J.mkQ J.mkQ_surjective
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have ha5 : rnk(a) = 5 := d.first.imageRank
  have haa : a * a = a := d.first.idempotent
  have hsLeft : a * sq = sq := by
    simp only [sq, pow_two, ← mul_assoc, haa]
  have hsRight : sq * a = sq := by
    simp only [sq, pow_two, mul_assoc, haa]
  have hsSem : sem sq = sem a := by
    simp only [sq, map_pow, map_mul, ha, d.reverseMeaning]
    funext i
    fin_cases i <;> decide
  have floor := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  have floorTwo (t : S.transitionMonoid) (x y : Fin 9) (hne : sem t x ≠ sem t y) : 5 ≤ rnk(t) := by
    let input (i : Fin 2) := if i = 0 then x else y
    let labels : Fin 2 ↪ Fin 9 := ⟨fun i => sem t (input i), by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [input]⟩
    exact floor t labels fun i => ⟨input i, rfl⟩
  have hLeft : sq.val.range ≤ a.val.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨sq.val x, congrArg (fun r : S.transitionMonoid => r.val x) hsLeft⟩
  have hsRank : rnk(a) ≤ rnk(sq) := by
    rw [ha5]
    apply floorTwo sq 0 1
    rw [hsSem, ha]
    decide
  have hsRange := Submodule.eq_of_le_of_finrank_le hLeft hsRank
  have hFactor : J ≤ (J.mkQ.comp sq.val).ker := by
    apply sup_le
    · intro x hx
      have hzero := congrArg (fun r : S.transitionMonoid => r.val x) hsRight
      change sq.val (a.val x) = sq.val x at hzero
      rw [LinearMap.mem_ker.mp hx, map_zero] at hzero
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hzero, map_zero]
    · intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hStable x hx
  let moveMap := J.liftQ (J.mkQ.comp sq.val) hFactor
  have moveApply (x : Fin D → Z5) : moveMap (J.mkQ x) = J.mkQ (sq.val x) := rfl
  have onto : Function.Surjective moveMap := by
    intro q
    obtain ⟨x, rfl⟩ := J.mkQ_surjective q
    have hx : a.val x ∈ sq.val.range := hsRange.symm ▸ LinearMap.mem_range_self a.val x
    obtain ⟨y, hy⟩ := hx
    exact ⟨J.mkQ y, (moveApply y).trans ((congrArg J.mkQ hy).trans
      (idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val haa) J le_sup_left x))⟩
  let move := LinearEquiv.ofBijective moveMap ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have hMove := stream_pair_action_identity_from_erasures S hgen p a b d.reverse hp
    d.first.meaning d.second.meaning d.reverseMeaning hpp haa d.second.idempotent
    d.first.rightAbsorbed d.second.rightAbsorbed hp7 d.first.imageRank d.second.imageRank floorTwo
    move (fun x => (moveApply x.val).symm)
  intro x
  have mx : move (J.mkQ x) = J.mkQ (sq.val x) := moveApply x
  rw [hMove] at mx
  exact mx.symm


/-- The restriction of the second erasure's kernel to the actual ternary
corner has dimension two. Right absorption gives the full five-dimensional
image already on that corner. -/
theorem historical_cyclic_second_kernel_corner_finrank
    (p : S.transitionMonoid) (hp7 : rnk(p) = 7) (d : HistoricalCyclicRankFiveErasures S p) :
    Module.finrank Z5 (d.second.word.val.ker.comap p.val.range.subtype) = 2 := by
  let b := d.second.word
  let restrict := b.val.comp p.val.range.subtype
  have hrange : restrict.range = b.val.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨p.val x, LinearMap.mem_range_self p.val x⟩, ?_⟩
      exact congrArg (fun t : S.transitionMonoid => t.val x) d.second.rightAbsorbed
  have hker : restrict.ker = b.val.ker.comap p.val.range.subtype := rfl
  have hb5 : rnk(b) = 5 := d.second.imageRank
  have hsum := restrict.finrank_range_add_finrank_ker
  rw [hrange, hker, hb5, hp7] at hsum
  change 5 + Module.finrank Z5 (d.second.word.val.ker.comap p.val.range.subtype) = 7 at hsum
  omega

set_option maxHeartbeats 400000 in
/-- To obtain the identity quotient action it is necessary and sufficient to
test only the second erasure kernel within the rank-seven ternary corner.
Outside the corner the square and both erasures factor through its projection. -/
theorem historical_cyclic_pair_square_identity_iff_corner_kernel_stability
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) :
    (∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ
      (((d.first.word * d.reverse * d.first.word) ^ 2).val x) =
        (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x) ↔
    (∀ x : p.val.range, x.val ∈ d.second.word.val.ker →
      ((d.first.word * d.reverse * d.first.word) ^ 2).val x.val ∈
        d.first.word.val.ker ⊔ d.second.word.val.ker) := by
  let a := d.first.word
  let b := d.second.word
  let sq := (a * d.reverse * a) ^ 2
  let J := a.val.ker ⊔ b.val.ker
  change (∀ x, J.mkQ (sq.val x) = J.mkQ x) ↔
    (∀ x : p.val.range, x.val ∈ b.val.ker → sq.val x.val ∈ J)
  have haP : a * p = a := d.first.rightAbsorbed
  have hbP : b * p = b := d.second.rightAbsorbed
  have hsP : sq * p = sq := by
    simp only [sq, pow_two, mul_assoc, haP]
  constructor
  · intro identity x hx
    have includes : b.val.ker ≤ J := le_sup_right
    have hxJ : x.val ∈ J := includes hx
    rw [← Submodule.ker_mkQ J, LinearMap.mem_ker] at hxJ ⊢
    exact (identity x.val).trans hxJ
  · intro stable
    apply historical_cyclic_pair_square_identity_of_kernel_stability S hgen p hp hpp hp7 d
    intro x hx
    change sq.val x ∈ J
    let y : p.val.range := ⟨p.val x, LinearMap.mem_range_self p.val x⟩
    have hB : b.val (p.val x) = b.val x :=
      congrArg (fun t : S.transitionMonoid => t.val x) hbP
    have hy : y.val ∈ b.val.ker := by
      change b.val (p.val x) = 0
      rw [hB]
      exact LinearMap.mem_ker.mp hx
    have hS : sq.val (p.val x) = sq.val x :=
      congrArg (fun t : S.transitionMonoid => t.val x) hsP
    have hY := stable y hy
    change sq.val (p.val x) ∈ J at hY
    rwa [hS] at hY

set_option maxHeartbeats 650000 in
/-- In an order-three lift, the actual word absorption replaces the exchange
square on the pair record by the third erasure composed with the cycle. -/
theorem historical_cyclic_pair_square_eq_third_after_advance
    (p : S.transitionMonoid)
    (d : HistoricalCyclicRankFiveErasures S p)
    (hOrder : d.advance * d.advance = d.reverse)
    (hAbs : d.second.word * d.third.word * d.second.word = d.second.word * d.third.word) :
    ∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ
      (((d.first.word * d.reverse * d.first.word) ^ 2).val x) =
        (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ (d.third.word.val (d.advance.val x)) := by
  let a := d.first.word
  let b := d.second.word
  let c := d.third.word
  let u := d.advance
  let v := d.reverse
  let sq := (a * v * a) ^ 2
  let J := a.val.ker ⊔ b.val.ker
  change u * u = v at hOrder
  change b * c * b = b * c at hAbs
  have huv : u * v = p := d.advanceReverse
  have hvu : v * u = p := d.reverseAdvance
  have haP : a * p = a := d.first.rightAbsorbed
  have huP : u * p = u := d.advanceRight
  have haa : a * a = a := d.first.idempotent
  have hbb : b * b = b := d.second.idempotent
  have vSquare : v * v = u := by
    calc
      v * v = (u * u) * v := by rw [hOrder]
      _ = u := by rw [mul_assoc, huv, huP]
  have hb : b = u * a * v := d.firstToSecond.symm
  have hc : c = u * b * v := d.secondToThird.symm
  have hcReverse : c = v * a * u := by
    calc
      c = u * (u * a * v) * v := by rw [hc, hb]
      _ = (u * u) * a * (v * v) := by simp only [mul_assoc]
      _ = v * a * u := by rw [hOrder, vSquare]
  have huA : b * u = u * a := by
    rw [hb, mul_assoc (u * a), hvu, mul_assoc, haP]
  have hvA : c * v = v * a := by
    rw [hcReverse, mul_assoc (v * a), huv, mul_assoc, haP]
  have hs : sq = a * c * b * u := by
    calc
      sq = (a * v) * (a * a) * (v * a) := by simp only [sq, pow_two, mul_assoc]
      _ = a * (v * a) * v * a := by rw [haa]; simp only [mul_assoc]
      _ = a * c * (v * v) * a := by rw [← hvA]; simp only [mul_assoc]
      _ = a * c * b * u := by rw [vSquare, mul_assoc (a * c), ← huA, ← mul_assoc]
  have qA := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val haa) J le_sup_left
  have qB := idempotent_preserves_kernel_quotient b.val (congrArg Subtype.val hbb) J le_sup_right
  have qCB (x : Fin D → Z5) : J.mkQ (c.val (b.val x)) = J.mkQ (c.val x) :=
    (qB _).symm.trans ((congrArg J.mkQ (congrArg (fun t : S.transitionMonoid => t.val x) hAbs)).trans
      (qB _))
  intro x
  change J.mkQ (sq.val x) = J.mkQ (c.val (u.val x))
  rw [hs]
  exact (qA _).trans (qCB _)


/-- In an order-three lift, one absorption identity between actual erasures
suffices for the exchange square to act trivially on the pair quotient. -/
theorem historical_cyclic_pair_square_identity_of_word_absorption
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p)
    (hOrder : d.advance * d.advance = d.reverse)
    (hAbs : d.second.word * d.third.word * d.second.word = d.second.word * d.third.word) :
    ∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ
      (((d.first.word * d.reverse * d.first.word) ^ 2).val x) =
        (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x := by
  let a := d.first.word
  let b := d.second.word
  let c := d.third.word
  let u := d.advance
  let v := d.reverse
  let J := a.val.ker ⊔ b.val.ker
  have hbP : b * p = b := d.second.rightAbsorbed
  have hvu : v * u = p := d.reverseAdvance
  have hc : c = u * b * v := d.secondToThird.symm
  have huB : c * u = u * b := by rw [hc, mul_assoc (u * b), hvu, mul_assoc, hbP]
  apply historical_cyclic_pair_square_identity_of_kernel_stability S hgen p hp hpp hp7 d
  intro x hx
  change ((a * v * a) ^ 2).val x ∈ J
  have hZero := congrArg (fun t : S.transitionMonoid => t.val x) huB
  change c.val (u.val x) = u.val (b.val x) at hZero
  rw [LinearMap.mem_ker.mp hx, map_zero] at hZero
  rw [← Submodule.ker_mkQ J, LinearMap.mem_ker,
    historical_cyclic_pair_square_eq_third_after_advance S p d hOrder hAbs, hZero, map_zero]

/-- Under the same two word identities, the actual third erasure after the
actual cycle fixes the pair record. -/
theorem historical_cyclic_third_after_advance_identity
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p)
    (hOrder : d.advance * d.advance = d.reverse)
    (hAbs : d.second.word * d.third.word * d.second.word = d.second.word * d.third.word) (x : Fin D → Z5) :
    (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ (d.third.word.val (d.advance.val x)) =
      (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x :=
  (historical_cyclic_pair_square_eq_third_after_advance S p d hOrder hAbs x).symm.trans
    (historical_cyclic_pair_square_identity_of_word_absorption S hgen p hp hpp hp7 d hOrder hAbs x)

end Actual

end Fugue
