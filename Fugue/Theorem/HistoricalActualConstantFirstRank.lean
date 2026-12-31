import Fugue.Theorem.HistoricalActualConstantStableRank
import Fugue.Theorem.HistoricalConstantFirstRankCapacity

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩



section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private def labelInNine (i : Fin 3) : Fin 9 := i.castLE (by decide)


set_option maxHeartbeats 1750000 in
/-- An actual constant-one word with rank-three square in the first binary image cannot
have rank four while preserving the pair quotient. -/
theorem historical_cyclic_no_rank_four_constant_one_after_square
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) (e : S.transitionMonoid)
    (eSem : sem e = transformationConstant 1) (eSquare : rnk(e ^ 2) = 3)
    (eL : d.first.word * e = e) (eR : e * d.first.word = e)
    (e4 : rnk(e) = 4)
    (eQ : ∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ (e.val x) =
        (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x) : False := by
  classical
  let a := d.first.word
  let b := d.second.word
  let U := a.val.range
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  let : Finite Q := Finite.of_surjective J.mkQ J.mkQ_surjective
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have hb : sem b = ternaryErasure 0 2 := d.second.meaning
  have haa : a * a = a := d.first.idempotent
  have hbb : b * b = b := d.second.idempotent
  have ha5 : rnk(a) = 5 := d.first.imageRank
  have hb5 : rnk(b) = 5 := d.second.imageRank
  have haP : a * p = a := d.first.rightAbsorbed
  have hbP : b * p = b := d.second.rightAbsorbed
  have floor := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  have floorTwo (t : S.transitionMonoid) (x y : Fin 9) (hne : sem t x ≠ sem t y) : 5 ≤ rnk(t) := by
    let input (i : Fin 2) := if i = 0 then x else y
    let labels : Fin 2 ↪ Fin 9 := ⟨fun i => sem t (input i), by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [input]⟩
    exact floor t labels fun i => ⟨input i, rfl⟩
  have kerPair := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb haP hbP hp7
  have hQ : Module.finrank Z5 Q = 3 :=
    finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7 ha5 hb5 kerPair
  let record := linearPairRecord a.val b.val
  have recordOnto := linearPairRecord_surjective a.val b.val (congrArg Subtype.val haa)

  obtain ⟨_, r, _, hr, _, hrL, _, hrR, _, hrQ, _, hr3⟩ :=
    historical_cyclic_pair_has_rank_three_constant_words S hgen p hp hpp hp7 d
  obtain ⟨right, rightSem, rightL, rightQ⟩ :=
    stream_paired_endpoint_word S hgen a b ha hb haa hbb ha5 hb5 floorTwo
  have lands (t : S.transitionMonoid) (h : a * t = t) (x : Fin D → Z5) : t.val x ∈ U :=
    ⟨t.val x, congrArg (fun r : S.transitionMonoid => r.val x) h⟩

  let restricted (t : S.transitionMonoid) (hL : a * t = t) : Module.End Z5 U :=
    (t.val.comp U.subtype).codRestrict U fun x => lands t hL x.val
  have restrictedRank (t : S.transitionMonoid) (hL : a * t = t) (hR : t * a = t) :
      Module.finrank Z5 (restricted t hL).range = rnk(t) := by
    let embedInAmbient := U.subtype.comp (restricted t hL).range.subtype
    have hInj : Function.Injective embedInAmbient := U.subtype_injective.comp
      (restricted t hL).range.subtype_injective
    have hRange : embedInAmbient.range = t.val.range := by
      ext v
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := y.prop
        exact ⟨x.val, congrArg (fun z : U => z.val) hx⟩
      · rintro ⟨x, rfl⟩
        let ax : U := ⟨a.val x,LinearMap.mem_range_self a.val x⟩
        refine ⟨⟨restricted t hL ax,LinearMap.mem_range_self _ _⟩, ?_⟩
        exact congrArg (fun s : S.transitionMonoid => s.val x) hR
    rw [← LinearMap.finrank_range_of_inj hInj, hRange]
  have sqL : a * (e ^ 2) = e ^ 2 := by rw [pow_two,← mul_assoc,eL]
  have sqR : (e ^ 2) * a = e ^ 2 := by rw [pow_two,mul_assoc,eR]
  have hSqForm : (restricted e eL) ^ 2 = restricted (e ^ 2) sqL := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change e.val (e.val x.val) = (e ^ 2).val x.val
    rw [pow_two]
    rfl
  have squareRank : Module.finrank Z5 ((restricted e eL) ^ 2).range = 3 := by
    rw [hSqForm, restrictedRank _ sqL sqR,eSquare]
  let Reach := S.reachableIn U
  let decode (x : Reach) : Finset (Fin 9) :=
    Finset.univ.filter (fun i => S.reachedMeaning Function.injective_id x i = 0)
  let step (t : S.transitionMonoid) (hL : a * t = t) :=
    S.actOnReachable t (fun x : U => lands t hL x.val)
  have color (t : S.transitionMonoid) (hL : a * t = t) (x : Reach)
      (label : Fin 9) (ht : sem t = transformationConstant label) :
      decode (step t hL x) = Finset.univ.filter (fun _ => label = 0) := by
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    change S.reachedMeaning Function.injective_id (step t hL x) i = 0 ↔ label = 0
    have hMeaning : S.reachedMeaning Function.injective_id (step t hL x) =
        sem t * S.reachedMeaning Function.injective_id x :=
      S.reachedMeaning_actOnReachable Function.injective_id t _ x
    rw [hMeaning, ht]
    rfl
  apply no_rank_four_constant_with_rank_three_square_and_opposite record recordOnto ha5 hQ
    (restricted e eL) (restricted r hrL)
    ((restrictedRank e eL eR).trans e4) squareRank ((restrictedRank r hrL hrR).trans hr3)
    (fun x => eQ x.val) (fun x => hrQ x.val) Reach decode
    (fun x => (step e eL x).prop) (fun x => (step r hrL x).prop)
  · intro x
    change decode (step e eL x) = ∅
    simpa using color e eL x 1 eSem
  · intro x
    change decode (step r hrL x) = Finset.univ
    simpa using color r hrL x 0 hr
  · intro f
    obtain ⟨x,hx⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen p
      (fun i => labelInNine (f.val i)) (by
        funext i
        rw [hp]
        exact ite_eq_left (f.val i).isLt)
    let low := S.actOnReachable a (fun y : p.val.range => lands a haa y.val) x
    let high := S.actOnReachable right (fun y : p.val.range => lands right rightL y.val) x
    refine ⟨low,high,rightQ x.val.val, ?_, ?_⟩
    · ext i
      simp only [decode, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      have decodeLow : S.reachedMeaning Function.injective_id low =
          sem a * S.reachedMeaning Function.injective_id x :=
        S.reachedMeaning_actOnReachable Function.injective_id a _ x
      rw [decodeLow, hx, ha]
      change ternaryErasure 2 1 (labelInNine (f.val i)) = 0 ↔ f.val i = 0
      generalize f.val i = z
      fin_cases z <;> decide
    · ext i
      simp only [decode, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      have decodeHigh : S.reachedMeaning Function.injective_id high =
          sem right * S.reachedMeaning Function.injective_id x :=
        S.reachedMeaning_actOnReachable Function.injective_id right _ x
      rw [decodeHigh, hx, rightSem]
      change ternaryErasure 2 0 (labelInNine (f.val i)) = 0 ↔ f.val i ≠ 1
      generalize f.val i = z
      fin_cases z <;> decide




set_option maxHeartbeats 850000 in
/-- The first constant word of the actual cyclic erasures already has
rank three, before taking any positive power. -/
theorem historical_cyclic_first_constant_word_rank_three
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) :
    let w := d.first.word * d.second.word * d.first.word
    rnk(w) = 3 := by
  let a := d.first.word
  let b := d.second.word
  let w := a * b * a
  let J := a.val.ker ⊔ b.val.ker
  have haa : a * a = a := d.first.idempotent
  have hbb : b * b = b := d.second.idempotent
  have wordBound := historical_cyclic_first_constant_word_rank_le_four S p d
  change sem w = transformationConstant 1 ∧ rnk(w) ≤ 4 at wordBound
  have lower : 3 ≤ rnk(w) :=
    historical_cyclic_first_constant_word_rank_ge_three S hgen p hp hp7 d
  have square : rnk(w ^ 2) = 3 :=
    historical_cyclic_first_constant_word_square_rank_three S hgen p hp hpp hp7 d
  have haL : a * w = w := by simp only [w,← mul_assoc,haa]
  have haR : w * a = w := by simp only [w,mul_assoc,haa]
  have qA := idempotent_preserves_kernel_quotient a.val
    (congrArg Subtype.val haa) J le_sup_left
  have qB := idempotent_preserves_kernel_quotient b.val
    (congrArg Subtype.val hbb) J le_sup_right
  have wQ (x : Fin D → Z5) : J.mkQ (w.val x) = J.mkQ x := by
    change J.mkQ (a.val (b.val (a.val x))) = J.mkQ x
    rw [qA,qB,qA]
  change rnk(w) = 3
  by_contra hbad
  have four : rnk(w) = 4 := by omega
  exact historical_cyclic_no_rank_four_constant_one_after_square S hgen p hp hpp hp7 d w
    wordBound.1 square haL haR four wQ

end Actual

end Fugue
