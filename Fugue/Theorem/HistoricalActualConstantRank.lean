import Fugue.Theorem.HistoricalConstantFiberCapacity

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private def labelInNine (i : Fin 3) : Fin 9 := i.castLE (by decide)

set_option maxHeartbeats 1600000 in
/-- Both constant colors have actual rank-three lifts in the first binary
image, with the common pair record unchanged. -/
theorem historical_cyclic_pair_has_rank_three_constant_words
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) :
    let a := d.first.word
    let b := d.second.word
    let J := a.val.ker ⊔ b.val.ker
    ∃ lo hi : S.transitionMonoid,
      sem lo = transformationConstant 1 ∧ sem hi = transformationConstant 0 ∧
      a * lo = lo ∧ a * hi = hi ∧ lo * a = lo ∧ hi * a = hi ∧
      (∀ x, J.mkQ (lo.val x) = J.mkQ x) ∧ (∀ x, J.mkQ (hi.val x) = J.mkQ x) ∧
      rnk(lo) = 3 ∧ rnk(hi) = 3 := by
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
  have qCard : Nat.card Q = 125 := by
    let : Fintype Q := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card, hQ]
    decide
  let record := linearPairRecord a.val b.val
  have recordOnto := linearPairRecord_surjective a.val b.val (congrArg Subtype.val haa)
  have qA := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val haa) J le_sup_left
  obtain ⟨e, f, he, hf, eL, fL, eQ, fQ⟩ :=
    stream_pair_constant_words S hgen p a b hp ha hb hpp haa hbb haP hbP ha5 hb5 floorTwo
  let lo := e * a
  let hi := f * a
  have loSem : sem lo = transformationConstant 1 := by
    change sem (e * a) = _
    rw [map_mul sem e a, he]
    rfl
  have hiSem : sem hi = transformationConstant 0 := by
    change sem (f * a) = _
    rw [map_mul sem f a, hf]
    rfl
  have loL : a * lo = lo := by change a * (e * a) = e * a; rw [← mul_assoc, eL]
  have hiL : a * hi = hi := by change a * (f * a) = f * a; rw [← mul_assoc, fL]
  have loR : lo * a = lo := by change (e * a) * a = e * a; rw [mul_assoc, haa]
  have hiR : hi * a = hi := by change (f * a) * a = f * a; rw [mul_assoc, haa]
  have loQ (x : Fin D → Z5) : J.mkQ (lo.val x) = J.mkQ x :=
    (eQ (a.val x)).trans (qA x)
  have hiQ (x : Fin D → Z5) : J.mkQ (hi.val x) = J.mkQ x :=
    (fQ (a.val x)).trans (qA x)
  obtain ⟨right, rightSem, rightL, rightQ⟩ :=
    stream_paired_endpoint_word S hgen a b ha hb haa hbb ha5 hb5 floorTwo
  have lands (t : S.transitionMonoid) (h : a * t = t) (x : Fin D → Z5) : t.val x ∈ U :=
    ⟨t.val x, congrArg (fun r : S.transitionMonoid => r.val x) h⟩
  let Point (q : Q) := {x : S.reachableIn U // record x.val = q}
  let : ∀ q : Q, Finite (Point q) := fun _ => inferInstanceAs (Finite {x : S.reachableIn U // _})
  let decode (q : Q) (x : Point q) : Finset (Fin 9) :=
    Finset.univ.filter (fun i => S.reachedMeaning Function.injective_id x.val i = 0)
  have cover (f : NineTernarySurjections) : ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (decode q) := by
    obtain ⟨x, hx⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen p
      (fun i => labelInNine (f.val i)) (by
        funext i
        rw [hp]
        exact ite_eq_left (f.val i).isLt)
    let low := S.actOnReachable a (fun y : p.val.range => lands a haa y.val) x
    let high := S.actOnReachable right (fun y : p.val.range => lands right rightL y.val) x
    refine ⟨record low.val, ⟨⟨low, rfl⟩, ?_⟩, ⟨⟨high, (rightQ x.val.val).symm⟩, ?_⟩⟩
    · ext i
      simp only [decode, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      change S.reachedMeaning Function.injective_id low i = 0 ↔ _
      have decodeLow : S.reachedMeaning Function.injective_id low =
          sem a * S.reachedMeaning Function.injective_id x :=
        S.reachedMeaning_actOnReachable Function.injective_id a _ x
      rw [decodeLow, hx, ha]
      change ternaryErasure 2 1 (labelInNine (f.val i)) = 0 ↔ f.val i = 0
      generalize f.val i = z
      fin_cases z <;> decide
    · ext i
      simp only [decode, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      change S.reachedMeaning Function.injective_id high i = 0 ↔ _
      have decodeHigh : S.reachedMeaning Function.injective_id high =
          sem right * S.reachedMeaning Function.injective_id x :=
        S.reachedMeaning_actOnReachable Function.injective_id right _ x
      rw [decodeHigh, hx, rightSem]
      change ternaryErasure 2 0 (labelInNine (f.val i)) = 0 ↔ f.val i ≠ 1
      generalize f.val i = z
      fin_cases z <;> decide
  let act (t : S.transitionMonoid) (hL : a * t = t)
      (hRec : ∀ x, J.mkQ (t.val x) = J.mkQ x) (q : Q) (x : Point q) : Point q :=
    ⟨S.actOnReachable t (fun y : U => lands t hL y.val) x.val,
      (hRec x.val.val.val).trans x.prop⟩
  have actDecode (t : S.transitionMonoid) (hL : a * t = t)
      (hRec : ∀ x, J.mkQ (t.val x) = J.mkQ x) (q : Q) (x : Point q)
      (label : Fin 9) (hSem : sem t = transformationConstant label) :
      decode q (act t hL hRec q x) = Finset.univ.filter (fun _ => label = 0) := by
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    change S.reachedMeaning Function.injective_id
      (S.actOnReachable t (fun y : U => lands t hL y.val) x.val) i = 0 ↔ label = 0
    have hMeaning := S.reachedMeaning_actOnReachable Function.injective_id t
      (fun y : U => lands t hL y.val) x.val
    rw [hMeaning, hSem]
    rfl
  have fiveFibers (t : S.transitionMonoid) (hL : a * t = t) (hR : t * a = t)
      (hRec : ∀ x, J.mkQ (t.val x) = J.mkQ x) (hRank : 4 ≤ rnk(t)) (q : Q)
      (y : Point q) : Nat.card {x // act t hL hRec q x = y} ≤ 5 := by
    let m := t.val.comp U.subtype
    have hRange : m.range = t.val.range := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨⟨a.val x, LinearMap.mem_range_self a.val x⟩,
          congrArg (fun r : S.transitionMonoid => r.val x) hR⟩
    have counts := m.finrank_range_add_finrank_ker
    rw [hRange, show Module.finrank Z5 U = 5 from ha5] at counts
    have hdim : Module.finrank Z5 m.ker ≤ 1 := by omega
    let : Fintype m.ker := Fintype.ofFinite _
    have h5 : Nat.card m.ker ≤ 5 := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card]
      exact (Nat.pow_le_pow_right (by decide : 0 < 5) hdim).trans (by decide)
    by_cases hEmpty : IsEmpty {x // act t hL hRec q x = y}
    · let : IsEmpty {x // act t hL hRec q x = y} := hEmpty
      let : Fintype {x // act t hL hRec q x = y} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
      decide
    have nonempty : Nonempty {x // act t hL hRec q x = y} :=
      not_isEmpty_iff.mp hEmpty
    obtain ⟨anchor⟩ := nonempty
    let vector (x : {x // act t hL hRec q x = y}) : U := x.val.val.val
    let diff (x : {x // act t hL hRec q x = y}) : m.ker :=
      ⟨vector x - vector anchor, by
        apply LinearMap.mem_ker.mpr
        rw [map_sub]
        have he := congrArg (fun z : Point q => z.val.val.val) (x.prop.trans anchor.prop.symm)
        exact sub_eq_zero.mpr he⟩
    have inj : Function.Injective diff := by
      intro x z he
      have hv := congrArg (fun k : m.ker => k.val) he
      exact Subtype.ext (Subtype.ext (Subtype.ext (sub_left_injective hv)))
    exact (Nat.card_le_card_of_injective diff inj).trans h5
  have someLow : rnk(lo) ≤ 3 ∨ rnk(hi) ≤ 3 := by
    by_contra hno
    push Not at hno
    apply no_ternary_cover_with_fifteen_nontrivial_subsets qCard Point decode _ cover
    intro q
    apply card_nontrivial_fiber_family_le_fifteen_of_two_constant_five_fibers (decode q)
      (act lo loL loQ q) (act hi hiL hiQ q)
      (card_reachable_record_fiber_le_twenty_five record recordOnto ha5 hQ (S.reachableIn U) q)
    · intro x
      simpa using actDecode lo loL loQ q x 1 loSem
    · intro x
      simpa using actDecode hi hiL hiQ q x 0 hiSem
    · exact fiveFibers lo loL loR loQ hno.1 q
    · exact fiveFibers hi hiL hiR hiQ hno.2 q
  have atLeastThree (t : S.transitionMonoid)
      (hRec : ∀ x, J.mkQ (t.val x) = J.mkQ x) : 3 ≤ rnk(t) := by
    let projection := J.mkQ.comp t.val.range.subtype
    have onto : Function.Surjective projection := by
      intro q
      obtain ⟨x, rfl⟩ := J.mkQ_surjective q
      exact ⟨⟨t.val x, LinearMap.mem_range_self t.val _⟩, hRec x⟩
    have counts := projection.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, hQ] at counts
    omega
  cases someLow with
  | inl low =>
    have hiLoQ (x : Fin D → Z5) : J.mkQ ((hi * lo).val x) = J.mkQ x :=
      (hiQ (lo.val x)).trans (loQ x)
    have dimHiLo : rnk(hi * lo) ≤ 3 :=
      calc
        rnk(hi * lo) = Module.finrank Z5 (lo.val.range.map hi.val) := by
          change Module.finrank Z5 (hi.val.comp lo.val).range = _
          rw [LinearMap.range_comp]
        _ ≤ rnk(lo) := Submodule.finrank_map_le _ _
        _ ≤ 3 := low
    exact ⟨lo, hi * lo, loSem, by rw [map_mul sem hi lo, hiSem]; rfl, loL,
      by rw [← mul_assoc, hiL], loR, by rw [mul_assoc, loR],
      loQ, hiLoQ, le_antisymm low (atLeastThree lo loQ),
      le_antisymm dimHiLo (atLeastThree (hi * lo) hiLoQ)⟩
  | inr low =>
    have loHiQ (x : Fin D → Z5) : J.mkQ ((lo * hi).val x) = J.mkQ x :=
      (loQ (hi.val x)).trans (hiQ x)
    have dimLoHi : rnk(lo * hi) ≤ 3 :=
      calc
        rnk(lo * hi) = Module.finrank Z5 (hi.val.range.map lo.val) := by
          change Module.finrank Z5 (lo.val.comp hi.val).range = _
          rw [LinearMap.range_comp]
        _ ≤ rnk(hi) := Submodule.finrank_map_le _ _
        _ ≤ 3 := low
    exact ⟨lo * hi, hi, by rw [map_mul sem lo hi, loSem]; rfl, hiSem,
      by rw [← mul_assoc, loL], hiL, by rw [mul_assoc, hiR], hiR, loHiQ, hiQ,
      le_antisymm dimLoHi (atLeastThree (lo * hi) loHiQ), le_antisymm low (atLeastThree hi hiQ)⟩

end Actual

end Fugue
