import Fugue.Theorem.HistoricalConstantFiberCapacity

namespace Fugue

/-- Repeat subsets at the same size level cannot contribute strict pairs.
The two capacities are for the full and the shrunken reachable fibers. -/
theorem card_proper_fiber_pairs_le_160_and_98 {X : Type*}
    (decode : X → Finset (Fin 9)) :
    let family := nontrivialFiberFamily decode
    (Nat.card family ≤ 19 → Nat.card (StrictComparablePairs family) ≤ 160) ∧
      (Nat.card family ≤ 15 → Nat.card (StrictComparablePairs family) ≤ 98) := by
  let family := nontrivialFiberFamily decode
  let rank (s : family) : Fin 8 := ⟨s.val.card - 1, by
    have hn := Finset.card_pos.mpr s.prop.1
    have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ s.val,s.prop.2.1⟩)
    simp at ht
    omega⟩
  have hstrict {s t : family} (h : s < t) : rank s ≠ rank t := by
    intro he
    have hcard : s.val.card - 1 = t.val.card - 1 := congrArg Fin.val he
    have hlt := Finset.card_lt_card (show s.val ⊂ t.val from h)
    have hs := Finset.card_pos.mpr s.prop.1
    omega
  have hpair := card_strict_pairs_add_card_le_choose_add_rank_range rank @hstrict
  have nRank : Nat.card (Set.range rank) ≤ 8 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : Set.range rank → Fin 8) Subtype.val_injective
  have capRank := Nat.card_le_card_of_surjective (Set.rangeFactorization rank)
    Set.rangeFactorization_surjective
  change (Nat.card family ≤ 19 → Nat.card (StrictComparablePairs family) ≤ 160) ∧
    (Nat.card family ≤ 15 → Nat.card (StrictComparablePairs family) ≤ 98)
  constructor
  · intro nle
    by_cases hn : Nat.card family = 19
    · rw [hn,show (19 : ℕ).choose 2 = 171 by decide] at hpair
      omega
    · have hm : Nat.card family ≤ 18 := by omega
      have hc := Nat.choose_le_choose 2 hm
      rw [show (18 : ℕ).choose 2 = 153 by decide] at hc
      omega
  · intro nle
    by_cases hn : Nat.card family = 15
    · rw [hn,show (15 : ℕ).choose 2 = 105 by decide] at hpair
      omega
    · have hm : Nat.card family ≤ 14 := by omega
      have hc := Nat.choose_le_choose 2 hm
      rw [show (14 : ℕ).choose 2 = 91 by decide] at hc
      omega

/-- Three nested strata with at least 25 small cells, at least five empty
cells, and at most 160 / 98 strict pairs per surviving cell cannot cover
the ternary surjections. -/
theorem no_layered_ternary_cover_of_small_and_empty_fibers
    {Q : Type*} [Finite Q] (qCard : Nat.card Q = 125)
    (D D0 : Set Q) (nested : D0 ⊆ D) (smallCount : 25 ≤ Nat.card D)
    (emptyCount : 5 ≤ Nat.card D0)
    (Point : Q → Type*) [∀ q, Finite (Point q)]
    (decode : ∀ q, Point q → Finset (Fin 9))
    (outside : ∀ q ∉ D, Nat.card (StrictComparablePairs (nontrivialFiberFamily (decode q))) ≤ 160)
    (inside : ∀ q ∈ D, Nat.card (StrictComparablePairs (nontrivialFiberFamily (decode q))) ≤ 98)
    (absent : ∀ q ∈ D0, IsEmpty (Point q))
    (cover : ∀ f : NineTernarySurjections, ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (decode q)) : False := by
  classical
  let Ext := {q : Q // q ∉ D}
  let Int := {q : D // q.val ∉ D0}
  let same : {q : D // q.val ∈ D0} ≃ D0 :=
    ⟨fun x => ⟨x.val.val,x.prop⟩,fun x => ⟨⟨x.val,nested x.prop⟩,x.prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  have splitD := Nat.card_congr (Equiv.sumCompl (fun q : D => q.val ∈ D0))
  change Nat.card ({q : D // q.val ∈ D0} ⊕ Int) = Nat.card D at splitD
  rw [Nat.card_sum,Nat.card_congr same] at splitD
  have splitQ := Nat.card_congr (Equiv.sumCompl (fun q : Q => q ∈ D))
  change Nat.card (D ⊕ Ext) = Nat.card Q at splitQ
  rw [Nat.card_sum,qCard] at splitQ
  let admissible (q : Ext ⊕ Int) : Q := Sum.elim Subtype.val (fun x => x.val.val) q
  let Cell (q : Ext ⊕ Int) := Point (admissible q)
  let : ∀ q : Ext ⊕ Int, Finite (Cell q) := fun q => inferInstanceAs (Finite (Point (admissible q)))
  let readCell (q : Ext ⊕ Int) := decode (admissible q)
  let capacity : Ext ⊕ Int → ℕ := Sum.elim (fun _ => 160) (fun _ => 98)
  let : Fintype Ext := Fintype.ofFinite _
  let : Fintype Int := Fintype.ofFinite _
  have cap (q : Ext ⊕ Int) :
      Nat.card (StrictComparablePairs (nontrivialFiberFamily (readCell q))) ≤ capacity q := by
    cases q with
    | inl x => exact outside x.val x.prop
    | inr x => exact inside x.val.val x.val.prop
  have cover' (f : NineTernarySurjections) : ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (readCell q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (readCell q) := by
    obtain ⟨q,hlo,hhi⟩ := cover f
    by_cases hD : q ∈ D
    · have hn : q ∉ D0 := fun hh => (absent q hh).false hlo.choose
      exact ⟨Sum.inr ⟨⟨q,hD⟩,hn⟩,hlo,hhi⟩
    · exact ⟨Sum.inl ⟨q,hD⟩,hlo,hhi⟩
  have total := card_ternary_cover_le_of_strict_pair_capacity Cell readCell capacity cap cover'
  have sumEq : (∑ q, capacity q) = Nat.card Ext * 160 + Nat.card Int * 98 := by
    rw [Fintype.sum_sum_type]
    simp only [capacity,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card]
  rw [sumEq] at total
  have needed := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega



section FirstRank

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem card_linear_preimage_of_in_range
    {U V : Type*} [AddCommGroup U] [Module Z5 U] [AddCommGroup V] [Module Z5 V]
    (f : U →ₗ[Z5] V) (v : V) (hv : v ∈ f.range) :
    Nat.card {x : U // f x = v} = Nat.card f.ker := by
  obtain ⟨anchor,hAnchor⟩ := hv
  let enc : {x : U // f x = v} ≃ f.ker := {
    toFun := fun x => ⟨x.val - anchor,by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,x.prop,hAnchor,sub_self]⟩
    invFun := fun x => ⟨x.val + anchor,by
      rw [map_add,LinearMap.mem_ker.mp x.prop,hAnchor,zero_add]⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel x.val anchor)
    right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val anchor) }
  exact Nat.card_congr enc

variable {U Q : Type*} [AddCommGroup U] [Module Z5 U] [FiniteDimensional Z5 U] [Finite U]
variable [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q] [Finite Q]

omit [Finite U] [Finite Q] in
private theorem exists_sections_of_rank_three
    (record : U →ₗ[Z5] Q) (onto : Function.Surjective record)
    (hQ : Module.finrank Z5 Q = 3) (r : Module.End Z5 U)
    (hr3 : Module.finrank Z5 r.range = 3)
    (rKeep : ∀ x, record (r x) = record x) :
    ∃ s : Q →ₗ[Z5] U, (∀ x, s (record x) = r x) ∧ (∀ q, record (s q) = q) := by
  let res := record.comp r.range.subtype
  have resOnto : Function.Surjective res := by
    intro q
    obtain ⟨x,rfl⟩ := onto q
    exact ⟨⟨r x,LinearMap.mem_range_self r x⟩,rKeep x⟩
  have dims : Module.finrank Z5 r.range = Module.finrank Z5 Q := hr3.trans hQ.symm
  have resInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr resOnto
  let equivalence := LinearEquiv.ofBijective res ⟨resInj,resOnto⟩
  let sectionMap := r.range.subtype.comp equivalence.symm.toLinearMap
  refine ⟨sectionMap,?_,?_⟩
  · intro x
    let rx : r.range := ⟨r x,LinearMap.mem_range_self r x⟩
    have eq : equivalence.symm (record x) = rx := by
      apply equivalence.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (rKeep x).symm
    exact congrArg (fun z : r.range => z.val) eq
  · intro q
    exact LinearEquiv.apply_symm_apply equivalence q

set_option maxHeartbeats 1700000 in
/-- The two rank-three sections partition the record into ordinary,
five-point-restricted, and forbidden fibers. This excludes first-step rank
four after the square is known to have rank three. -/
theorem no_rank_four_constant_with_rank_three_square_and_opposite
    (record : U →ₗ[Z5] Q) (onto : Function.Surjective record)
    (hU : Module.finrank Z5 U = 5) (hQ : Module.finrank Z5 Q = 3)
    (e r : Module.End Z5 U) (he4 : Module.finrank Z5 e.range = 4)
    (hSquare : Module.finrank Z5 (e ^ 2).range = 3)
    (hr3 : Module.finrank Z5 r.range = 3)
    (eKeep : ∀ x, record (e x) = record x) (rKeep : ∀ x, record (r x) = record x)
    (reach : Set U) (decode : reach → Finset (Fin 9))
    (eReach : ∀ x : reach, e x.val ∈ reach) (rReach : ∀ x : reach, r x.val ∈ reach)
    (eColor : ∀ x : reach, decode ⟨e x.val,eReach x⟩ = ∅)
    (rColor : ∀ x : reach, decode ⟨r x.val,rReach x⟩ = Finset.univ)
    (cover : ∀ f : NineTernarySurjections, ∃ x y : reach,
      record x.val = record y.val ∧ decode x = ternaryLowerEndpoint f.val ∧
        decode y = ternaryUpperEndpoint f.val) : False := by
  classical
  let e2 := e ^ 2
  have e2Keep (x : U) : record (e2 x) = record x := by
    change record ((e ^ 2) x) = record x
    rw [pow_two]
    exact (eKeep (e x)).trans (eKeep x)
  obtain ⟨rs,rAt,rRecord⟩ := exists_sections_of_rank_three record onto hQ r hr3 rKeep
  obtain ⟨ss,sAt,sRecord⟩ := exists_sections_of_rank_three record onto hQ e2 hSquare e2Keep
  let D := (e.range.mkQ.comp rs).ker
  let D0 := (rs - ss).ker
  have inRange (q : Q) (hq : q ∈ D) : rs q ∈ e.range := by
    rw [← Submodule.ker_mkQ e.range]
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hq)
  have nested : D0 ≤ D := by
    intro q hq
    apply LinearMap.mem_ker.mpr
    change e.range.mkQ (rs q) = 0
    have eq : rs q = ss q := sub_eq_zero.mp (LinearMap.mem_ker.mp hq)
    obtain ⟨x,hx⟩ := onto q
    have hIn : ss q ∈ e.range := by
      rw [← hx,sAt]
      change (e ^ 2) x ∈ e.range
      rw [pow_two]
      exact LinearMap.mem_range_self e _
    rw [eq]
    exact LinearMap.mem_ker.mp (by
      rw [Submodule.ker_mkQ e.range]
      exact hIn)
  have Ddim : 2 ≤ Module.finrank Z5 D := by
    have quotient := e.range.finrank_quotient_add_finrank
    rw [hU,he4] at quotient
    have aux := (e.range.mkQ.comp rs).finrank_range_add_finrank_ker
    rw [hQ] at aux
    have upper := Submodule.finrank_le (e.range.mkQ.comp rs).range
    change 2 ≤ Module.finrank Z5 (e.range.mkQ.comp rs).ker
    omega
  have D0dim : 1 ≤ Module.finrank Z5 D0 := by
    have smaller : (rs - ss).range ≤ record.ker := by
      rintro _ ⟨q,rfl⟩
      apply LinearMap.mem_ker.mpr
      change record (rs q - ss q) = 0
      rw [map_sub,rRecord,sRecord,sub_self]
    have recordNull := record.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,hQ,hU] at recordNull
    have sum := (rs-ss).finrank_range_add_finrank_ker
    rw [hQ] at sum
    have cap := Submodule.finrank_mono smaller
    change 1 ≤ Module.finrank Z5 (rs - ss).ker
    omega
  have smallCount : 25 ≤ Nat.card D := by
    let : Fintype D := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := Z5),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) Ddim
  have absentCount : 5 ≤ Nat.card D0 := by
    let : Fintype D0 := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := Z5),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) D0dim
  have qCard : Nat.card Q = 125 := by
    let : Fintype Q := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := Z5),ZMod.card,hQ]
    decide
  have unequal (x y : reach) : e x.val ≠ r y.val := by
    intro eq
    have hc := congrArg decode (show (⟨e x.val,eReach x⟩ : reach) = ⟨r y.val,rReach y⟩ from Subtype.ext eq)
    rw [eColor,rColor] at hc
    exact (by decide : (∅ : Finset (Fin 9)) ≠ Finset.univ) hc
  let Point (q : Q) := {x : reach // record x.val = q}
  let : ∀ q : Q, Finite (Point q) := fun _ => inferInstanceAs (Finite {x : reach // _})
  let readPoint (q : Q) (x : Point q) := decode x.val
  have absent (q : Q) (hq : q ∈ D0) : IsEmpty (Point q) := by
    refine ⟨fun x => ?_⟩
    have eq : rs q = ss q := sub_eq_zero.mp (LinearMap.mem_ker.mp hq)
    have eo : e (e x.val.val) = r x.val.val := by
      calc
        e (e x.val.val) = ss (record x.val.val) := by rw [sAt]; simp only [e2,pow_two]; rfl
        _ = ss q := congrArg ss x.prop
        _ = rs q := eq.symm
        _ = rs (record x.val.val) := congrArg rs x.prop.symm
        _ = r x.val.val := rAt _
    exact unequal ⟨e x.val.val,eReach x.val⟩ x.val eo
  let empty (q : Q) (x : Point q) : Point q :=
    ⟨⟨e x.val.val,eReach x.val⟩,(eKeep x.val.val).trans x.prop⟩
  let full (q : Q) (x : Point q) : Point q :=
    ⟨⟨r x.val.val,rReach x.val⟩,(rKeep x.val.val).trans x.prop⟩
  have eKer := e.finrank_range_add_finrank_ker
  rw [he4,hU] at eKer
  have eKerOne : Module.finrank Z5 e.ker = 1 := by omega
  let : Fintype e.ker := Fintype.ofFinite _
  have five : Nat.card e.ker = 5 := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := Z5),ZMod.card,eKerOne]
    decide
  have fiveToOne (q : Q) (y : Point q) : Nat.card {x // empty q x = y} ≤ 5 := by
    let incl (x : {x // empty q x = y}) : {v : U // e v = y.val.val} :=
      ⟨x.val.val.val,congrArg (fun w : Point q => w.val.val) x.prop⟩
    have inject : Function.Injective incl := by
      intro x z eq
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w : {v : U // e v = y.val.val} => w.val) eq)))
    by_cases there : Nonempty {x // empty q x = y}
    · obtain ⟨x⟩ := there
      have hy : y.val.val ∈ e.range := ⟨(incl x).val,(incl x).prop⟩
      have qty := card_linear_preimage_of_in_range e y.val.val hy
      rw [five] at qty
      exact (Nat.card_le_card_of_injective incl inject).trans qty.le
    · let : IsEmpty {x // empty q x = y} := ⟨fun x => there ⟨x⟩⟩
      simp
  have h20 (q : Q) (hq : q ∈ D) : Nat.card (Point q) ≤ 20 := by
    let Epre := {v : U // e v = rs q}
    let All := {x : (Set.univ : Set U) // record x.val = q}
    let add : Point q ⊕ Epre → All := Sum.elim
      (fun x => ⟨⟨x.val.val,Set.mem_univ _⟩,x.prop⟩)
      (fun x => ⟨⟨x.val,Set.mem_univ _⟩,by
        rw [← eKeep x.val,x.prop,rRecord]⟩)
    have inject : Function.Injective add := by
      intro x y he
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg (fun v : All => v.val.val) he)))
      · have eq : x.val.val = y.val := congrArg (fun v : All => v.val.val) he
        have ee : e x.val.val = rs q := (congrArg e eq).trans y.prop
        have er : r x.val.val = rs q := (rAt _).symm.trans (congrArg rs x.prop)
        exact (unequal x.val x.val (ee.trans er.symm)).elim
      · have eq : y.val.val = x.val := congrArg (fun v : All => v.val.val) he.symm
        have ee : e y.val.val = rs q := (congrArg e eq).trans x.prop
        have er : r y.val.val = rs q := (rAt _).symm.trans (congrArg rs y.prop)
        exact (unequal y.val y.val (ee.trans er.symm)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun v : All => v.val.val) he))
    have count := Nat.card_le_card_of_injective add inject
    have fullCap : Nat.card All ≤ 25 :=
      card_reachable_record_fiber_le_twenty_five record onto hU hQ Set.univ q
    have missing : Nat.card Epre = 5 :=
      (card_linear_preimage_of_in_range e (rs q) (inRange q hq)).trans five
    rw [Nat.card_sum,missing] at count
    omega
  have pairCap (q : Q) :
      Nat.card (StrictComparablePairs (nontrivialFiberFamily (readPoint q))) ≤ 160 ∧
      (q ∈ D → Nat.card (StrictComparablePairs (nontrivialFiberFamily (readPoint q))) ≤ 98) := by
    have bounds := card_proper_fiber_pairs_le_160_and_98 (readPoint q)
    by_cases hPoint : Nonempty (Point q)
    · let : Nonempty (Point q) := hPoint
      have h25 := card_reachable_record_fiber_le_twenty_five record onto hU hQ reach q
      exact ⟨bounds.1 (card_nontrivial_fiber_family_le_nineteen_of_opposite_constants (readPoint q)
        (empty q) (full q) h25 (fun x => eColor x.val) (fun x => rColor x.val) (fiveToOne q)),
        fun hq => bounds.2 (card_nontrivial_fiber_family_le_fifteen_of_opposite_constants (readPoint q)
          (empty q) (full q) (h20 q hq) (fun x => eColor x.val) (fun x => rColor x.val) (fiveToOne q))⟩
    · let : IsEmpty (nontrivialFiberFamily (readPoint q)) := ⟨fun x => hPoint ⟨x.prop.2.2.choose⟩⟩
      exact ⟨bounds.1 (by simp),fun _ => bounds.2 (by simp)⟩
  apply no_layered_ternary_cover_of_small_and_empty_fibers qCard D D0 nested smallCount absentCount
    Point readPoint (fun q _ => (pairCap q).1) (fun q hq => (pairCap q).2 hq) absent
  intro f
  obtain ⟨x,y,hrec,hl,hr⟩ := cover f
  exact ⟨record x.val,⟨⟨x,rfl⟩,hl⟩,⟨⟨y,hrec.symm⟩,hr⟩⟩

end FirstRank

end Fugue
