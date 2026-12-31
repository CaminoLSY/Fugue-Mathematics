import Fugue.Theorem.HistoricalCyclicCommonImage

namespace Fugue

private theorem finite_card_le_five_mul_range {X : Type*} [Finite X] (f : X → X)
    (hFiber : ∀ y, Nat.card {x // f x = y} ≤ 5) :
    Nat.card X ≤ 5 * Nat.card (Set.range f) := by
  classical
  let g := Set.rangeFactorization f
  let : Fintype X := Fintype.ofFinite _
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let : ∀ y : Set.range f, Fintype {x // g x = y} := fun _ => Fintype.ofFinite _
  have hbound (y : Set.range f) : Fintype.card {x // g x = y} ≤ 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective
      (fun x : {x // g x = y} => (⟨x.val, congrArg Subtype.val x.prop⟩ : {x // f x = y.val}))
      (fun _ _ he => Subtype.ext (congrArg (fun z : {x // f x = y.val} => z.val) he))).trans (hFiber y.val)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv g), Fintype.card_sigma]
  exact (Finset.sum_le_sum fun y _ => hbound y).trans_eq (by simp)

private theorem constant_ranges_and_nontrivial_card_le
    {X : Type*} [Finite X] (decode : X → Finset (Fin 9)) (lo hi : X → X)
    (hlo : ∀ x, decode (lo x) = ∅) (hhi : ∀ x, decode (hi x) = Finset.univ) :
    Nat.card (Set.range lo) + Nat.card (Set.range hi) +
      Nat.card (nontrivialFiberFamily decode) ≤ Nat.card X := by
  classical
  let n := nontrivialFiberFamily decode
  let rep (v : n) := v.prop.2.2.choose
  have hrep (v : n) : decode (rep v) = v.val := v.prop.2.2.choose_spec
  let put : (Set.range lo ⊕ Set.range hi) ⊕ n → X :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) rep
  have inject : Function.Injective put := by
    intro a b h
    rcases a with (a | a) | a <;> rcases b with (b | b) | b
    · exact congrArg (fun x => Sum.inl (Sum.inl x)) (Subtype.ext h)
    · have ea : decode a.val = ∅ := by obtain ⟨x, hx⟩ := a.prop; exact (congrArg decode hx).symm.trans (hlo x)
      have eb : decode b.val = Finset.univ := by obtain ⟨x, hx⟩ := b.prop; exact (congrArg decode hx).symm.trans (hhi x)
      have eq : (∅ : Finset (Fin 9)) = Finset.univ := ea.symm.trans ((congrArg decode h).trans eb)
      exact (by simpa using congrArg (fun s : Finset (Fin 9) => (0 : Fin 9) ∈ s) eq : False).elim
    · have ea : decode a.val = ∅ := by obtain ⟨x, hx⟩ := a.prop; exact (congrArg decode hx).symm.trans (hlo x)
      have eq : b.val = ∅ := (hrep b).symm.trans ((congrArg decode h.symm).trans ea)
      exact (by simpa [eq] using b.prop.1 : False).elim
    · have ea : decode a.val = Finset.univ := by obtain ⟨x, hx⟩ := a.prop; exact (congrArg decode hx).symm.trans (hhi x)
      have eb : decode b.val = ∅ := by obtain ⟨x, hx⟩ := b.prop; exact (congrArg decode hx).symm.trans (hlo x)
      have eq : (∅ : Finset (Fin 9)) = Finset.univ := eb.symm.trans ((congrArg decode h.symm).trans ea)
      exact (by simpa using congrArg (fun s : Finset (Fin 9) => (0 : Fin 9) ∈ s) eq : False).elim
    · exact congrArg (fun x => Sum.inl (Sum.inr x)) (Subtype.ext h)
    · have ea : decode a.val = Finset.univ := by obtain ⟨x, hx⟩ := a.prop; exact (congrArg decode hx).symm.trans (hhi x)
      exact (b.prop.2.1 ((hrep b).symm.trans ((congrArg decode h.symm).trans ea))).elim
    · have eb : decode b.val = ∅ := by obtain ⟨x, hx⟩ := b.prop; exact (congrArg decode hx).symm.trans (hlo x)
      have eq : a.val = ∅ := (hrep a).symm.trans ((congrArg decode h).trans eb)
      exact (by simpa [eq] using a.prop.1 : False).elim
    · have eb : decode b.val = Finset.univ := by obtain ⟨x, hx⟩ := b.prop; exact (congrArg decode hx).symm.trans (hhi x)
      exact (a.prop.2.1 ((hrep a).symm.trans ((congrArg decode h).trans eb))).elim
    · exact congrArg Sum.inr (Subtype.ext ((hrep a).symm.trans ((congrArg decode h).trans (hrep b))))
  have counts := Nat.card_le_card_of_injective put inject
  rw [Nat.card_sum, Nat.card_sum] at counts
  exact counts

/-- Two constant actions each with fibers of size at most five leave at most
fifteen distinct nonconstant labels in a twenty-five-point binary fiber. -/
theorem card_nontrivial_fiber_family_le_fifteen_of_two_constant_five_fibers
    {X : Type*} [Finite X] (decode : X → Finset (Fin 9)) (lo hi : X → X)
    (h25 : Nat.card X ≤ 25)
    (hlo : ∀ x, decode (lo x) = ∅) (hhi : ∀ x, decode (hi x) = Finset.univ)
    (flo : ∀ y, Nat.card {x // lo x = y} ≤ 5) (fhi : ∀ y, Nat.card {x // hi x = y} ≤ 5) :
    Nat.card (nontrivialFiberFamily decode) ≤ 15 := by
  have counts := constant_ranges_and_nontrivial_card_le decode lo hi hlo hhi
  have mlo := finite_card_le_five_mul_range lo flo
  have mhi := finite_card_le_five_mul_range hi fhi
  omega

/-- One five-to-one constant map and a second constant color leave at most
nineteen distinct nonconstant labels in each occupied binary fiber. -/
theorem card_nontrivial_fiber_family_le_nineteen_of_opposite_constants
    {X : Type*} [Finite X] [Nonempty X] (decode : X → Finset (Fin 9))
    (lo hi : X → X) (h25 : Nat.card X ≤ 25)
    (hlo : ∀ x, decode (lo x) = ∅) (hhi : ∀ x, decode (hi x) = Finset.univ)
    (flo : ∀ y, Nat.card {x // lo x = y} ≤ 5) :
    Nat.card (nontrivialFiberFamily decode) ≤ 19 := by
  have counts := constant_ranges_and_nontrivial_card_le decode lo hi hlo hhi
  have mlo := finite_card_le_five_mul_range lo flo
  let : Nonempty (Set.range hi) := inferInstance
  have mhi := Nat.card_pos (α := Set.range hi)
  omega

/-- With five fewer reachable points, the same two constant colors leave
at most fifteen distinct nonconstant labels. -/
theorem card_nontrivial_fiber_family_le_fifteen_of_opposite_constants
    {X : Type*} [Finite X] [Nonempty X] (decode : X → Finset (Fin 9))
    (lo hi : X → X) (h20 : Nat.card X ≤ 20)
    (hlo : ∀ x, decode (lo x) = ∅) (hhi : ∀ x, decode (hi x) = Finset.univ)
    (flo : ∀ y, Nat.card {x // lo x = y} ≤ 5) :
    Nat.card (nontrivialFiberFamily decode) ≤ 15 := by
  have counts := constant_ranges_and_nontrivial_card_le decode lo hi hlo hhi
  have mlo := finite_card_le_five_mul_range lo flo
  let : Nonempty (Set.range hi) := inferInstance
  have mhi := Nat.card_pos (α := Set.range hi)
  omega

/-- Summing the available strict inclusion pairs over the record cells
bounds any ternary cover by matched binary endpoints. -/
theorem card_ternary_cover_le_of_strict_pair_capacity
    {Q : Type*} [Fintype Q]
    (Point : Q → Type*) [∀ q, Finite (Point q)]
    (decode : ∀ q, Point q → Finset (Fin 9)) (capacity : Q → ℕ)
    (small : ∀ q, Nat.card (StrictComparablePairs (nontrivialFiberFamily (decode q))) ≤ capacity q)
    (cover : ∀ f : NineTernarySurjections, ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (decode q)) :
    Nat.card NineTernarySurjections ≤ ∑ q, capacity q := by
  classical
  let select (f : NineTernarySurjections) := (cover f).choose
  let cell (q : Q) := {f : NineTernarySurjections // select f = q}
  let : ∀ q, Fintype (cell q) := fun _ => Fintype.ofFinite _
  have cellBound (q : Q) : Fintype.card (cell q) ≤ capacity q := by
    let family := nontrivialFiberFamily (decode q)
    have endIn (f : cell q) : ternaryLowerEndpoint f.val.val ∈ family ∧
        ternaryUpperEndpoint f.val.val ∈ family := by
      have hfit := (cover f.val).choose_spec
      change ternaryLowerEndpoint f.val.val ∈ Set.range (decode (select f.val)) ∧
        ternaryUpperEndpoint f.val.val ∈ Set.range (decode (select f.val)) at hfit
      rw [f.prop] at hfit
      obtain ⟨hLn, hLp, hUn, hUp⟩ := ternary_endpoints_proper f.val.prop
      exact ⟨⟨hLn, hLp, hfit.1⟩, ⟨hUn, hUp, hfit.2⟩⟩
    let pairs : cell q → StrictComparablePairs family := fun f =>
      ⟨(⟨_, (endIn f).1⟩, ⟨_, (endIn f).2⟩), ternary_endpoints_strict f.val.prop⟩
    have inj : Function.Injective pairs := by
      intro f g h
      have hp := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (ternary_endpoints_determine
        (congrArg (fun p : family × family => p.1.val) hp)
        (congrArg (fun p : family × family => p.2.val) hp)))
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective pairs inj).trans (small q)
  let : Fintype NineTernarySurjections := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := NineTernarySurjections)]
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv select), Fintype.card_sigma]
  exact Finset.sum_le_sum fun q _ => cellBound q

/-- Matched proper endpoints constrain the overall ternary capacity by the
number of cells and the unordered pairs per cell. -/
theorem card_ternary_cover_le_of_binary_fiber_bound
    {Q : Type*} [Finite Q] (n : ℕ)
    (Point : Q → Type*) [∀ q, Finite (Point q)]
    (decode : ∀ q, Point q → Finset (Fin 9))
    (small : ∀ q, Nat.card (nontrivialFiberFamily (decode q)) ≤ n)
    (cover : ∀ f : NineTernarySurjections, ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (decode q)) :
    Nat.card NineTernarySurjections ≤ Nat.card Q * n.choose 2 := by
  classical
  let : Fintype Q := Fintype.ofFinite _
  have perCell (q : Q) :
      Nat.card (StrictComparablePairs (nontrivialFiberFamily (decode q))) ≤ n.choose 2 := by
    let family := nontrivialFiberFamily (decode q)
    let rank (s : family) : Fin 10 := ⟨s.val.card, (Finset.card_le_univ _).trans_lt (by decide)⟩
    have hstrict {s t : family} (hst : s < t) : rank s ≠ rank t := by
      intro he
      exact (Finset.card_lt_card hst).ne (congrArg Fin.val he)
    have pairsBound := card_strict_pairs_add_card_le_choose_add_rank_range rank @hstrict
    have rankBound := Nat.card_le_card_of_surjective (Set.rangeFactorization rank)
      Set.rangeFactorization_surjective
    have chosen : (Nat.card family).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (small q)
    change Nat.card (StrictComparablePairs family) ≤ n.choose 2
    omega
  have cap := card_ternary_cover_le_of_strict_pair_capacity Point decode
    (fun _ => n.choose 2) perCell cover
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] using cap

/-- Matching proper endpoints in one of 125 fibers with at most 15
nontrivial subsets could encode only 13,125 ternary surjections. -/
theorem no_ternary_cover_with_fifteen_nontrivial_subsets
    {Q : Type*} [Finite Q] (hQ : Nat.card Q = 125)
    (Point : Q → Type*) [∀ q, Finite (Point q)]
    (decode : ∀ q, Point q → Finset (Fin 9))
    (small : ∀ q, Nat.card (nontrivialFiberFamily (decode q)) ≤ 15)
    (cover : ∀ f : NineTernarySurjections, ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (decode q)) : False := by
  have cap := card_ternary_cover_le_of_binary_fiber_bound 15 Point decode small cover
  rw [hQ] at cap
  have least := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  have arith : 125 * (15 : ℕ).choose 2 = 13125 := by decide
  omega

section Idempotent

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- A quotient-preserving operation of no more than the quotient rank is
already a projection. -/
theorem idempotent_of_quotient_identity_of_equal_rank
    (t : Module.End K W) (J : Submodule K W)
    (eqRank : Module.finrank K t.range = Module.finrank K (W ⧸ J))
    (preserve : ∀ x, J.mkQ (t x) = J.mkQ x) : IsIdempotentElem t := by
  let record := J.mkQ.comp t.range.subtype
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨x, rfl⟩ := J.mkQ_surjective q
    exact ⟨⟨t x, LinearMap.mem_range_self t x⟩, preserve x⟩
  have inject := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqRank).mpr onto
  apply LinearMap.ext
  intro x
  let u := t.rangeRestrict (t x)
  let v := t.rangeRestrict x
  have he : record u = record v := preserve (t x)
  exact congrArg (fun w : t.range => w.val) (inject he)

end Idempotent



section OppositeSection

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {U Q : Type*} [AddCommGroup U] [Module Z5 U] [FiniteDimensional Z5 U] [Finite U]
variable [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q] [Finite Q]

/-- A rank-three, record-preserving constant of one color rules out an
idempotent rank-four constant of the opposite color when every ternary
surjection has its two matching binary endpoints. -/
theorem no_rank_four_opposite_constant_projection
    (record : U →ₗ[Z5] Q) (onto : Function.Surjective record)
    (hU : Module.finrank Z5 U = 5) (hQ : Module.finrank Z5 Q = 3)
    (e r : Module.End Z5 U) (he : IsIdempotentElem e)
    (he4 : Module.finrank Z5 e.range = 4) (hr3 : Module.finrank Z5 r.range = 3)
    (eKeep : ∀ x, record (e x) = record x) (rKeep : ∀ x, record (r x) = record x)
    (reach : Set U) (decode : reach → Finset (Fin 9))
    (eReach : ∀ x : reach, e x.val ∈ reach) (rReach : ∀ x : reach, r x.val ∈ reach)
    (eColor : ∀ x : reach, decode ⟨e x.val, eReach x⟩ = ∅)
    (rColor : ∀ x : reach, decode ⟨r x.val, rReach x⟩ = Finset.univ)
    (cover : ∀ f : NineTernarySurjections, ∃ x y : reach,
      record x.val = record y.val ∧ decode x = ternaryLowerEndpoint f.val ∧
        decode y = ternaryUpperEndpoint f.val) : False := by
  classical
  let res := record.comp r.range.subtype
  have resOnto : Function.Surjective res := by
    intro q
    obtain ⟨x, rfl⟩ := onto q
    exact ⟨⟨r x, LinearMap.mem_range_self r x⟩, rKeep x⟩
  have dims : Module.finrank Z5 r.range = Module.finrank Z5 Q := hr3.trans hQ.symm
  have resInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr resOnto
  let equivalence := LinearEquiv.ofBijective res ⟨resInj, resOnto⟩
  let opposite := r.range.subtype.comp equivalence.symm.toLinearMap
  have oppositeApply (x : U) : opposite (record x) = r x := by
    let rx : r.range := ⟨r x, LinearMap.mem_range_self r x⟩
    have h : equivalence.symm (record x) = rx := by
      apply equivalence.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (rKeep x).symm
    exact congrArg (fun z : r.range => z.val) h
  let gap := (e - 1).comp opposite
  have hRange : gap.range ≤ e.ker := by
    rintro _ ⟨q, rfl⟩
    apply LinearMap.mem_ker.mpr
    change e (e (opposite q) - opposite q) = 0
    have vEq := congrArg (fun f : Module.End Z5 U => f (opposite q)) he
    change e (e (opposite q)) = e (opposite q) at vEq
    rw [map_sub, vEq, sub_self]
  have hEker := e.finrank_range_add_finrank_ker
  rw [he4,hU] at hEker
  have hEkerOne : Module.finrank Z5 e.ker = 1 := by omega
  have hRank : Module.finrank Z5 gap.range ≤ 1 :=
    (Submodule.finrank_mono hRange).trans hEkerOne.le
  have hk := gap.finrank_range_add_finrank_ker
  rw [hQ] at hk
  have two : 2 ≤ Module.finrank Z5 gap.ker := by omega
  let : Fintype gap.ker := Fintype.ofFinite _
  have hExcluded : 25 ≤ Nat.card gap.ker := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) two
  let Good := {q : Q // gap q ≠ 0}
  have split := Nat.card_congr (Equiv.sumCompl (fun q : Q => gap q = 0))
  change Nat.card (gap.ker ⊕ Good) = Nat.card Q at split
  have qCard : Nat.card Q = 125 := by
    let : Fintype Q := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card,hQ]
    decide
  rw [Nat.card_sum,qCard] at split
  have hGood : Nat.card Good ≤ 100 := by omega
  have present (x : reach) : gap (record x.val) ≠ 0 := by
    intro hzero
    change e (opposite (record x.val)) - opposite (record x.val) = 0 at hzero
    rw [oppositeApply] at hzero
    let xR : reach := ⟨r x.val, rReach x⟩
    have eq : (⟨e xR.val,eReach xR⟩ : reach) = xR := Subtype.ext (sub_eq_zero.mp hzero)
    have labels := congrArg decode eq
    change decode ⟨e xR.val,eReach xR⟩ = decode ⟨r x.val,rReach x⟩ at labels
    rw [eColor,rColor] at labels
    have mem := Finset.mem_univ (0 : Fin 9)
    rw [← labels] at mem
    exact Finset.notMem_empty _ mem
  let Point (q : Good) := {x : reach // record x.val = q.val}
  let : ∀ q : Good, Finite (Point q) := fun _ => inferInstanceAs (Finite {x : reach // _})
  let decodePoint (q : Good) (x : Point q) := decode x.val
  let empty (q : Good) (x : Point q) : Point q :=
    ⟨⟨e x.val.val,eReach x.val⟩,(eKeep x.val.val).trans x.prop⟩
  let full (q : Good) (x : Point q) : Point q :=
    ⟨⟨r x.val.val,rReach x.val⟩,(rKeep x.val.val).trans x.prop⟩
  have covers (f : NineTernarySurjections) : ∃ q : Good,
      ternaryLowerEndpoint f.val ∈ Set.range (decodePoint q) ∧
      ternaryUpperEndpoint f.val ∈ Set.range (decodePoint q) := by
    obtain ⟨x,y,eq,hx,hy⟩ := cover f
    exact ⟨⟨record x.val,present x⟩,⟨⟨x,rfl⟩,hx⟩,⟨⟨y,eq.symm⟩,hy⟩⟩
  let : Fintype e.ker := Fintype.ofFinite _
  have five : Nat.card e.ker = 5 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card,hEkerOne]
    decide
  have small (q : Good) : Nat.card (nontrivialFiberFamily (decodePoint q)) ≤ 19 := by
    by_cases hPoint : Nonempty (Point q)
    · let : Nonempty (Point q) := hPoint
      apply card_nontrivial_fiber_family_le_nineteen_of_opposite_constants
        (decodePoint q) (empty q) (full q)
        (card_reachable_record_fiber_le_twenty_five record onto hU hQ reach q.val)
        (fun x => eColor x.val) (fun x => rColor x.val)
      intro y
      let Fiber := {x // empty q x = y}
      by_cases hFiber : Nonempty Fiber
      · obtain ⟨anchor⟩ := hFiber
        let diff (x : Fiber) : e.ker := ⟨x.val.val.val - anchor.val.val.val, by
          apply LinearMap.mem_ker.mpr
          rw [map_sub]
          have eq := congrArg (fun p : Point q => p.val.val) (x.prop.trans anchor.prop.symm)
          exact sub_eq_zero.mpr eq⟩
        have inject : Function.Injective diff := by
          intro x z eq
          have hv := congrArg (fun w : e.ker => w.val) eq
          exact Subtype.ext (Subtype.ext (Subtype.ext (sub_left_injective hv)))
        exact (Nat.card_le_card_of_injective diff inject).trans (le_of_eq five)
      · let : IsEmpty Fiber := ⟨fun x => hFiber ⟨x⟩⟩
        change Nat.card Fiber ≤ 5
        simp
    · let : IsEmpty (nontrivialFiberFamily (decodePoint q)) :=
        ⟨fun x => hPoint ⟨x.prop.2.2.choose⟩⟩
      simp
  have hcap := card_ternary_cover_le_of_binary_fiber_bound 19 Point decodePoint small covers
  have hchoose : (19 : ℕ).choose 2 = 171 := by decide
  rw [hchoose] at hcap
  have hmin := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega

end OppositeSection

end Fugue
