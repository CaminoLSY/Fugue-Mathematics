import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sum
import Fugue.Theorem.HistoricalPairOrbit

namespace Fugue

/-- Strict comparable pairs carry the smaller element first. -/
abbrev StrictComparablePairs (X : Type*) [PartialOrder X] :=
  {p : X × X // p.1 < p.2}

private abbrev OffDiagonalPairs (X : Type*) := {p : Sym2 X // ¬p.IsDiag}

private instance {X : Type*} [Finite X] : Finite (OffDiagonalPairs X) := by
  let : Finite (Sym2 X) := Finite.of_surjective _ Sym2.mk_surjective
  infer_instance

private def strictPairsToUnordered (X : Type*) [PartialOrder X] :
    StrictComparablePairs X ↪ OffDiagonalPairs X where
  toFun p := ⟨s(p.val.1, p.val.2), fun h => (ne_of_lt p.prop) (Sym2.mk_isDiag_iff.mp h)⟩
  inj' := by
    intro p q h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with hsame | hswap
    · exact Subtype.ext (Prod.ext hsame.1 hsame.2)
    · exact (lt_asymm p.prop (hswap.1 ▸ hswap.2 ▸ q.prop)).elim

/-- Within each occupied rank, pair each nonrepresentative with a selected
representative. These distinct equal-rank pairs use slots unavailable to strict
comparable pairs. Representatives use one extra slot per rank. -/
theorem card_strict_pairs_add_card_le_choose_add_rank_range {X R : Type*}
    [PartialOrder X] [Finite X] [Finite R] (rank : X → R)
    (hstrict : ∀ {x y}, x < y → rank x ≠ rank y) :
    Nat.card (StrictComparablePairs X) + Nat.card X ≤
      (Nat.card X).choose 2 + Nat.card (Set.range rank) := by
  classical
  let level := Set.rangeFactorization rank
  obtain ⟨rep, hrep⟩ := (Set.rangeFactorization_surjective (f := rank)).hasRightInverse
  have hlevel (r : Set.range rank) : level (rep r) = r := hrep r
  let small := strictPairsToUnordered X
  let loose (x : X) : OffDiagonalPairs X ⊕ Set.range rank :=
    if h : x = rep (level x) then Sum.inr (level x)
    else Sum.inl ⟨s(x, rep (level x)), fun hdiag => h (Sym2.mk_isDiag_iff.mp hdiag)⟩
  have looseRep (x : X) (h : x = rep (level x)) : loose x = Sum.inr (level x) := by
    dsimp only [loose]
    rw [dite_eq_left h]
  have looseOther (x : X) (h : x ≠ rep (level x)) :
      loose x = Sum.inl ⟨s(x, rep (level x)), fun hdiag => h (Sym2.mk_isDiag_iff.mp hdiag)⟩ := by
    dsimp only [loose]
    rw [dite_eq_right h]
  have hloose : Function.Injective loose := by
    intro x y hxy
    by_cases hx : x = rep (level x) <;> by_cases hy : y = rep (level y)
    · rw [looseRep x hx, looseRep y hy] at hxy
      have he := Sum.inr.inj hxy
      exact hx.trans ((congrArg rep he).trans hy.symm)
    · rw [looseRep x hx, looseOther y hy] at hxy
      contradiction
    · rw [looseOther x hx, looseRep y hy] at hxy
      contradiction
    · rw [looseOther x hx, looseOther y hy] at hxy
      have he : s(x, rep (level x)) = s(y, rep (level y)) :=
        congrArg Subtype.val (Sum.inl.inj hxy)
      rcases Sym2.eq_iff.mp he with hsame | hswap
      · exact hsame.1
      · have hs : level x = level y := (congrArg level hswap.1).trans (hlevel _)
        exact (hx (hswap.1.trans (congrArg rep hs.symm))).elim
  have hsep (p : StrictComparablePairs X) (x : X) : Sum.inl (small p) ≠ loose x := by
    by_cases hx : x = rep (level x)
    · rw [looseRep x hx]
      exact Sum.inl_ne_inr
    · rw [looseOther x hx]
      intro he
      have he' : s(p.val.1, p.val.2) = s(x, rep (level x)) :=
        congrArg Subtype.val (Sum.inl.inj he)
      have hsame_rank : level p.val.1 = level p.val.2 := by
        rcases Sym2.eq_iff.mp he' with hsame | hswap
        · rw [hsame.1, hsame.2, hlevel]
        · rw [hswap.1, hswap.2, hlevel]
      exact hstrict p.prop (congrArg Subtype.val hsame_rank)
  let encode : StrictComparablePairs X ⊕ X → OffDiagonalPairs X ⊕ Set.range rank :=
    Sum.elim (fun p => Sum.inl (small p)) loose
  have hinj : Function.Injective encode := by
    intro p q he
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        change Sum.inl (small p) = Sum.inl (small q) at he
        exact congrArg Sum.inl (small.injective (Sum.inl.inj he))
      | inr q => exact (hsep p q he).elim
    | inr p =>
      cases q with
      | inl q => exact (hsep q p he.symm).elim
      | inr q => exact congrArg Sum.inr (hloose he)
  simpa [Nat.card_sum, Sym2.natCard_subtype_not_diag] using
    Nat.card_le_card_of_injective encode hinj

/-- Any finite ranked poset with at most 23 objects and eight ranks has at most
238 strict comparable pairs. -/
theorem card_strict_pairs_le_two_hundred_thirty_eight {X : Type*}
    [PartialOrder X] [Finite X] (rank : X → Fin 8)
    (hstrict : ∀ {x y}, x < y → rank x ≠ rank y)
    (hsize : Nat.card X ≤ 23) :
    Nat.card (StrictComparablePairs X) ≤ 238 := by
  by_cases h23 : Nat.card X = 23
  · have hbound := card_strict_pairs_add_card_le_choose_add_rank_range rank hstrict
    have hrank : Nat.card (Set.range rank) ≤ 8 := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (Subtype.val : Set.range rank → Fin 8)
        Subtype.val_injective
    rw [h23] at hbound
    rw [show Nat.choose 23 2 = 253 by decide] at hbound
    omega
  · have h22 : Nat.card X ≤ 22 := by omega
    have hbound := Nat.card_le_card_of_injective (strictPairsToUnordered X)
      (strictPairsToUnordered X).injective
    rw [Sym2.natCard_subtype_not_diag] at hbound
    have hchoose := Nat.choose_le_choose 2 h22
    rw [show Nat.choose 22 2 = 231 by decide] at hchoose
    omega

/-- A family of at most 23 proper nonempty subsets of nine inputs has a
238-slot code for all of its strict inclusion pairs. -/
noncomputable def properNineSubsetPairCode
    (family : Set (Finset (Fin 9)))
    (hproper : ∀ s ∈ family, s.Nonempty ∧ s ≠ Finset.univ)
    (hsize : Nat.card family ≤ 23) :
    StrictComparablePairs family ↪ Fin 238 := by
  let rank (s : family) : Fin 8 := ⟨s.val.card - 1, by
    have hne := Finset.card_pos.mpr (hproper s.val s.prop).1
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ s.val, (hproper s.val s.prop).2⟩)
    simp at hlt
    omega⟩
  have hstrict {s t : family} (h : s < t) : rank s ≠ rank t := by
    intro he
    have hcard : s.val.card - 1 = t.val.card - 1 := congrArg Fin.val he
    have hlt := Finset.card_lt_card (show s.val ⊂ t.val from h)
    have hs := Finset.card_pos.mpr (hproper s.val s.prop).1
    omega
  have hcap := card_strict_pairs_le_two_hundred_thirty_eight rank (@hstrict) hsize
  classical
  let : Fintype (StrictComparablePairs family) := Fintype.ofFinite _
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    simpa only [Nat.card_eq_fintype_card] using hcap))

/-- The first isolated label of a ternary transformation. -/
def ternaryLowerEndpoint (f : Fin 9 → Fin 3) : Finset (Fin 9) :=
  Finset.univ.filter fun i => f i = 0

/-- The complement of the second isolated label of a ternary transformation. -/
def ternaryUpperEndpoint (f : Fin 9 → Fin 3) : Finset (Fin 9) :=
  Finset.univ.filter fun i => f i ≠ 1

/-- Realizing all three labels makes the endpoints strictly nested. -/
theorem ternary_endpoints_strict {f : Fin 9 → Fin 3} (hf : Function.Surjective f) :
    ternaryLowerEndpoint f ⊂ ternaryUpperEndpoint f := by
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    simp [ternaryLowerEndpoint] at hi
    simp [ternaryUpperEndpoint, hi]
  · intro heq
    obtain ⟨i, hi⟩ := hf 2
    have hmem : i ∈ ternaryUpperEndpoint f := by simp [ternaryUpperEndpoint, hi]
    rw [← heq] at hmem
    simp [ternaryLowerEndpoint, hi] at hmem

/-- The ordered endpoint pair identifies the ternary transformation pointwise. -/
theorem ternary_endpoints_determine {f g : Fin 9 → Fin 3}
    (hlower : ternaryLowerEndpoint f = ternaryLowerEndpoint g)
    (hupper : ternaryUpperEndpoint f = ternaryUpperEndpoint g) : f = g := by
  funext i
  have h0 : f i = 0 ↔ g i = 0 := by
    have eq := congrArg (fun s : Finset (Fin 9) => i ∈ s) hlower
    simpa [ternaryLowerEndpoint] using eq.to_iff
  have h1 : f i ≠ 1 ↔ g i ≠ 1 := by
    have eq := congrArg (fun s : Finset (Fin 9) => i ∈ s) hupper
    simpa [ternaryUpperEndpoint] using eq.to_iff
  by_cases hf0 : f i = 0
  · exact hf0.trans (h0.mp hf0).symm
  by_cases hf1 : f i = 1
  · have hg1 : g i = 1 := not_not.mp (fun hg1 => (h1.mpr hg1) hf1)
    exact hf1.trans hg1.symm
  have hg0 : g i ≠ 0 := fun h => hf0 (h0.mpr h)
  have hg1 : g i ≠ 1 := h1.mp hf1
  omega

/-- Both isolated endpoints of a ternary surjection are proper and nonempty. -/
theorem ternary_endpoints_proper {f : Fin 9 → Fin 3} (hf : Function.Surjective f) :
    (ternaryLowerEndpoint f).Nonempty ∧ ternaryLowerEndpoint f ≠ Finset.univ ∧
    (ternaryUpperEndpoint f).Nonempty ∧ ternaryUpperEndpoint f ≠ Finset.univ := by
  obtain ⟨i, hi⟩ := hf 0
  obtain ⟨j, hj⟩ := hf 1
  have hlow (h : ternaryLowerEndpoint f = Finset.univ) : False := by
    have hmem : j ∈ ternaryLowerEndpoint f := h.symm ▸ Finset.mem_univ j
    simp [ternaryLowerEndpoint, hj] at hmem
  have hhigh (h : ternaryUpperEndpoint f = Finset.univ) : False := by
    have hmem : j ∈ ternaryUpperEndpoint f := h.symm ▸ Finset.mem_univ j
    simp [ternaryUpperEndpoint, hj] at hmem
  exact ⟨⟨i, by simp [ternaryLowerEndpoint, hi]⟩, hlow,
    ⟨i, by simp [ternaryUpperEndpoint, hi]⟩, hhigh⟩

/-- The nonconstant binary subsets realized by points in one fiber. -/
def nontrivialFiberFamily {X : Type*} (decode : X → Finset (Fin 9)) : Set (Finset (Fin 9)) :=
  {s | s.Nonempty ∧ s ≠ Finset.univ ∧ s ∈ Set.range decode}

/-- Two distinct constant semantics consume two slots among at most 25 points. -/
theorem card_nontrivialFiberFamily_le_twenty_three {X : Type*} [Finite X]
    (decode : X → Finset (Fin 9)) (hsize : Nat.card X ≤ 25)
    (hempty : ∅ ∈ Set.range decode) (hfull : Finset.univ ∈ Set.range decode) :
    Nat.card (nontrivialFiberFamily decode) ≤ 23 := by
  let constants : Bool → Set.range decode := fun b =>
    match b with
    | false => ⟨∅, hempty⟩
    | true => ⟨Finset.univ, hfull⟩
  have hne : (∅ : Finset (Fin 9)) ≠ Finset.univ := by
    intro he
    have hmem := Finset.mem_univ (0 : Fin 9)
    rw [← he] at hmem
    simp at hmem
  have hconst : Function.Injective constants := by
    intro b c he
    have hv := congrArg Subtype.val he
    cases b <;> cases c
    · rfl
    · exact (hne hv).elim
    · exact (hne hv.symm).elim
    · rfl
  let proper : nontrivialFiberFamily decode → Set.range decode :=
    fun s => ⟨s.val, s.prop.2.2⟩
  have hsep (s : nontrivialFiberFamily decode) (b : Bool) : proper s ≠ constants b := by
    intro he
    cases b with
    | false =>
      have hv : s.val = ∅ := congrArg Subtype.val he
      have hn := s.prop.1
      simp [hv] at hn
    | true => exact s.prop.2.1 (congrArg Subtype.val he)
  let put : nontrivialFiberFamily decode ⊕ Bool → Set.range decode :=
    Sum.elim proper constants
  have hinj : Function.Injective put := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change proper x = proper y at he
        have hv : x.val = y.val := congrArg (fun z : Set.range decode => z.val) he
        exact congrArg Sum.inl (Subtype.ext hv)
      | inr y => exact (hsep x y he).elim
    | inr x =>
      cases y with
      | inl y => exact (hsep y x he.symm).elim
      | inr y => exact congrArg Sum.inr (hconst he)
  have hused := Nat.card_le_card_of_injective put hinj
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hused
  have hrange := Nat.card_le_card_of_surjective (Set.rangeFactorization decode)
    Set.rangeFactorization_surjective
  omega

/-- Per-fiber coding of ternary surjections from the two isolated endpoints. -/
noncomputable def ternaryFiberCode
    (family : Set (Finset (Fin 9)))
    (hproper : ∀ s ∈ family, s.Nonempty ∧ s ≠ Finset.univ)
    (hsize : Nat.card family ≤ 23)
    (fits : (Fin 9 → Fin 3) → Prop)
    (endpoints : ∀ f, Function.Surjective f → fits f →
      ternaryLowerEndpoint f ∈ family ∧ ternaryUpperEndpoint f ∈ family) :
    {f : Fin 9 → Fin 3 // Function.Surjective f ∧ fits f} ↪ Fin 238 := by
  let pairs : {f : Fin 9 → Fin 3 // Function.Surjective f ∧ fits f} ↪ StrictComparablePairs family :=
    { toFun := fun f =>
        ⟨(⟨ternaryLowerEndpoint f.val, (endpoints f.val f.prop.1 f.prop.2).1⟩,
          ⟨ternaryUpperEndpoint f.val, (endpoints f.val f.prop.1 f.prop.2).2⟩),
          ternary_endpoints_strict f.prop.1⟩
      inj' := by
        intro f g heq
        have hp := congrArg Subtype.val heq
        apply Subtype.ext
        exact ternary_endpoints_determine
          (congrArg (fun p : family × family => p.1.val) hp)
          (congrArg (fun p : family × family => p.2.val) hp) }
  exact pairs.trans (properNineSubsetPairCode family hproper hsize)

/-- Per-fiber code starting from the actual bounded point set and binary decoder. -/
noncomputable def ternaryCodeFromBinaryFiber {X : Type*} [Finite X]
    (decode : X → Finset (Fin 9)) (hsize : Nat.card X ≤ 25)
    (hempty : ∅ ∈ Set.range decode) (hfull : Finset.univ ∈ Set.range decode)
    (fits : (Fin 9 → Fin 3) → Prop)
    (endpoints : ∀ f, fits f →
      ternaryLowerEndpoint f ∈ Set.range decode ∧ ternaryUpperEndpoint f ∈ Set.range decode) :
    {f : Fin 9 → Fin 3 // Function.Surjective f ∧ fits f} ↪ Fin 238 := by
  apply ternaryFiberCode (nontrivialFiberFamily decode) (fun _ h => ⟨h.1, h.2.1⟩)
    (card_nontrivialFiberFamily_le_twenty_three decode hsize hempty hfull) fits
  intro f hsurj hfits
  obtain ⟨hlne, hlproper, hune, huproper⟩ := ternary_endpoints_proper hsurj
  obtain ⟨hl, hu⟩ := endpoints f hfits
  exact ⟨⟨hlne, hlproper, hl⟩, ⟨hune, huproper, hu⟩⟩

/-- Surjective semantics on nine inputs and three labels. -/
abbrev NineTernarySurjections := {f : Fin 9 → Fin 3 // Function.Surjective f}

private noncomputable def omitLabelCode (label : Fin 3) :
    {f : Fin 9 → Fin 3 // ∀ i, f i ≠ label} ↪ Fin 512 := by
  let restricted : {f : Fin 9 → Fin 3 // ∀ i, f i ≠ label} ≃
      (Fin 9 → {i : Fin 3 // i ≠ label}) :=
    { toFun := fun f i => ⟨f.val i, f.prop i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htwo : Fintype.card {i : Fin 3 // i ≠ label} = 2 := by
    rw [Fintype.card_subtype_compl (· = label), Fintype.card_subtype_eq]
    decide
  have hcap : Fintype.card (Fin 9 → {i : Fin 3 // i ≠ label}) = 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, htwo]
    decide
  exact restricted.toEmbedding.trans (Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin] using hcap)).toEmbedding

/-- A union bound already gives more surjections than 75 fibers of 241 slots. -/
theorem card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven :
    18147 ≤ Nat.card NineTernarySurjections := by
  classical
  let failed := {f : Fin 9 → Fin 3 // ¬ Function.Surjective f}
  have omitted (f : failed) : ∃ label : Fin 3, ∀ i, f.val i ≠ label := by
    simpa only [Function.Surjective, not_forall, not_exists] using f.prop
  let first (f : failed) := (omitted f).choose
  let second (f : failed) := (omitLabelCode (first f)) ⟨f.val, (omitted f).choose_spec⟩
  let encode : failed → Fin 3 × Fin 512 := fun f => (first f, second f)
  have hinj : Function.Injective encode := by
    intro f g he
    have hlabel : first f = first g := congrArg Prod.fst he
    have hslot : second f = second g := congrArg Prod.snd he
    have heq (label : Fin 3) (hl : label = first g) :
        (omitLabelCode label) ⟨g.val, hl.symm ▸ (omitted g).choose_spec⟩ = second g := by
      subst label
      rfl
    rw [← heq (first f) hlabel] at hslot
    have hfun : f.val = g.val :=
      congrArg (fun t : {candidate : Fin 9 → Fin 3 // ∀ i, candidate i ≠ first f} => t.val)
        ((omitLabelCode (first f)).injective hslot)
    exact Subtype.ext hfun
  have hfailed := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hfailed
  have hall := Nat.card_congr (Equiv.sumCompl
    (fun f : Fin 9 → Fin 3 => Function.Surjective f))
  change Nat.card (NineTernarySurjections ⊕ failed) = Nat.card (Fin 9 → Fin 3) at hall
  rw [Nat.card_sum] at hall
  have hsize : Nat.card (Fin 9 → Fin 3) = 19683 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    decide
  omega

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- If each ternary surjection has matching endpoints in one pair fiber, and
those endpoints can be transported together along quotient orbits, the
three-dimensional quotient automorphism is the identity. -/
theorem three_dimensional_pair_action_identity_from_binary_fibers
    {Q : Type*} [AddCommGroup Q] [Module (ZMod 5) Q]
    [FiniteDimensional (ZMod 5) Q] [Finite Q]
    (hdim : Module.finrank (ZMod 5) Q = 3) (move : Q ≃ₗ[ZMod 5] Q)
    (Point : Q → Type*) [∀ q, Finite (Point q)]
    (decode : ∀ q, Point q → Finset (Fin 9))
    (h25 : ∀ q, Nat.card (Point q) ≤ 25)
    (constants : ∀ q, Nonempty (Point q) →
      ∅ ∈ Set.range (decode q) ∧ Finset.univ ∈ Set.range (decode q))
    (cover : ∀ f : NineTernarySurjections, ∃ q,
      ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
        ternaryUpperEndpoint f.val ∈ Set.range (decode q))
    (transport : ∀ (f : NineTernarySurjections) q (g : Subgroup.zpowers move.toEquiv),
      (ternaryLowerEndpoint f.val ∈ Set.range (decode q) ∧
        ternaryUpperEndpoint f.val ∈ Set.range (decode q)) →
      ternaryLowerEndpoint f.val ∈ Set.range (decode (g • q)) ∧
        ternaryUpperEndpoint f.val ∈ Set.range (decode (g • q))) :
    move = LinearEquiv.refl (ZMod 5) Q := by
  classical
  let fits (f : Fin 9 → Fin 3) (q : Q) :=
    ternaryLowerEndpoint f ∈ Set.range (decode q) ∧ ternaryUpperEndpoint f ∈ Set.range (decode q)
  let cell : ∀ q : Q, {f : NineTernarySurjections // fits f.val q} ↪ Fin 238 := by
    intro q
    by_cases hq : Nonempty (Point q)
    · let wrap : {f : NineTernarySurjections // fits f.val q} ↪
          {f : Fin 9 → Fin 3 // Function.Surjective f ∧ fits f q} :=
        { toFun := fun f => ⟨f.val.val, f.val.prop, f.prop⟩
          inj' := by
            intro f g he
            have hfun : f.val.val = g.val.val :=
              congrArg (fun t : {f : Fin 9 → Fin 3 // Function.Surjective f ∧ fits f q} => t.val) he
            exact Subtype.ext (Subtype.ext hfun) }
      exact wrap.trans (ternaryCodeFromBinaryFiber (decode q) (h25 q)
        (constants q hq).1 (constants q hq).2 (fun f => fits f q) (fun _ hf => hf))
    · have impossible (f : {f : NineTernarySurjections // fits f.val q}) : False := by
        obtain ⟨x, _⟩ := f.prop.1
        exact hq ⟨x⟩
      exact ⟨fun f => (impossible f).elim, fun f _ _ => (impossible f).elim⟩
  let encode := orbit_normalized_fiber_embedding
    (G := Subgroup.zpowers move.toEquiv) (fun (f : NineTernarySurjections) q => fits f.val q)
    cover transport cell
  by_contra hne
  have horb := card_linear_pair_orbits_le_seventy_five move hdim hne
  have hcap := Nat.card_le_card_of_injective encode encode.injective
  change Nat.card NineTernarySurjections ≤ Nat.card (PermutationOrbits move.toEquiv × Fin 238) at hcap
  rw [Nat.card_prod, Nat.card_fin] at hcap
  have hlarge := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega

end Fugue
