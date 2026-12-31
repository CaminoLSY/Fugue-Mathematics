import Fugue.Theorem.HistoricalPairFiber
import Fugue.Theorem.ExactLinearStream
import Mathlib.FieldTheory.Finiteness

namespace Fugue

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section PairRecord
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- An idempotent fixes the quotient by every subspace that contains its kernel. -/
theorem idempotent_preserves_kernel_quotient
    (a : Module.End K W) (ha : IsIdempotentElem a)
    (J : Submodule K W) (hinc : a.ker ≤ J) (x : W) :
    J.mkQ (a x) = J.mkQ x := by
  have heval : a (a x) = a x := congrArg (fun a : Module.End K W => a x) ha
  have hker : x - a x ∈ a.ker := by
    rw [LinearMap.mem_ker, map_sub, heval, sub_self]
  have hzero : J.mkQ (x - a x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact hinc hker
  rw [map_sub] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- The quotient by the sum of the two erasure kernels, restricted to the
image of the first erasure. -/
def linearPairRecord (a b : Module.End K W) :
    a.range →ₗ[K] W ⧸ (a.ker ⊔ b.ker) :=
  (a.ker ⊔ b.ker).mkQ.comp a.range.subtype

theorem linearPairRecord_surjective (a b : Module.End K W) (ha : IsIdempotentElem a) :
    Function.Surjective (linearPairRecord a b) := by
  intro q
  obtain ⟨x, rfl⟩ := (a.ker ⊔ b.ker).mkQ_surjective q
  exact ⟨⟨a x, LinearMap.mem_range_self a x⟩,
    idempotent_preserves_kernel_quotient a ha _ le_sup_left x⟩

/-- Two disjoint rank-five erasure kernels in dimension seven leave a
three-dimensional common quotient. -/
theorem finrank_pair_kernel_quotient [FiniteDimensional K W]
    (a b : Module.End K W) (hW : Module.finrank K W = 7)
    (hA : Module.finrank K a.range = 5) (hB : Module.finrank K b.range = 5)
    (disjoint : Disjoint a.ker b.ker) :
    Module.finrank K (W ⧸ (a.ker ⊔ b.ker)) = 3 := by
  have ha := a.finrank_range_add_finrank_ker
  have hb := b.finrank_range_add_finrank_ker
  have hs := Submodule.finrank_sup_add_finrank_inf_eq a.ker b.ker
  rw [disjoint.eq_bot, finrank_bot] at hs
  have hq := (a.ker ⊔ b.ker).finrank_quotient_add_finrank
  omega

/-- The real paired endpoints are obtained by applying the first erasure,
and applying the second then transporting back along its restriction. -/
theorem linearPairRecord_endpoints_agree (a b : Module.End K W)
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (transport : a.range ≃ₗ[K] b.range)
    (htransport : ∀ x : a.range, (transport x).val = b x.val) (w : W) :
    linearPairRecord a b ⟨a w, LinearMap.mem_range_self a w⟩ =
      linearPairRecord a b (transport.symm ⟨b w, LinearMap.mem_range_self b w⟩) := by
  let v : b.range := ⟨b w, LinearMap.mem_range_self b w⟩
  let u := transport.symm v
  have hbu : b u.val = b w := by
    rw [← htransport, LinearEquiv.apply_symm_apply]
  change (a.ker ⊔ b.ker).mkQ (a w) = (a.ker ⊔ b.ker).mkQ u.val
  rw [idempotent_preserves_kernel_quotient a ha _ le_sup_left,
    ← idempotent_preserves_kernel_quotient b hb _ le_sup_right u.val, hbu,
    idempotent_preserves_kernel_quotient b hb _ le_sup_right]

end PairRecord

/-- A reachable subset of a fiber of a surjective five-to-three-dimensional
linear record over F5 has at most 25 points. -/
theorem card_reachable_record_fiber_le_twenty_five
    {U Q : Type*} [AddCommGroup U] [Module (ZMod 5) U]
    [FiniteDimensional (ZMod 5) U] [Finite U]
    [AddCommGroup Q] [Module (ZMod 5) Q]
    (record : U →ₗ[ZMod 5] Q) (onto : Function.Surjective record)
    (hU : Module.finrank (ZMod 5) U = 5) (hQ : Module.finrank (ZMod 5) Q = 3)
    (reach : Set U) (q : Q) :
    Nat.card {x : reach // record x.val = q} ≤ 25 := by
  obtain ⟨anchor, hanchor⟩ := onto q
  let difference : {x : reach // record x.val = q} → record.ker :=
    fun x => ⟨x.val.val - anchor, by rw [LinearMap.mem_ker, map_sub, x.prop, hanchor, sub_self]⟩
  have hinj : Function.Injective difference := by
    intro x y he
    have hv : x.val.val - anchor = y.val.val - anchor :=
      congrArg (fun v : record.ker => v.val) he
    exact Subtype.ext (Subtype.ext (sub_left_injective hv))
  have hker := record.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, hU, hQ] at hker
  have hdim : Module.finrank (ZMod 5) record.ker = 2 := by omega
  let : Fintype record.ker := Fintype.ofFinite _
  have hcount : Nat.card record.ker = 25 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 5),
      ZMod.card, hdim]
    decide
  exact (Nat.card_le_card_of_injective difference hinj).trans (le_of_eq hcount)

/-- A record commuting with the action, and an invariant decoded label, retain
these identities under simultaneous integer powers. -/
theorem record_and_decode_of_zpow
    {X Q L : Type*} (action : Equiv.Perm X) (move : Equiv.Perm Q)
    (record : X → Q) (decode : X → L)
    (hrecord : ∀ x, record (action x) = move (record x))
    (hdecode : ∀ x, decode (action x) = decode x)
    (n : ℤ) (x : X) :
    record ((action ^ n) x) = (move ^ n) (record x) ∧
      decode ((action ^ n) x) = decode x := by
  have hrecInv (x : X) : record (action.symm x) = move.symm (record x) := by
    apply move.injective
    simpa using (hrecord (action.symm x)).symm
  have hdecInv (x : X) : decode (action.symm x) = decode x := by
    simpa using (hdecode (action.symm x)).symm
  let good (a : Equiv.Perm X × Equiv.Perm Q) :=
    ∀ x, record (a.1 x) = a.2 (record x) ∧ decode (a.1 x) = decode x
  have hpow := zpow_induction_left (g := (action, move)) (P := good)
    (fun x => ⟨rfl, rfl⟩)
    (fun a ha x => by
      change record (action (a.1 x)) = move (a.2 (record x)) ∧
        decode (action (a.1 x)) = decode x
      rw [hrecord, hdecode, (ha x).1, (ha x).2]
      exact ⟨rfl, rfl⟩)
    (fun a ha x => by
      change record (action.symm (a.1 x)) = move.symm (a.2 (record x)) ∧
        decode (action.symm (a.1 x)) = decode x
      rw [hrecInv, hdecInv, (ha x).1, (ha x).2]
      exact ⟨rfl, rfl⟩)
    n
  have hf := map_zpow (MonoidHom.fst (Equiv.Perm X) (Equiv.Perm Q)) (action, move) n
  have hs := map_zpow (MonoidHom.snd (Equiv.Perm X) (Equiv.Perm Q)) (action, move) n
  change ((action, move) ^ n).1 = action ^ n at hf
  change ((action, move) ^ n).2 = move ^ n at hs
  simpa only [good, hf, hs] using hpow x

/-- On a linear five-dimensional binary corner, actual constant operations,
matched endpoints, and a semantic-preserving lifted exchange square satisfy
the bounded-fiber interface. -/
theorem pair_action_identity_of_reachable_linear_fibers
    {U Q : Type*} [AddCommGroup U] [Module (ZMod 5) U]
    [FiniteDimensional (ZMod 5) U] [Finite U]
    [AddCommGroup Q] [Module (ZMod 5) Q] [FiniteDimensional (ZMod 5) Q] [Finite Q]
    (record : U →ₗ[ZMod 5] Q) (onto : Function.Surjective record)
    (hU : Module.finrank (ZMod 5) U = 5) (hQ : Module.finrank (ZMod 5) Q = 3)
    (reach : Set U) (decode : reach → Finset (Fin 9))
    (move : Q ≃ₗ[ZMod 5] Q) (lift : Equiv.Perm reach)
    (hrecord : ∀ x, record (lift x).val = move (record x.val))
    (hdecode : ∀ x, decode (lift x) = decode x)
    (constant0 constant1 : reach → reach)
    (hconstant0 : ∀ x, record (constant0 x).val = record x.val ∧ decode (constant0 x) = ∅)
    (hconstant1 : ∀ x, record (constant1 x).val = record x.val ∧ decode (constant1 x) = Finset.univ)
    (left right : NineTernarySurjections → reach)
    (hendpoints : ∀ f, record (left f).val = record (right f).val ∧
      decode (left f) = ternaryLowerEndpoint f.val ∧ decode (right f) = ternaryUpperEndpoint f.val) :
    move = LinearEquiv.refl (ZMod 5) Q := by
  let points (q : Q) := {x : reach // record x.val = q}
  let : ∀ q : Q, Finite (points q) := fun _ => inferInstanceAs (Finite {x : reach // record x.val = _})
  let d (q : Q) (x : points q) := decode x.val
  apply three_dimensional_pair_action_identity_from_binary_fibers hQ move points d
    (card_reachable_record_fiber_le_twenty_five record onto hU hQ reach)
  · intro q hq
    obtain ⟨x⟩ := hq
    exact ⟨⟨⟨constant0 x.val, (hconstant0 _).1.trans x.prop⟩, (hconstant0 _).2⟩,
      ⟨⟨constant1 x.val, (hconstant1 _).1.trans x.prop⟩, (hconstant1 _).2⟩⟩
  · intro f
    obtain ⟨hrec, hleft, hright⟩ := hendpoints f
    exact ⟨record (left f).val, ⟨⟨left f, rfl⟩, hleft⟩, ⟨⟨right f, hrec.symm⟩, hright⟩⟩
  · rintro f q g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.prop
    let newPoint (x : points q) : points (g • q) := by
      have hz := (record_and_decode_of_zpow lift move.toEquiv
        (fun x => record x.val) decode hrecord hdecode n x.val).1
      refine ⟨(lift ^ n) x.val, ?_⟩
      change record ((lift ^ n) x.val).val = g.val q
      rw [← hn, hz, x.prop]
    have newDecode (x : points q) : d (g • q) (newPoint x) = d q x :=
      (record_and_decode_of_zpow lift move.toEquiv
        (fun x => record x.val) decode hrecord hdecode n x.val).2
    exact ⟨⟨newPoint a, (newDecode a).trans ha⟩, ⟨newPoint b, (newDecode b).trans hb⟩⟩

namespace ExactLinearStream

section ActualOperators
variable {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O} {D : ℕ}
    (S : ExactLinearStream A M K O interpret observe D)

/-- Points of a particular image reached by actual stream words. -/
def reachableIn (V : Submodule K (Fin D → K)) : Set V :=
  {x | ∃ s : S.transitionMonoid, s.val S.initial = x.val}

/-- The semantics at a reachable point, independent of the realizing word. -/
noncomputable def reachedMeaning (hobserve : Function.Injective observe)
    {V : Submodule K (Fin D → K)} (x : S.reachableIn V) : M :=
  S.transitionMeaning hobserve x.prop.choose

theorem reachedMeaning_eq_of_actual_state (hobserve : Function.Injective observe)
    {V : Submodule K (Fin D → K)} (x : S.reachableIn V)
    (s : S.transitionMonoid) (hs : s.val S.initial = x.val.val) :
    S.reachedMeaning hobserve x = S.transitionMeaning hobserve s :=
  S.transitionMeaning_eq_of_state_eq hobserve (x.prop.choose_spec.trans hs.symm)

/-- An actual operator mapping one image to another preserves reachability. -/
def actOnReachable {U V : Submodule K (Fin D → K)} (s : S.transitionMonoid)
    (mapsTo : ∀ x : U, s.val x.val ∈ V) (x : S.reachableIn U) : S.reachableIn V :=
  ⟨⟨s.val x.val.val, mapsTo x.val⟩, by
    obtain ⟨w, hw⟩ := x.prop
    refine ⟨s * w, ?_⟩
    change s.val (w.val S.initial) = s.val x.val.val
    rw [hw]⟩

/-- This action composes the meaning on the left by the actual word meaning. -/
theorem reachedMeaning_actOnReachable (hobserve : Function.Injective observe)
    {U V : Submodule K (Fin D → K)} (s : S.transitionMonoid)
    (mapsTo : ∀ x : U, s.val x.val ∈ V) (x : S.reachableIn U) :
    S.reachedMeaning hobserve (S.actOnReachable s mapsTo x) =
      S.transitionMeaning hobserve s * S.reachedMeaning hobserve x := by
  change _ = S.transitionMeaning hobserve s * S.transitionMeaning hobserve x.prop.choose
  rw [← map_mul]
  apply S.reachedMeaning_eq_of_actual_state
  change s.val (x.prop.choose.val S.initial) = s.val x.val.val
  rw [x.prop.choose_spec]

/-- A retraction fixing the intended meaning supplies a reachable word in its image. -/
theorem exists_reachableIn_range_with_meaning (hobserve : Function.Injective observe)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid) (meaning : M)
    (hfix : S.transitionMeaning hobserve p * meaning = meaning) :
    ∃ x : S.reachableIn p.val.range, S.reachedMeaning hobserve x = meaning := by
  obtain ⟨s, hs⟩ := S.transitionMeaning_surjective hgen hobserve meaning
  let x : S.reachableIn p.val.range :=
    ⟨⟨p.val (s.val S.initial), LinearMap.mem_range_self p.val _⟩, ⟨p * s, rfl⟩⟩
  refine ⟨x, ?_⟩
  rw [S.reachedMeaning_eq_of_actual_state hobserve x (p * s) rfl, map_mul, hs, hfix]

end ActualOperators

end ExactLinearStream

private def threeToNine (i : Fin 3) : Fin 9 := i.castLE (by decide)

/-- This bridge uses actual transition operators. A three-label projection
supplies all source meanings, the two projected operators supply the decoded
endpoints, and an injective semantic identity on the binary image supplies
their simultaneous quotient transport. -/
theorem stream_pair_action_identity_from_operators
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D)
    (generates : Function.Surjective interpret)
    (p left right empty full square : S.transitionMonoid)
    (U : Submodule (ZMod 5) (Fin D → ZMod 5)) (hU : Module.finrank (ZMod 5) U = 5)
    {Q : Type*} [AddCommGroup Q] [Module (ZMod 5) Q] [FiniteDimensional (ZMod 5) Q] [Finite Q]
    (record : U →ₗ[ZMod 5] Q) (onto : Function.Surjective record)
    (hQ : Module.finrank (ZMod 5) Q = 3) (move : Q ≃ₗ[ZMod 5] Q)
    (leftTo : ∀ x : p.val.range, left.val x.val ∈ U)
    (rightTo : ∀ x : p.val.range, right.val x.val ∈ U)
    (emptyTo : ∀ x : U, empty.val x.val ∈ U)
    (fullTo : ∀ x : U, full.val x.val ∈ U)
    (squareTo : ∀ x : U, square.val x.val ∈ U)
    (projectFixes : ∀ i : Fin 3, S.transitionMeaning Function.injective_id p (threeToNine i) = threeToNine i)
    (leftLabels : ∀ i : Fin 3, S.transitionMeaning Function.injective_id left (threeToNine i) = 0 ↔ i = 0)
    (rightLabels : ∀ i : Fin 3, S.transitionMeaning Function.injective_id right (threeToNine i) = 0 ↔ i ≠ 1)
    (emptyLabels : ∀ i : Fin 9, S.transitionMeaning Function.injective_id empty i ≠ 0)
    (fullLabels : ∀ i : Fin 9, S.transitionMeaning Function.injective_id full i = 0)
    (squareMeaning : ∀ x : S.reachableIn U,
      S.transitionMeaning Function.injective_id square * S.reachedMeaning Function.injective_id x =
        S.reachedMeaning Function.injective_id x)
    (squareInjective : Function.Injective (fun x : U => square.val x.val))
    (emptyRecord : ∀ x : U, record ⟨empty.val x.val, emptyTo x⟩ = record x)
    (fullRecord : ∀ x : U, record ⟨full.val x.val, fullTo x⟩ = record x)
    (squareRecord : ∀ x : U, record ⟨square.val x.val, squareTo x⟩ = move (record x))
    (pairRecord : ∀ x : p.val.range,
      record ⟨left.val x.val, leftTo x⟩ = record ⟨right.val x.val, rightTo x⟩) :
    move = LinearEquiv.refl (ZMod 5) Q := by
  classical
  let meaning := S.reachedMeaning (V := U) Function.injective_id
  let decode (x : S.reachableIn U) : Finset (Fin 9) :=
    Finset.univ.filter fun i => meaning x i = 0
  let step := S.actOnReachable square squareTo
  have hstep : Function.Injective step := by
    intro x y he
    have hv : square.val x.val.val = square.val y.val.val :=
      congrArg (fun z : S.reachableIn U => z.val.val) he
    exact Subtype.ext (squareInjective hv)
  let lift : Equiv.Perm (S.reachableIn U) :=
    Equiv.ofBijective step ⟨hstep, Finite.surjective_of_injective hstep⟩
  have source (f : NineTernarySurjections) :
      ∃ x : S.reachableIn p.val.range,
        S.reachedMeaning Function.injective_id x = (fun i => threeToNine (f.val i)) := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id generates
    funext i
    exact projectFixes (f.val i)
  let base (f : NineTernarySurjections) := (source f).choose
  let low (f : NineTernarySurjections) := S.actOnReachable left leftTo (base f)
  let high (f : NineTernarySurjections) := S.actOnReachable right rightTo (base f)
  refine pair_action_identity_of_reachable_linear_fibers record onto hU hQ (S.reachableIn U)
    decode move lift (fun x => squareRecord x.val) ?liftDecode
    (S.actOnReachable empty emptyTo) (S.actOnReachable full fullTo) ?resetEmpty ?resetFull low high ?matched
  case liftDecode =>
    intro x
    have he : meaning (lift x) = meaning x := by
      change S.reachedMeaning Function.injective_id (S.actOnReachable square squareTo x) = _
      exact (S.reachedMeaning_actOnReachable Function.injective_id square squareTo x).trans
        (squareMeaning x)
    simp only [decode, he]
  case resetEmpty =>
    intro x
    refine ⟨emptyRecord x.val, ?_⟩
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    change S.reachedMeaning Function.injective_id (S.actOnReachable empty emptyTo x) i = 0 ↔ False
    rw [S.reachedMeaning_actOnReachable Function.injective_id empty emptyTo x]
    exact ⟨emptyLabels (meaning x i), False.elim⟩
  case resetFull =>
    intro x
    refine ⟨fullRecord x.val, ?_⟩
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    change S.reachedMeaning Function.injective_id (S.actOnReachable full fullTo x) i = 0 ↔ True
    rw [S.reachedMeaning_actOnReachable Function.injective_id full fullTo x]
    exact ⟨fun _ => trivial, fun _ => fullLabels (meaning x i)⟩
  case matched =>
    intro f
    refine ⟨pairRecord (base f).val, ?_, ?_⟩
    · ext i
      simp only [decode, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      change S.reachedMeaning Function.injective_id (S.actOnReachable left leftTo (base f)) i = 0 ↔
        f.val i = 0
      rw [S.reachedMeaning_actOnReachable Function.injective_id left leftTo (base f),
        (source f).choose_spec]
      exact leftLabels (f.val i)
    · ext i
      simp only [decode, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      change S.reachedMeaning Function.injective_id (S.actOnReachable right rightTo (base f)) i = 0 ↔
        f.val i ≠ 1
      rw [S.reachedMeaning_actOnReachable Function.injective_id right rightTo (base f),
        (source f).choose_spec]
      exact rightLabels (f.val i)

end Fugue
