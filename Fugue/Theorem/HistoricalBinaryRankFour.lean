import Fugue.Theorem.HistoricalBinaryRankFloor

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem card_z5 (V : Type*) [AddCommGroup V] [Module Z5 V]
    [FiniteDimensional Z5 V] [Finite V] : Nat.card V = 5 ^ Module.finrank Z5 V := by
  let : Fintype V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card]

private theorem card_sum_of_disjoint_encodings {X Y V : Type*} [Finite X] [Finite Y] [Finite V]
    (a : X → V) (b : Y → V) (ha : Function.Injective a) (hb : Function.Injective b)
    (disjoint : ∀ x y, a x ≠ b y) : Nat.card X + Nat.card Y ≤ Nat.card V := by
  have hinj : Function.Injective (Sum.elim a b) := by
    rintro (x | y) (x' | y') h
    · exact congrArg Sum.inl (ha h)
    · exact False.elim (disjoint x y' h)
    · exact False.elim (disjoint x' y h.symm)
    · exact congrArg Sum.inr (hb h)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective (Sum.elim a b) hinj

private def binaryLabel (j : Fin 2) : Fin 9 := j.castLE (by decide)

private theorem binaryLabel_inj : Function.Injective binaryLabel :=
  Fin.castLE_injective (by decide : 2 ≤ 9)

private def binaryConstant (j : Fin 2) : Fin 9 → Fin 2 := fun _ => j

private abbrev NonconstantBinary := {m : Fin 9 → Fin 2 // m ∉ Set.range binaryConstant}

private theorem card_nonconstant_binary : Nat.card NonconstantBinary = 510 := by
  classical
  let : Fintype (Set.range binaryConstant) := Fintype.ofFinite _
  let : Fintype NonconstantBinary := Fintype.ofFinite _
  have hinj : Function.Injective binaryConstant := fun _ _ h => congrFun h 0
  have htwo := Set.card_range_of_injective hinj
  have hcount := Fintype.card_subtype_compl (fun x => x ∈ Set.range binaryConstant)
  rw [htwo, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcount
  rw [Nat.card_eq_fintype_card]
  exact hcount

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rank(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private theorem binary_reachable_words
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) :
    ∃ encode : (Fin 9 → Fin 2) → S.reachableIn p.val.range,
      Function.Injective encode ∧ ∀ f, S.reachedMeaning Function.injective_id (encode f) = binaryLabel ∘ f := by
  classical
  have source (f : Fin 9 → Fin 2) : ∃ x : S.reachableIn p.val.range,
      S.reachedMeaning Function.injective_id x = binaryLabel ∘ f := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    change sem p (binaryLabel (f i)) = binaryLabel (f i)
    rw [hp]
    exact ite_eq_left (f i).isLt
  refine ⟨fun f => (source f).choose, ?_, fun f => (source f).choose_spec⟩
  intro a b hab
  have hs := congrArg (S.reachedMeaning Function.injective_id) hab
  rw [(source a).choose_spec, (source b).choose_spec] at hs
  funext i
  exact binaryLabel_inj (congrFun hs i)

private theorem binary_reached_ne_zero
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (x : S.reachableIn p.val.range) : x.val ≠ 0 := by
  intro hz
  obtain ⟨w, hw⟩ := x.prop
  exact exact_transformation_operator_state_ne_zero (by decide : 2 ≤ 9) hgen S w
    (hw.trans (congrArg Subtype.val hz))

private theorem restr_finrank
    (p q : S.transitionMonoid) (hl : p * q = q) (hr : q * p = q) :
    Module.finrank Z5 (linearCornerRestrict p.val q.val (congrArg Subtype.val hl)).range = rank(q) :=
  linearCornerRestrict_finrank_range _ _ _ (congrArg Subtype.val hr)

/-- An actual operator within the rank-four binary corner must have rank at
least two, since its kernel excludes all 512 reachable binary words. -/
theorem historical_binary_rank_four_operator_rank_ge_two
    (hgen : Function.Surjective interpret) (p q : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hp4 : rank(p) = 4)
    (hl : p * q = q) (hr : q * p = q) : 2 ≤ rank(q) := by
  obtain ⟨encode, hinj, _⟩ := binary_reachable_words S hgen p hp
  let f := linearCornerRestrict p.val q.val (congrArg Subtype.val hl)
  have hrank : Module.finrank Z5 f.range = rank(q) := restr_finrank S p q hl hr
  have hdim := f.finrank_range_add_finrank_ker
  rw [hrank, hp4] at hdim
  have noKer (x : S.reachableIn p.val.range) : x.val ∉ f.ker := by
    intro hx
    let y := S.actOnReachable q (fun z : p.val.range => (f z).property) x
    exact binary_reached_ne_zero S hgen p y (LinearMap.mem_ker.mp hx)
  have cap := card_sum_of_disjoint_encodings (fun a => (encode a).val) (Subtype.val : f.ker → p.val.range)
    (fun _ _ h => hinj (Subtype.ext h)) Subtype.val_injective (fun a b h => noKer (encode a) (h ▸ b.prop))
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, card_z5 f.ker, card_z5 p.val.range, hp4] at cap
  by_contra hn
  have hker : 3 ≤ Module.finrank Z5 f.ker := by omega
  have hpow : 5 ^ 3 ≤ 5 ^ Module.finrank Z5 f.ker :=
    Nat.pow_le_pow_right (by decide) hker
  omega

/-- A constant projection in the rank-four binary corner has rank exactly
two, since its image cannot contain a nonconstant reachable word. -/
theorem historical_binary_rank_four_constant_projection_rank
    (hgen : Function.Surjective interpret) (p q : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hp4 : rank(p) = 4)
    (hl : p * q = q) (hr : q * p = q) (hqq : q * q = q)
    (j : Fin 2) (hq : sem q = transformationConstant (binaryLabel j)) : rank(q) = 2 := by
  obtain ⟨encode, hinj, hsem⟩ := binary_reachable_words S hgen p hp
  let f := linearCornerRestrict p.val q.val (congrArg Subtype.val hl)
  have hIdem : IsIdempotentElem f := linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val hqq)
  have hrank : Module.finrank Z5 f.range = rank(q) := restr_finrank S p q hl hr
  have noImage (a : NonconstantBinary) : (encode a.val).val ∉ f.range := by
    intro h
    have hfix := (LinearMap.IsIdempotentElem.mem_range_iff hIdem).mp h
    let maps (z : p.val.range) := (f z).property
    have hx : S.actOnReachable q maps (encode a.val) = encode a.val := Subtype.ext hfix
    have hact := S.reachedMeaning_actOnReachable Function.injective_id q maps (encode a.val)
    rw [hx, hsem, hq] at hact
    have heq : binaryConstant j = a.val := by
      funext i
      exact binaryLabel_inj (congrFun hact i).symm
    exact a.prop ⟨j, heq⟩
  have cap := card_sum_of_disjoint_encodings (fun a : NonconstantBinary => (encode a.val).val)
    (Subtype.val : f.range → p.val.range)
    (fun _ _ h => Subtype.ext (hinj (Subtype.ext h))) Subtype.val_injective
    (fun a b h => noImage a (h ▸ b.prop))
  rw [card_nonconstant_binary, card_z5 f.range, card_z5 p.val.range, hp4, hrank] at cap
  have hlow := historical_binary_rank_four_operator_rank_ge_two S hgen p q hp hp4 hl hr
  by_contra hn
  have hlarge : 3 ≤ rank(q) := by omega
  have hpow : 5 ^ 3 ≤ 5 ^ rank(q) := Nat.pow_le_pow_right (by decide) hlarge
  omega

private def swapBinary : Function.End (Fin 9) := fun x => if x = 1 then 0 else 1

/-- An actual binary swap permutes the reachable states of a rank-four
corner. No classification of the actual unit group is needed. -/
theorem historical_binary_rank_four_reachable_swap
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4) :
    ∃ swap : Equiv.Perm (S.reachableIn p.val.range), ∀ (x : S.reachableIn p.val.range) (i : Fin 9),
      S.reachedMeaning Function.injective_id (swap x) i =
        swapBinary (S.reachedMeaning Function.injective_id x i) := by
  obtain ⟨a, ha⟩ := S.transitionMeaning_surjective hgen Function.injective_id swapBinary
  let q := p * a * p
  have hl : p * q = q := by change p * (p * a * p) = p * a * p; rw [← mul_assoc, ← mul_assoc, hpp]
  have hr : q * p = q := by change p * a * p * p = p * a * p; rw [mul_assoc, hpp]
  have hfix : prefixRetraction (by decide : 0 < 9) 2 * swapBinary * prefixRetraction (by decide : 0 < 9) 2 =
      swapBinary := by
    funext i
    fin_cases i <;> decide
  have hq : sem q = swapBinary := by
    change sem (p * a * p) = swapBinary
    rw [map_mul, map_mul, hp, ha]
    exact hfix
  let two : Fin 2 ↪ Fin 9 := ⟨binaryLabel, binaryLabel_inj⟩
  have hlabels (i : Fin 2) : two i ∈ Set.range (sem q) := by
    rw [hq]
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hbound := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S q two hlabels
  rw [ZMod.card] at hbound
  have h4 : 4 ≤ rank(q) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 3 < 2 ^ 9).trans hbound)
  let f := linearCornerRestrict p.val q.val (congrArg Subtype.val hl)
  have hrank : Module.finrank Z5 f.range = rank(q) := restr_finrank S p q hl hr
  have hdim := f.finrank_range_add_finrank_ker
  rw [hrank, hp4] at hdim
  have hker : Module.finrank Z5 f.ker = 0 := by omega
  have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  let act := S.actOnReachable q (fun z : p.val.range => (f z).property)
  have hab : Function.Injective act := fun _ _ h => Subtype.ext (hfinj (congrArg Subtype.val h))
  let swap : Equiv.Perm (S.reachableIn p.val.range) := Equiv.ofBijective act
    ⟨hab, Finite.injective_iff_surjective.mp hab⟩
  refine ⟨swap, ?_⟩
  intro x i
  have hact := S.reachedMeaning_actOnReachable Function.injective_id q
    (fun z : p.val.range => (f z).property) x
  rw [hq] at hact
  exact congrFun hact i

/-- The inputs sent to the second retained binary label. -/
noncomputable def historicalBinarySubset (p : S.transitionMonoid)
    (x : S.reachableIn p.val.range) : Finset (Fin 9) := by
  classical
  exact Finset.univ.filter (fun i => S.reachedMeaning Function.injective_id x i = 1)

/-- Complementary binary subsets have a bijection of actual reachable
representatives in the rank-four corner. -/
theorem historical_binary_rank_four_reachable_complement
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4) :
    ∃ swap : Equiv.Perm (S.reachableIn p.val.range), ∀ x,
      historicalBinarySubset S p (swap x) = (historicalBinarySubset S p x)ᶜ := by
  obtain ⟨swap, hswap⟩ := historical_binary_rank_four_reachable_swap S hgen p hp hpp hp4
  refine ⟨swap, ?_⟩
  intro x
  ext i
  simp only [historicalBinarySubset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  rw [hswap, swapBinary]
  split <;> simp_all

private theorem binary_constant_lift
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (j : Fin 2) :
    ∃ q : S.transitionMonoid, sem q = transformationConstant (binaryLabel j) ∧ q * q = q ∧
      p * q = q ∧ q * p = q := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  apply finite_idempotent_corner_lift sem (S.transitionMeaning_surjective hgen Function.injective_id) p hpp
    (transformationConstant (binaryLabel j))
  · rfl
  · rw [hp]
    funext i
    exact ite_eq_left j.isLt
  · rfl

private theorem act_has_constant_meaning (p q : S.transitionMonoid) (hl : p * q = q)
    (j : Fin 2) (hq : sem q = transformationConstant (binaryLabel j)) (x : S.reachableIn p.val.range) :
    S.reachedMeaning Function.injective_id
      (S.actOnReachable q (fun z : p.val.range =>
        (linearCornerRestrict p.val q.val (congrArg Subtype.val hl) z).property) x) =
        transformationConstant (binaryLabel j) := by
  have hact := S.reachedMeaning_actOnReachable Function.injective_id q
    (fun z : p.val.range => (linearCornerRestrict p.val q.val (congrArg Subtype.val hl) z).property) x
  rw [hq] at hact
  exact hact

/-- Vectors of the binary corner reached with a nonconstant meaning. -/
def historicalNonconstantBinaryStates (p : S.transitionMonoid) : Set p.val.range :=
  {x | ∃ y : S.reachableIn p.val.range, y.val = x ∧ ∀ j : Fin 2,
      S.reachedMeaning Function.injective_id y ≠ transformationConstant (binaryLabel j)}

set_option maxHeartbeats 1400000 in
/-- The two constant images and one kernel exclude 73 different vectors
from carrying nonconstant semantics in a rank-four binary corner. -/
theorem historical_binary_rank_four_nonconstant_capacity
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4) :
    (historicalNonconstantBinaryStates S p).ncard ≤ 552 := by
  classical
  obtain ⟨q0, hc0, hq0, h0l, h0r⟩ := binary_constant_lift S hgen p hp hpp 0
  obtain ⟨q1, hc1, hq1, h1l, h1r⟩ := binary_constant_lift S hgen p hp hpp 1
  let f0 := linearCornerRestrict p.val q0.val (congrArg Subtype.val h0l)
  let f1 := linearCornerRestrict p.val q1.val (congrArg Subtype.val h1l)
  have idem0 : IsIdempotentElem f0 := linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val hq0)
  have idem1 : IsIdempotentElem f1 := linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val hq1)
  have rank0 : Module.finrank Z5 f0.range = 2 := (restr_finrank S p q0 h0l h0r).trans
    (historical_binary_rank_four_constant_projection_rank S hgen p q0 hp hp4 h0l h0r hq0 0 hc0)
  have rank1 : Module.finrank Z5 f1.range = 2 := (restr_finrank S p q1 h1l h1r).trans
    (historical_binary_rank_four_constant_projection_rank S hgen p q1 hp hp4 h1l h1r hq1 1 hc1)
  have rankK : Module.finrank Z5 f0.ker = 2 := by
    have hd := f0.finrank_range_add_finrank_ker
    rw [rank0, hp4] at hd
    omega
  have avoidedImage (x : S.reachableIn p.val.range) : f0 x.val ∉ f1.range := by
    intro hmem
    let y := S.actOnReachable q0 (fun z : p.val.range => (f0 z).property) x
    have hfix := (LinearMap.IsIdempotentElem.mem_range_iff idem1).mp hmem
    have hsame : S.actOnReachable q1 (fun z : p.val.range => (f1 z).property) y = y := Subtype.ext hfix
    have hzero : S.reachedMeaning Function.injective_id y = transformationConstant (binaryLabel 0) :=
      act_has_constant_meaning S p q0 h0l 0 hc0 x
    have hone := act_has_constant_meaning S p q1 h1l 1 hc1 y
    rw [hsame, hzero] at hone
    exact (by decide : binaryLabel 0 ≠ binaryLabel 1) (congrFun hone 0)
  have opposite (x : p.val.range) (h0 : x ∈ f0.range) (h1 : x ∈ f1.range) : x = 0 := by
    by_contra hx
    obtain ⟨word, hinj, _⟩ := binary_reachable_words S hgen p hp
    let shift (a : f0.ker × Z5) : p.val.range := a.1.val + a.2 • x
    have eval (a : f0.ker × Z5) : f0 (shift a) = a.2 • x := by
      change f0 (a.1.val + a.2 • x) = _
      rw [map_add, map_smul, LinearMap.mem_ker.mp a.1.prop,
        (LinearMap.IsIdempotentElem.mem_range_iff idem0).mp h0, zero_add]
    have injection : Function.Injective shift := by
      intro a b h
      have hs : a.2 = b.2 := smul_left_injective Z5 hx
        ((eval a).symm.trans ((congrArg f0 h).trans (eval b)))
      apply Prod.ext
      · apply Subtype.ext
        change a.1.val + a.2 • x = b.1.val + b.2 • x at h
        rw [hs] at h
        exact add_right_cancel h
      · exact hs
    have cap := card_sum_of_disjoint_encodings (fun a => (word a).val) shift
      (fun _ _ h => hinj (Subtype.ext h)) injection (by
        intro a b hab
        apply avoidedImage (word a)
        rw [hab, eval]
        exact f1.range.smul_mem _ h1)
    have fieldCard : Nat.card Z5 = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_prod, card_z5 f0.ker,
      rankK, fieldCard, card_z5 p.val.range, hp4] at cap
    exact (by decide : ¬ 512 + 25 * 5 ≤ 625) cap
  have kerSame (x : p.val.range) (h0 : x ∈ f0.range) (hk : x ∈ f0.ker) : x = 0 :=
    ((LinearMap.IsIdempotentElem.mem_range_iff idem0).mp h0).symm.trans (LinearMap.mem_ker.mp hk)
  have kerOther (x : p.val.range) (h1 : x ∈ f1.range) (hk : x ∈ f0.ker) : x = 0 := by
    have hleft : p * (q0 * q1) = q0 * q1 := by rw [← mul_assoc, h0l]
    have hright : (q0 * q1) * p = q0 * q1 := by rw [mul_assoc, h1r]
    have hrank := restr_finrank S p (q0 * q1) hleft hright
    change Module.finrank Z5 (linearCornerRestrict p.val (q0.val * q1.val) _).range = _ at hrank
    rw [linearCornerRestrict_mul _ _ _ (congrArg Subtype.val h0l) (congrArg Subtype.val h1l)] at hrank
    have hcomp : 2 ≤ Module.finrank Z5 (f0 * f1).range := by
      rw [show Module.finrank Z5 (f0 * f1).range = rank(q0 * q1) from hrank]
      exact historical_binary_rank_four_operator_rank_ge_two S hgen p (q0 * q1) hp hp4 hleft hright
    have hcomp_le : Module.finrank Z5 (f0 * f1).range ≤ Module.finrank Z5 f1.range := by
      change Module.finrank Z5 (f0.comp f1).range ≤ _
      exact Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right f1 f0) (Module.rank_lt_aleph0 _ _)
    have hcomp_dim : Module.finrank Z5 (f0 * f1).range = 2 := by omega
    have hd1 := f1.finrank_range_add_finrank_ker
    have hdComp := (f0 * f1).finrank_range_add_finrank_ker
    rw [rank1, hp4] at hd1
    rw [hcomp_dim, hp4] at hdComp
    have included : f1.ker ≤ (f0 * f1).ker := by
      intro y hy
      rw [LinearMap.mem_ker, Module.End.mul_apply, LinearMap.mem_ker.mp hy, map_zero]
    have eqKer : f1.ker = (f0 * f1).ker :=
      Submodule.eq_of_le_of_finrank_le included (by omega)
    have fixed := (LinearMap.IsIdempotentElem.mem_range_iff idem1).mp h1
    have hx : x ∈ (f0 * f1).ker := by
      rw [LinearMap.mem_ker, Module.End.mul_apply, fixed]
      exact LinearMap.mem_ker.mp hk
    have hz : x ∈ f1.ker := by rw [eqKer]; exact hx
    exact fixed.symm.trans (LinearMap.mem_ker.mp hz)
  let nz (U : Submodule Z5 p.val.range) : Set p.val.range := (U : Set p.val.range) \ {0}
  have cardNz (U : Submodule Z5 p.val.range) (h : Module.finrank Z5 U = 2) : (nz U).ncard = 24 := by
    change ((U : Set p.val.range) \ {0}).ncard = 24
    rw [Set.ncard_sdiff_singleton_of_mem U.zero_mem, ← Nat.card_coe_set_eq]
    change Nat.card U - 1 = 24
    rw [card_z5 U, h]
    decide
  have hpair (U V : Submodule Z5 p.val.range) (h : ∀ x, x ∈ U → x ∈ V → x = 0) :
      Disjoint (nz U) (nz V) := Set.disjoint_left.mpr fun x hx hy => hx.2 (h x hx.1 hy.1)
  have h0K := hpair _ _ kerSame
  have h1K := hpair _ _ kerOther
  have h01 := hpair _ _ opposite
  let forbid : Set p.val.range := {0} ∪ (nz f0.range ∪ (nz f1.range ∪ nz f0.ker))
  have forbidCard : forbid.ncard = 73 := by
    have hnil : Disjoint ({0} : Set p.val.range) (nz f0.range ∪ (nz f1.range ∪ nz f0.ker)) := by
      rw [Set.disjoint_singleton_left]
      simp [nz]
    have hfirst : Disjoint (nz f0.range) (nz f1.range ∪ nz f0.ker) := Set.disjoint_left.mpr (by
      intro y h0 hy
      rcases hy with h1 | hk
      · exact Set.disjoint_left.mp h01 h0 h1
      · exact Set.disjoint_left.mp h0K h0 hk)
    change (({0} : Set p.val.range) ∪ (nz f0.range ∪ (nz f1.range ∪ nz f0.ker))).ncard = _
    rw [Set.ncard_union_eq hnil, Set.ncard_union_eq hfirst,
      Set.ncard_union_eq h1K, Set.ncard_singleton, cardNz _ rank0, cardNz _ rank1, cardNz _ rankK]
  have disjoint : Disjoint (historicalNonconstantBinaryStates S p) forbid := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨y, rfl, hnc⟩ hbad
    rcases hbad with hzero | (hzero | (hone | hker))
    · exact binary_reached_ne_zero S hgen p y hzero
    · have hfix := (LinearMap.IsIdempotentElem.mem_range_iff idem0).mp hzero.1
      have hsame : S.actOnReachable q0 (fun z : p.val.range => (f0 z).property) y = y := Subtype.ext hfix
      exact hnc 0 (hsame ▸ act_has_constant_meaning S p q0 h0l 0 hc0 y)
    · have hfix := (LinearMap.IsIdempotentElem.mem_range_iff idem1).mp hone.1
      have hsame : S.actOnReachable q1 (fun z : p.val.range => (f1 z).property) y = y := Subtype.ext hfix
      exact hnc 1 (hsame ▸ act_has_constant_meaning S p q1 h1l 1 hc1 y)
    · exact binary_reached_ne_zero S hgen p
        (S.actOnReachable q0 (fun z : p.val.range => (f0 z).property) y) (LinearMap.mem_ker.mp hker.1)
  have cap := Set.ncard_mono (Set.subset_univ (historicalNonconstantBinaryStates S p ∪ forbid))
  rw [Set.ncard_union_eq disjoint, forbidCard, Set.ncard_univ, card_z5 p.val.range, hp4] at cap
  omega

private def properBinarySubsets : Set (Finset (Fin 9)) :=
  Set.univ \ ({∅, Finset.univ} : Set (Finset (Fin 9)))

private theorem mem_properBinarySubsets (s : Finset (Fin 9)) :
    s ∈ properBinarySubsets ↔ s ≠ ∅ ∧ s ≠ Finset.univ := by
  simp [properBinarySubsets]

private theorem card_properBinarySubsets : Nat.card properBinarySubsets = 510 := by
  classical
  have full : Nat.card (Finset (Fin 9)) = 512 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
    decide
  have endpoints : ({∅, Finset.univ} : Set (Finset (Fin 9))).ncard = 2 :=
    Set.ncard_pair (by decide : (∅ : Finset (Fin 9)) ≠ Finset.univ)
  rw [Nat.card_coe_set_eq, properBinarySubsets,
    Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, full, endpoints]

private theorem proper_compl (s : Finset (Fin 9)) (h : s ∈ properBinarySubsets) :
    sᶜ ∈ properBinarySubsets := by
  obtain ⟨hempty, hfull⟩ := (mem_properBinarySubsets s).mp h
  apply (mem_properBinarySubsets sᶜ).mpr
  constructor
  · intro hs
    exact hfull (by simpa using congrArg (fun t : Finset (Fin 9) => tᶜ) hs)
  · intro hs
    exact hempty (by simpa using congrArg (fun t : Finset (Fin 9) => tᶜ) hs)

private theorem subset_decode_surjective
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) :
    Function.Surjective (historicalBinarySubset S p) := by
  classical
  obtain ⟨encode, _, hsem⟩ := binary_reachable_words S hgen p hp
  intro s
  let word : Fin 9 → Fin 2 := fun i => if i ∈ s then 1 else 0
  refine ⟨encode word, ?_⟩
  ext i
  simp only [historicalBinarySubset, Finset.mem_filter, Finset.mem_univ, true_and, hsem, Function.comp_apply]
  by_cases hi : i ∈ s <;> simp [word, hi, binaryLabel]

/-- A binary input subset is repeated when two distinct actual reachable
vectors in the same corner decode to that subset. -/
def historicalBinaryRepeated (p : S.transitionMonoid) (s : Finset (Fin 9)) : Prop :=
  ∃ x y : S.reachableIn p.val.range,
    x ≠ y ∧ historicalBinarySubset S p x = s ∧ historicalBinarySubset S p y = s

private theorem duplicate_card_le_of_surj {X Y : Type*} [Finite X] [Finite Y]
    (decode : X → Y) (hs : Function.Surjective decode) :
    Nat.card Y + Nat.card {y : Y // ∃ a b : X, a ≠ b ∧ decode a = y ∧ decode b = y} ≤ Nat.card X := by
  classical
  let first := Function.surjInv hs
  have hfirst : ∀ y, decode (first y) = y := Function.surjInv_eq hs
  let repeated := {y : Y // ∃ a b : X, a ≠ b ∧ decode a = y ∧ decode b = y}
  have distinct (r : repeated) : ∃ z, z ≠ first r.val ∧ decode z = r.val := by
    obtain ⟨a, b, hne, hda, hdb⟩ := r.prop
    by_cases h : a = first r.val
    · exact ⟨b, fun hb => hne (h.trans hb.symm), hdb⟩
    · exact ⟨a, h, hda⟩
  let second (r : repeated) := (distinct r).choose
  have hsecond (r : repeated) : decode (second r) = r.val := (distinct r).choose_spec.2
  apply card_sum_of_disjoint_encodings first second
  · exact fun a b h => (hfirst a).symm.trans ((congrArg decode h).trans (hfirst b))
  · exact fun a b h => Subtype.ext ((hsecond a).symm.trans ((congrArg decode h).trans (hsecond b)))
  · intro y r heq
    have hy : y = r.val := (hfirst y).symm.trans ((congrArg decode heq).trans (hsecond r))
    exact (distinct r).choose_spec.1 (heq.symm.trans (congrArg first hy))

private theorem card_binary_proper_reachable
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4) :
    Nat.card {x : S.reachableIn p.val.range // historicalBinarySubset S p x ∈ properBinarySubsets} ≤ 552 := by
  classical
  let X := {x : S.reachableIn p.val.range // historicalBinarySubset S p x ∈ properBinarySubsets}
  have nonconstant (x : X) (j : Fin 2) : S.reachedMeaning Function.injective_id x.val ≠
      transformationConstant (binaryLabel j) := by
    intro he
    obtain ⟨hne0, hne1⟩ := (mem_properBinarySubsets _).mp x.prop
    fin_cases j
    · apply hne0
      ext i
      simp [historicalBinarySubset, he, transformationConstant, binaryLabel]
    · apply hne1
      ext i
      simp [historicalBinarySubset, he, transformationConstant, binaryLabel]
  let e (x : X) : historicalNonconstantBinaryStates S p :=
    ⟨x.val.val, x.val, rfl, nonconstant x⟩
  have hinj : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : historicalNonconstantBinaryStates S p => z.val) h
  exact (Nat.card_le_card_of_injective e hinj).trans
    (historical_binary_rank_four_nonconstant_capacity S hgen p hp hpp hp4)

/-- The rank-four corner can repeat at most 42 of its 510 nonconstant
binary meanings across actual reachable states. -/
theorem historical_binary_rank_four_repeated_subset_count
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4) :
    Nat.card {s : Finset (Fin 9) // s ∈ properBinarySubsets ∧ historicalBinaryRepeated S p s} ≤ 42 := by
  classical
  let X := {x : S.reachableIn p.val.range // historicalBinarySubset S p x ∈ properBinarySubsets}
  let decode (x : X) : properBinarySubsets := ⟨historicalBinarySubset S p x.val, x.prop⟩
  have hsurj : Function.Surjective decode := by
    intro s
    obtain ⟨x, hx⟩ := subset_decode_surjective S hgen p hp s.val
    exact ⟨⟨x, hx ▸ s.prop⟩, Subtype.ext hx⟩
  let bad := {s : Finset (Fin 9) // s ∈ properBinarySubsets ∧ historicalBinaryRepeated S p s}
  let twice := {s : properBinarySubsets // ∃ a b : X, a ≠ b ∧ decode a = s ∧ decode b = s}
  have witness (s : bad) : ∃ a b : X, a ≠ b ∧ decode a = ⟨s.val, s.prop.1⟩ ∧ decode b = ⟨s.val, s.prop.1⟩ := by
    obtain ⟨x, y, hne, hx, hy⟩ := s.prop.2
    exact ⟨⟨x, hx ▸ s.prop.1⟩, ⟨y, hy ▸ s.prop.1⟩, fun h => hne (congrArg Subtype.val h),
      Subtype.ext hx, Subtype.ext hy⟩
  let encode (s : bad) : twice := ⟨⟨s.val, s.prop.1⟩, witness s⟩
  have hinj : Function.Injective encode := fun _ _ h => Subtype.ext (congrArg (fun s => s.val.val) h)
  have leTwice : Nat.card bad ≤ Nat.card twice := Nat.card_le_card_of_injective encode hinj
  have upper := duplicate_card_le_of_surj decode hsurj
  rw [card_properBinarySubsets] at upper
  have cap := card_binary_proper_reachable S hgen p hp hpp hp4
  change 510 + Nat.card twice ≤ Nat.card X at upper
  change Nat.card X ≤ 552 at cap
  change Nat.card bad ≤ 42
  omega

private theorem unique_binary_subset_of_not_repeated
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (s : Finset (Fin 9))
    (hr : ¬ historicalBinaryRepeated S p s) :
    ∃! x : S.reachableIn p.val.range, historicalBinarySubset S p x = s := by
  obtain ⟨x, hx⟩ := subset_decode_surjective S hgen p hp s
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_contra hn
  exact hr ⟨y, x, hn, hy, hx⟩

private theorem proper_of_two (s : Finset (Fin 9)) (h : s.card = 2) :
    s ∈ properBinarySubsets := by
  apply (mem_properBinarySubsets s).mpr
  constructor
  · intro he
    rw [he, Finset.card_empty] at h
    omega
  · intro he
    rw [he, Finset.card_univ, Fintype.card_fin] at h
    omega

/-- A rank-four binary corner contains two intersecting two-element input
subsets, each with exactly one actual reachable representative. -/
theorem historical_binary_rank_four_intersecting_unique_pairs
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4) :
    ∃ s t : Finset (Fin 9), s.card = 2 ∧ t.card = 2 ∧ s ≠ t ∧ ¬ Disjoint s t ∧
      (∃! x : S.reachableIn p.val.range, historicalBinarySubset S p x = s) ∧
      (∃! y : S.reachableIn p.val.range, historicalBinarySubset S p y = t) := by
  classical
  obtain ⟨swap, hswap⟩ := historical_binary_rank_four_reachable_complement S hgen p hp hpp hp4
  let pairs := (Finset.univ : Finset (Fin 9)).powersetCard 2
  let repeated := historicalBinaryRepeated S p
  let bad := pairs.filter repeated
  let good := pairs.filter (fun s => ¬ repeated s)
  have pairsCard : pairs.card = 36 := by
    change (Finset.powersetCard 2 (Finset.univ : Finset (Fin 9))).card = 36
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have badPair (s : bad) : s.val.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp s.prop).1).2
  have repeatedCompl (s : Finset (Fin 9)) (h : repeated s) : repeated sᶜ := by
    obtain ⟨x, y, hne, hx, hy⟩ := h
    exact ⟨swap x, swap y, fun h => hne (swap.injective h),
      (hswap x).trans (congrArg (fun u : Finset (Fin 9) => uᶜ) hx),
      (hswap y).trans (congrArg (fun u : Finset (Fin 9) => uᶜ) hy)⟩
  let allBad := {s : Finset (Fin 9) // s ∈ properBinarySubsets ∧ repeated s}
  let direct (s : bad) : allBad :=
    ⟨s.val, proper_of_two _ (badPair s), (Finset.mem_filter.mp s.prop).2⟩
  let complement (s : bad) : allBad :=
    ⟨s.valᶜ, proper_compl _ (proper_of_two _ (badPair s)),
      repeatedCompl _ (Finset.mem_filter.mp s.prop).2⟩
  have hd : Function.Injective direct := fun _ _ h =>
    Subtype.ext (congrArg (fun y : allBad => y.val) h)
  have hc : Function.Injective complement := by
    intro s t h
    apply Subtype.ext
    have he : s.valᶜ = t.valᶜ := congrArg Subtype.val h
    simpa using congrArg (fun u : Finset (Fin 9) => uᶜ) he
  have notAcross (s t : bad) : direct s ≠ complement t := by
    intro h
    have he : s.val = t.valᶜ := congrArg Subtype.val h
    have hcards := congrArg Finset.card he
    rw [badPair s, Finset.card_compl, badPair t, Fintype.card_fin] at hcards
    omega
  have packed := card_sum_of_disjoint_encodings direct complement hd hc notAcross
  have bound := historical_binary_rank_four_repeated_subset_count S hgen p hp hpp hp4
  change Nat.card allBad ≤ 42 at bound
  rw [show Nat.card bad = bad.card from by rw [Nat.card_eq_fintype_card, Fintype.card_coe]] at packed
  have splitCard : bad.card + good.card = pairs.card := Finset.card_filter_add_card_filter_not repeated
  have goodCard : 15 ≤ good.card := by omega
  have goodPair (s : Finset (Fin 9)) (hs : s ∈ good) : s.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  have meeting : ∃ s ∈ good, ∃ t ∈ good, s ≠ t ∧ ¬ Disjoint s t := by
    by_contra hnone
    have hdisj : (good : Set (Finset (Fin 9))).PairwiseDisjoint id := by
      intro s hs t ht hst
      by_contra hdj
      exact hnone ⟨s, hs, t, ht, hst, hdj⟩
    have hunion := Finset.card_biUnion (s := good) (t := id) hdisj
    have hsum : (∑ s ∈ good, s.card) = good.card * 2 := by
      calc
        _ = ∑ _s ∈ good, 2 := Finset.sum_congr rfl goodPair
        _ = _ := by simp
    change (good.biUnion id).card = ∑ s ∈ good, s.card at hunion
    rw [hsum] at hunion
    have hcap := Finset.card_le_univ (good.biUnion id)
    rw [Fintype.card_fin, hunion] at hcap
    omega
  obtain ⟨s, hs, t, ht, hne, hdj⟩ := meeting
  exact ⟨s, t, goodPair s hs, goodPair t ht, hne, hdj,
    unique_binary_subset_of_not_repeated S hgen p hp s (Finset.mem_filter.mp hs).2,
    unique_binary_subset_of_not_repeated S hgen p hp t (Finset.mem_filter.mp ht).2⟩

private theorem filter_unique_binary_neighbours
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4)
    (neighbours : Finset (Finset (Fin 9))) (hempty : ∅ ∈ neighbours)
    (hproper : ∀ s ∈ neighbours, s ≠ Finset.univ) :
    ∃ good : Finset (Finset (Fin 9)), neighbours.card ≤ good.card + 43 ∧
      ∀ s ∈ good, s ∈ neighbours ∧ s ≠ ∅ ∧
        ∃! x : S.reachableIn p.val.range, historicalBinarySubset S p x = s := by
  classical
  let proper := neighbours.erase ∅
  let repeated := historicalBinaryRepeated S p
  let bad := proper.filter repeated
  let good := proper.filter (fun s => ¬ repeated s)
  let into (s : bad) : {t : Finset (Fin 9) // t ∈ properBinarySubsets ∧ repeated t} :=
    ⟨s.val, (mem_properBinarySubsets s.val).mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp s.prop).1).1,
        hproper _ (Finset.mem_erase.mp (Finset.mem_filter.mp s.prop).1).2⟩,
      (Finset.mem_filter.mp s.prop).2⟩
  have hinj : Function.Injective into := fun _ _ h => Subtype.ext
    (congrArg (fun y : {t : Finset (Fin 9) // t ∈ properBinarySubsets ∧ repeated t} => y.val) h)
  have hcount := (Nat.card_le_card_of_injective into hinj).trans
    (historical_binary_rank_four_repeated_subset_count S hgen p hp hpp hp4)
  have badCap : bad.card ≤ 42 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcount
    exact hcount
  have hsplit : bad.card + good.card = proper.card := Finset.card_filter_add_card_filter_not repeated
  have hpCard : proper.card = neighbours.card - 1 := Finset.card_erase_of_mem hempty
  refine ⟨good, by omega, ?_⟩
  intro s hs
  obtain ⟨hs', hno⟩ := Finset.mem_filter.mp hs
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hs'
  exact ⟨hmem, hne, unique_binary_subset_of_not_repeated S hgen p hp s hno⟩

/-- Distinct overlapping pairs have at least 21 common and 149 combined
nonempty disjoint partners with unique actual binary representatives. -/
theorem historical_binary_rank_four_unique_disjoint_neighbours
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 2) (hpp : p * p = p) (hp4 : rank(p) = 4)
    (s t : Finset (Fin 9)) (hs : s.card = 2) (ht : t.card = 2) (hst : s ≠ t) (hnd : ¬Disjoint s t) :
    ∃ common combined : Finset (Finset (Fin 9)), 21 ≤ common.card ∧ 149 ≤ combined.card ∧
      (∀ u ∈ common, u ≠ ∅ ∧ Disjoint u s ∧ Disjoint u t ∧
        ∃! x : S.reachableIn p.val.range, historicalBinarySubset S p x = u) ∧
      ∀ u ∈ combined, u ≠ ∅ ∧ (Disjoint u s ∨ Disjoint u t) ∧
        ∃! x : S.reachableIn p.val.range, historicalBinarySubset S p x = u := by
  classical
  let a := sᶜ.powerset
  let b := tᶜ.powerset
  have small : (s ∩ t).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hs
  have pos : 0 < (s ∩ t).card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun he => hnd (Finset.disjoint_iff_inter_eq_empty.mpr he)))
  have interCard : (s ∩ t).card = 1 := by
    by_contra hn
    have htwo : (s ∩ t).card = 2 := by omega
    have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : s ∩ t ⊆ s) (hs.trans htwo.symm).le
    have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : s ∩ t ⊆ t) (ht.trans htwo.symm).le
    exact hst (h1.symm.trans h2)
  have unionCard : (s ∪ t).card = 3 := by
    have h := Finset.card_union_add_card_inter s t
    omega
  have haCard : a.card = 128 := by
    change (sᶜ.powerset).card = _
    rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hs]
    decide
  have hbCard : b.card = 128 := by
    change (tᶜ.powerset).card = _
    rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin, ht]
    decide
  have heq : a ∩ b = (s ∪ t)ᶜ.powerset := by
    ext u
    change u ∈ sᶜ.powerset ∩ tᶜ.powerset ↔ u ∈ (s ∪ t)ᶜ.powerset
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.compl_union, Finset.subset_inter_iff]
  have interN : (a ∩ b).card = 64 := by
    rw [heq, Finset.card_powerset, Finset.card_compl, Fintype.card_fin, unionCard]
    decide
  have unionN : (a ∪ b).card = 192 := by
    have h := Finset.card_union_add_card_inter a b
    omega
  have emptyA : ∅ ∈ a := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have emptyB : ∅ ∈ b := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have aProper (u : Finset (Fin 9)) (hu : u ∈ a) : u ≠ Finset.univ := by
    have h := Finset.card_le_card (Finset.mem_powerset.mp hu)
    rw [Finset.card_compl, Fintype.card_fin, hs] at h
    intro hu'
    rw [hu', Finset.card_univ, Fintype.card_fin] at h
    omega
  have bProper (u : Finset (Fin 9)) (hu : u ∈ b) : u ≠ Finset.univ := by
    have h := Finset.card_le_card (Finset.mem_powerset.mp hu)
    rw [Finset.card_compl, Fintype.card_fin, ht] at h
    intro hu'
    rw [hu', Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨common, hCommon, inCommon⟩ := filter_unique_binary_neighbours S hgen p hp hpp hp4
    (a ∩ b) (Finset.mem_inter.mpr ⟨emptyA, emptyB⟩)
    (fun u h => aProper u (Finset.mem_inter.mp h).1)
  obtain ⟨combined, hCombined, inCombined⟩ := filter_unique_binary_neighbours S hgen p hp hpp hp4
    (a ∪ b) (Finset.mem_union.mpr (Or.inl emptyA))
    (fun u h => (Finset.mem_union.mp h).elim (aProper u) (bProper u))
  have disjA (u : Finset (Fin 9)) (hu : u ∈ a) : Disjoint u s :=
    (Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hu)).symm
  have disjB (u : Finset (Fin 9)) (hu : u ∈ b) : Disjoint u t :=
    (Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hu)).symm
  refine ⟨common, combined, by omega, by omega, ?_, ?_⟩
  · intro u hu
    obtain ⟨hh, hn, hRep⟩ := inCommon u hu
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hh
    exact ⟨hn, disjA u h1, disjB u h2, hRep⟩
  · intro u hu
    obtain ⟨hh, hn, hRep⟩ := inCombined u hu
    exact ⟨hn, (Finset.mem_union.mp hh).imp (disjA u) (disjB u), hRep⟩

end Actual

end Fugue
