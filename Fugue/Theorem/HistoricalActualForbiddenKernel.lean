import Fugue.Theorem.HistoricalForbiddenFiber
import Fugue.Theorem.HistoricalCyclicWordAbsorption

namespace Fugue

local notation "Z5" => ZMod 5
local instance historicalActualForbiddenKernelPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private abbrev labels : Fin 3 ↪ Fin 9 := Fin.castLEEmb (by decide)

set_option maxHeartbeats 1700000 in
/-- A forbidden covector vanishes on the first erasure's relative kernel.
The second erasure fixes that kernel by absorption, and transfers both
matched endpoints into its own image where the sharper fiber bound holds. -/
theorem historical_forbidden_covector_kills_first_cyclic_kernel
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5) (avoids : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (x : p.val.range) (hx : d.first.word.val x.val = 0) : phi x.val = 0 := by
  classical
  let a := d.first.word
  let b := d.second.word
  let U := b.val.range
  let W := p.val.range
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  let : Finite Q := Finite.of_surjective J.mkQ J.mkQ_surjective
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have hb : sem b = ternaryErasure 0 2 := d.second.meaning
  have hTwo := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  have floorTwo (t : S.transitionMonoid) (i j : Fin 9) (h : sem t i ≠ sem t j) : 5 ≤ rnk(t) := by
    let two : Fin 2 ↪ Fin 9 :=
      ⟨fun z => if z = 0 then sem t i else sem t j, by
        intro l r he
        fin_cases l <;> fin_cases r <;> simp_all⟩
    apply hTwo t two
    intro z
    fin_cases z
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
  have commonKer := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb
    d.first.rightAbsorbed d.second.rightAbsorbed hp7
  have hQ : Module.finrank Z5 Q = 3 :=
    finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7
      d.first.imageRank d.second.imageRank commonKer
  have qb := idempotent_preserves_kernel_quotient b.val (congrArg Subtype.val d.second.idempotent)
    J le_sup_right
  have qa := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val d.first.idempotent)
    J le_sup_left
  obtain ⟨empty, full, he, hf, _, _, heQ, hfQ⟩ :=
    stream_pair_constant_words S hgen p a b hp ha hb hpp d.first.idempotent d.second.idempotent
      d.first.rightAbsorbed d.second.rightAbsorbed d.first.imageRank d.second.imageRank floorTwo
  obtain ⟨right, hr, _, hrQ⟩ := stream_paired_endpoint_word S hgen a b ha hb
    d.first.idempotent d.second.idempotent d.first.imageRank d.second.imageRank floorTwo
  let record : U →ₗ[Z5] Q := J.mkQ.comp U.subtype
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨y,rfl⟩ := J.mkQ_surjective q
    exact ⟨⟨b.val y,LinearMap.mem_range_self b.val y⟩,qb y⟩
  let transfer (t : S.transitionMonoid) {V : Submodule Z5 (Fin D → Z5)} (v : S.reachableIn V) :
      S.reachableIn U :=
    S.actOnReachable (b * t) (fun z => LinearMap.mem_range_self b.val (t.val z.val)) v
  let decode (v : S.reachableIn U) :=
    Finset.univ.filter fun i => S.reachedMeaning Function.injective_id v i = 2
  let clean := phi.comp U.subtype
  have cleanAvoid (v : S.reachableIn U) : clean v.val ≠ 0 := by
    obtain ⟨t,ht⟩ := v.prop
    change phi v.val.val ≠ 0
    rw [← ht]
    exact avoids t
  have heFix (v : S.reachableIn U) :
      record (transfer empty v).val = record v.val ∧ decode (transfer empty v) = ∅ := by
    constructor
    · change J.mkQ (b.val (empty.val v.val.val)) = J.mkQ v.val.val
      rw [qb, heQ]
    · ext i
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, he]
      change (1 : Fin 9) = 2 ↔ False
      decide
  have hfFix (v : S.reachableIn U) :
      record (transfer full v).val = record v.val ∧ decode (transfer full v) = Finset.univ := by
    constructor
    · change J.mkQ (b.val (full.val v.val.val)) = J.mkQ v.val.val
      rw [qb, hfQ]
    · ext i
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, hf]
      exact ⟨fun _ => trivial, fun _ => rfl⟩
  have source (f : NineTernarySurjections) :
      ∃ v : S.reachableIn W, S.reachedMeaning Function.injective_id v = fun i => labels (f.val i) := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    rw [hp]
    have hl (j : Fin 3) : prefixRetraction (by decide : 0 < 9) 3 (labels j) = labels j := by
      fin_cases j <;> rfl
    exact hl (f.val i)
  let low (f : NineTernarySurjections) := transfer a (source f).choose
  let high (f : NineTernarySurjections) := transfer right (source f).choose
  have hEndpoints (f : NineTernarySurjections) :
      record (low f).val = record (high f).val ∧ decode (low f) = ternaryLowerEndpoint f.val ∧
        decode (high f) = ternaryUpperEndpoint f.val := by
    refine ⟨?_, ?_, ?_⟩
    · change J.mkQ (b.val (a.val (source f).choose.val.val)) =
        J.mkQ (b.val (right.val (source f).choose.val.val))
      rw [qb, qb, hrQ]
    · ext i
      simp only [decode, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, ha, (source f).choose_spec]
      have hl (j : Fin 3) : ternaryErasure 0 2 (ternaryErasure 2 1 (labels j)) = 2 ↔ j = 0 := by
        fin_cases j <;> decide
      exact hl (f.val i)
    · ext i
      simp only [decode, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, hr, (source f).choose_spec]
      have hl (j : Fin 3) : ternaryErasure 0 2 (ternaryErasure 2 0 (labels j)) = 2 ↔ j ≠ 1 := by
        fin_cases j <;> decide
      exact hl (f.val i)
  have absorbing : a * b * a = a * b :=
    (historical_cyclic_word_absorption_from_actual_erasures S hgen p hp hpp hp7 d).1
  have hAx := congrArg (fun t : S.transitionMonoid => t.val x.val) absorbing
  change a.val (b.val (a.val x.val)) = a.val (b.val x.val) at hAx
  rw [hx, map_zero, map_zero] at hAx
  have heldB : b.val (b.val x.val) = b.val x.val :=
    congrArg (fun t : S.transitionMonoid => t.val x.val) d.second.idempotent
  have kill : b.val x.val - x.val ∈ a.val.ker ⊓ b.val.ker := by
    constructor
    · exact LinearMap.mem_ker.mpr (by rw [map_sub, ← hAx, hx, sub_self])
    · exact LinearMap.mem_ker.mpr (by rw [map_sub, heldB, sub_self])
  rw [commonKer] at kill
  have lands (t : S.transitionMonoid) (ht : p * t = t) (z : Fin D → Z5) : t.val z ∈ W :=
    ⟨t.val z,congrArg (fun v : S.transitionMonoid => v.val z) ht⟩
  have hdiff : b.val x.val - x.val ∈ W := W.sub_mem (lands b d.second.leftAbsorbed x.val) x.prop
  have kept := (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp hdiff
  have hfix : b.val x.val = x.val := sub_eq_zero.mp (kept.symm.trans (LinearMap.mem_ker.mp kill))
  let y : U := ⟨x.val,⟨x.val,hfix⟩⟩
  have hy : record y = 0 := (Submodule.Quotient.mk_eq_zero J).mpr
    ((show a.val.ker ≤ J from le_sup_left) (LinearMap.mem_ker.mpr hx))
  exact forbidden_covector_vanishes_on_binary_record_kernel record onto d.second.imageRank hQ clean
    (S.reachableIn U) cleanAvoid decode (transfer empty) (transfer full) heFix hfFix low high hEndpoints y hy

/-- Every forbidden covector in the full state space factors through the
common quotient of an actual cyclic triple inside the rank-seven corner. -/
theorem historical_forbidden_covector_kills_cyclic_kernel_sum
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5) (avoids : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    (d.first.word.val.ker.comap p.val.range.subtype ⊔
      d.second.word.val.ker.comap p.val.range.subtype ⊔
      d.third.word.val.ker.comap p.val.range.subtype : Submodule Z5 p.val.range) ≤
      (phi.comp p.val.range.subtype).ker := by
  let W := p.val.range
  let a := d.first.word
  let b := d.second.word
  let c := d.third.word
  let u := d.advance
  let v := d.reverse
  let previous (x : W) : W :=
    ⟨v.val x.val, ⟨v.val x.val,
      congrArg (fun t : S.transitionMonoid => t.val x.val) d.reverseLeft⟩⟩
  have advance_returns (x : W) : u.val (previous x).val = x.val :=
    (congrArg (fun t : S.transitionMonoid => t.val x.val) d.advanceReverse).trans
      ((LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp x.prop)
  have backward (r s : S.transitionMonoid) (h : u * r * v = s) (hr : p * r = r) :
      r * v = v * s := by
    have hvu : v * u = p := d.reverseAdvance
    calc
      r * v = ((v * u) * r) * v := by rw [hvu,hr]
      _ = v * (u * r * v) := by simp only [mul_assoc]
      _ = v * s := congrArg (fun t => v * t) h
  have prevInFirst (x : W) (hx : b.val x.val = 0) : a.val (previous x).val = 0 := by
    have h := congrArg (fun t : S.transitionMonoid => t.val x.val)
      (backward a b d.firstToSecond d.first.leftAbsorbed)
    change a.val (v.val x.val) = v.val (b.val x.val) at h
    rw [hx, map_zero] at h
    exact h
  have prevInSecond (x : W) (hx : c.val x.val = 0) : b.val (previous x).val = 0 := by
    have h := congrArg (fun t : S.transitionMonoid => t.val x.val)
      (backward b c d.secondToThird d.second.leftAbsorbed)
    change b.val (v.val x.val) = v.val (c.val x.val) at h
    rw [hx, map_zero] at h
    exact h
  have precompose (psi : (Fin D → Z5) →ₗ[Z5] Z5)
      (hpsi : ∀ t : S.transitionMonoid, psi (t.val S.initial) ≠ 0) :
      ∀ t : S.transitionMonoid, (psi.comp u.val) (t.val S.initial) ≠ 0 :=
    fun t => hpsi (u * t)
  have killsSecond (psi : (Fin D → Z5) →ₗ[Z5] Z5)
      (hpsi : ∀ t : S.transitionMonoid, psi (t.val S.initial) ≠ 0)
      (x : W) (hx : b.val x.val = 0) : psi x.val = 0 := by
    have h := historical_forbidden_covector_kills_first_cyclic_kernel S hgen p hp hpp hp7 d
      (psi.comp u.val) (precompose psi hpsi) (previous x) (prevInFirst x hx)
    change psi (u.val (previous x).val) = 0 at h
    rwa [advance_returns] at h
  have killsThird (x : W) (hx : c.val x.val = 0) : phi x.val = 0 := by
    have h := killsSecond (phi.comp u.val) (precompose phi avoids) (previous x) (prevInSecond x hx)
    change phi (u.val (previous x).val) = 0 at h
    rwa [advance_returns] at h
  apply sup_le (sup_le ?_ ?_) ?_
  · intro x hx
    exact LinearMap.mem_ker.mpr
      (historical_forbidden_covector_kills_first_cyclic_kernel S hgen p hp hpp hp7 d phi avoids x
        (LinearMap.mem_ker.mp hx))
  · intro x hx
    exact LinearMap.mem_ker.mpr (killsSecond phi avoids x (LinearMap.mem_ker.mp hx))
  · intro x hx
    exact LinearMap.mem_ker.mpr (killsThird x (LinearMap.mem_ker.mp hx))

/-- Two constant outcomes use two slots in a binary record cell. The
remaining actual endpoints provide at most 226 distinct ternary meanings. -/
theorem ternary_endpoint_fiber_capacity_two_hundred_twenty_six
    {X : Type*} [Finite X] (decode : X → Finset (Fin 9)) (h25 : Nat.card X ≤ 25)
    (empty : ∅ ∈ Set.range decode) (full : Finset.univ ∈ Set.range decode) :
    Nat.card {f : NineTernarySurjections //
      ternaryLowerEndpoint f.val ∈ Set.range decode ∧ ternaryUpperEndpoint f.val ∈ Set.range decode} ≤ 226 := by
  let family := nontrivialFiberFamily decode
  let code (f : {m : NineTernarySurjections //
      ternaryLowerEndpoint m.val ∈ Set.range decode ∧ ternaryUpperEndpoint m.val ∈ Set.range decode}) :
      StrictComparablePairs family :=
    let h := ternary_endpoints_proper f.val.prop
    ⟨(⟨ternaryLowerEndpoint f.val.val,h.1,h.2.1,f.prop.1⟩,
       ⟨ternaryUpperEndpoint f.val.val,h.2.2.1,h.2.2.2,f.prop.2⟩),
      ternary_endpoints_strict f.val.prop⟩
  have hinj : Function.Injective code := by
    intro f g h
    exact Subtype.ext (Subtype.ext (ternary_endpoints_determine
      (congrArg (fun p : StrictComparablePairs family => p.val.1.val) h)
      (congrArg (fun p : StrictComparablePairs family => p.val.2.val) h)))
  exact (Nat.card_le_card_of_injective code hinj).trans
    (proper_nine_subset_strict_pairs_le_two_hundred_twenty_six family
      (fun s h => ⟨h.1,h.2.1⟩) (card_nontrivialFiberFamily_le_twenty_three decode h25 empty full))

set_option maxHeartbeats 2000000 in
/-- In the actual rank-seven corner two globally forbidden covectors always
restrict to the same projective direction. -/
theorem historical_rank_seven_forbidden_covectors_restrict_proportionally
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (phi psi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (avoidPsi : ∀ t : S.transitionMonoid, psi (t.val S.initial) ≠ 0) :
    ∃ a : Z5, psi.comp p.val.range.subtype = a • phi.comp p.val.range.subtype := by
  classical
  obtain ⟨d⟩ := historical_rank_seven_ternary_select_cyclic_rank_five_erasures S hgen p hp hpp hp7
  let a := d.first.word
  let b := d.second.word
  let U := b.val.range
  let W := p.val.range
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  let : Finite Q := Finite.of_surjective J.mkQ J.mkQ_surjective
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have hb : sem b = ternaryErasure 0 2 := d.second.meaning
  have hTwo := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  have floorTwo (t : S.transitionMonoid) (i j : Fin 9) (h : sem t i ≠ sem t j) : 5 ≤ rnk(t) := by
    let two : Fin 2 ↪ Fin 9 :=
      ⟨fun z => if z = 0 then sem t i else sem t j, by
        intro l r he
        fin_cases l <;> fin_cases r <;> simp_all⟩
    apply hTwo t two
    intro z
    fin_cases z
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
  have commonKer := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb
    d.first.rightAbsorbed d.second.rightAbsorbed hp7
  have hQ : Module.finrank Z5 Q = 3 :=
    finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7
      d.first.imageRank d.second.imageRank commonKer
  have qb := idempotent_preserves_kernel_quotient b.val (congrArg Subtype.val d.second.idempotent)
    J le_sup_right
  have qa := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val d.first.idempotent)
    J le_sup_left
  obtain ⟨empty, full, he, hf, _, _, heQ, hfQ⟩ :=
    stream_pair_constant_words S hgen p a b hp ha hb hpp d.first.idempotent d.second.idempotent
      d.first.rightAbsorbed d.second.rightAbsorbed d.first.imageRank d.second.imageRank floorTwo
  obtain ⟨right, hr, _, hrQ⟩ := stream_paired_endpoint_word S hgen a b ha hb
    d.first.idempotent d.second.idempotent d.first.imageRank d.second.imageRank floorTwo
  let record : U →ₗ[Z5] Q := J.mkQ.comp U.subtype
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨y,rfl⟩ := J.mkQ_surjective q
    exact ⟨⟨b.val y,LinearMap.mem_range_self b.val y⟩,qb y⟩
  let transfer (t : S.transitionMonoid) {V : Submodule Z5 (Fin D → Z5)} (v : S.reachableIn V) :
      S.reachableIn U :=
    S.actOnReachable (b * t) (fun z => LinearMap.mem_range_self b.val (t.val z.val)) v
  let decode (v : S.reachableIn U) :=
    Finset.univ.filter fun i => S.reachedMeaning Function.injective_id v i = 2
  have heFix (v : S.reachableIn U) :
      record (transfer empty v).val = record v.val ∧ decode (transfer empty v) = ∅ := by
    constructor
    · change J.mkQ (b.val (empty.val v.val.val)) = J.mkQ v.val.val
      rw [qb, heQ]
    · ext i
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, he]
      change (1 : Fin 9) = 2 ↔ False
      decide
  have hfFix (v : S.reachableIn U) :
      record (transfer full v).val = record v.val ∧ decode (transfer full v) = Finset.univ := by
    constructor
    · change J.mkQ (b.val (full.val v.val.val)) = J.mkQ v.val.val
      rw [qb, hfQ]
    · ext i
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, hf]
      exact ⟨fun _ => trivial, fun _ => rfl⟩
  have source (f : NineTernarySurjections) :
      ∃ v : S.reachableIn W, S.reachedMeaning Function.injective_id v = fun i => labels (f.val i) := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    rw [hp]
    have hl (j : Fin 3) : prefixRetraction (by decide : 0 < 9) 3 (labels j) = labels j := by
      fin_cases j <;> rfl
    exact hl (f.val i)
  let low (f : NineTernarySurjections) := transfer a (source f).choose
  let high (f : NineTernarySurjections) := transfer right (source f).choose
  have hEndpoints (f : NineTernarySurjections) :
      record (low f).val = record (high f).val ∧ decode (low f) = ternaryLowerEndpoint f.val ∧
        decode (high f) = ternaryUpperEndpoint f.val := by
    refine ⟨?_, ?_, ?_⟩
    · change J.mkQ (b.val (a.val (source f).choose.val.val)) =
        J.mkQ (b.val (right.val (source f).choose.val.val))
      rw [qb, qb, hrQ]
    · ext i
      simp only [decode, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, ha, (source f).choose_spec]
      have hl (j : Fin 3) : ternaryErasure 0 2 (ternaryErasure 2 1 (labels j)) = 2 ↔ j = 0 := by
        fin_cases j <;> decide
      exact hl (f.val i)
    · ext i
      simp only [decode, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, map_mul, hb, hr, (source f).choose_spec]
      have hl (j : Fin 3) : ternaryErasure 0 2 (ternaryErasure 2 0 (labels j)) = 2 ↔ j ≠ 1 := by
        fin_cases j <;> decide
      exact hl (f.val i)

  let Point (q : Q) := {v : S.reachableIn U // record v.val = q}
  let dec (q : Q) (v : Point q) := decode v.val
  let fits (m : NineTernarySurjections) (q : Q) :=
    ternaryLowerEndpoint m.val ∈ Set.range (dec q) ∧ ternaryUpperEndpoint m.val ∈ Set.range (dec q)
  have capacity (q : Q) : Nat.card {m // fits m q} ≤ 226 := by
    by_cases hq : Nonempty (Point q)
    · obtain ⟨x⟩ := hq
      have e : ∅ ∈ Set.range (dec q) := ⟨⟨transfer empty x.val,
        (heFix x.val).1.trans x.prop⟩,(heFix x.val).2⟩
      have f : Finset.univ ∈ Set.range (dec q) := ⟨⟨transfer full x.val,
        (hfFix x.val).1.trans x.prop⟩,(hfFix x.val).2⟩
      exact ternary_endpoint_fiber_capacity_two_hundred_twenty_six (dec q)
        (card_reachable_record_fiber_le_twenty_five record onto d.second.imageRank hQ (S.reachableIn U) q)
        e f
    · have emptySize : IsEmpty {m // fits m q} := ⟨fun m => by
        obtain ⟨x,_⟩ := m.prop.1
        exact hq ⟨x⟩⟩
      rw [(Nat.card_eq_zero.mpr (Or.inl emptySize) : Nat.card {m // fits m q} = 0)]
      decide
  let rel (t : S.transitionMonoid) := t.val.ker.comap W.subtype
  let H := rel a ⊔ rel b ⊔ rel d.third.word
  have spanKill (theta : (Fin D → Z5) →ₗ[Z5] Z5)
      (avoids : ∀ t : S.transitionMonoid, theta (t.val S.initial) ≠ 0) :
      H ≤ (theta.comp W.subtype).ker :=
    historical_forbidden_covector_kills_cyclic_kernel_sum S hgen p hp hpp hp7 d theta avoids
  have pKills (theta : (Fin D → Z5) →ₗ[Z5] Z5)
      (avoids : ∀ t : S.transitionMonoid, theta (t.val S.initial) ≠ 0) :
      J ≤ (theta.comp p.val).ker := by
    let into (x : Fin D → Z5) : W := ⟨p.val x,LinearMap.mem_range_self p.val x⟩
    have onOne (t : S.transitionMonoid) (ht : t * p = t) (inH : rel t ≤ H) :
        t.val.ker ≤ (theta.comp p.val).ker := by
      intro y hy
      have hg : t.val (p.val y) = 0 :=
        (congrArg (fun op : S.transitionMonoid => op.val y) ht).trans (LinearMap.mem_ker.mp hy)
      have hRel : into y ∈ rel t := LinearMap.mem_ker.mpr hg
      have hzero := LinearMap.mem_ker.mp (spanKill theta avoids (inH hRel))
      exact LinearMap.mem_ker.mpr hzero
    exact sup_le (onOne a d.first.rightAbsorbed (le_sup_left.trans le_sup_left))
      (onOne b d.second.rightAbsorbed (le_sup_right.trans le_sup_left))
  let phiQ := J.liftQ (phi.comp p.val) (pKills phi avoidPhi)
  let psiQ := J.liftQ (psi.comp p.val) (pKills psi avoidPsi)
  have peval (y : Fin D → Z5) : phiQ (J.mkQ y) = phi (p.val y) := rfl
  have seval (y : Fin D → Z5) : psiQ (J.mkQ y) = psi (p.val y) := rfl
  have pHere (x : W) : p.val x.val = x.val :=
    (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp x.prop
  have pOnU (x : U) : p.val x.val = x.val := by
    obtain ⟨y,hy⟩ := x.prop
    rw [← hy]
    exact congrArg (fun t : S.transitionMonoid => t.val y) d.second.leftAbsorbed
  have hLeft : phiQ ≠ 0 := by
    intro he
    have heval := peval S.initial
    rw [he,LinearMap.zero_apply] at heval
    exact avoidPhi p heval.symm
  by_contra hnone
  have hInd (a : Z5) : psiQ ≠ a • phiQ := by
    intro he
    apply hnone
    refine ⟨a, LinearMap.ext (fun x => ?_)⟩
    have eq := congrArg (fun t : Q →ₗ[Z5] Z5 => t (J.mkQ x.val)) he
    change psiQ (J.mkQ x.val) = a * phiQ (J.mkQ x.val) at eq
    rw [seval,peval,pHere] at eq
    exact eq
  apply historical_record_cover_rules_out_two_independent_forbidden_covectors hQ phiQ psiQ hLeft
    hInd fits ?_ capacity
  intro m
  obtain ⟨he,hl,hr⟩ := hEndpoints m
  let v := low m
  refine ⟨record v.val,⟨⟨⟨low m,rfl⟩,hl⟩,⟨⟨high m,he.symm⟩,hr⟩⟩,?_ ,?_⟩
  · change phiQ (J.mkQ v.val.val) ≠ 0
    rw [peval,pOnU]
    obtain ⟨t,ht⟩ := v.prop
    rw [← ht]
    exact avoidPhi t
  · change psiQ (J.mkQ v.val.val) ≠ 0
    rw [seval,pOnU]
    obtain ⟨t,ht⟩ := v.prop
    rw [← ht]
    exact avoidPsi t

end Actual
end Fugue
