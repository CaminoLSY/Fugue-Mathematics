import Fugue.Theorem.HistoricalActualCycleOrder
import Fugue.Theorem.FiveLinearTernaryPower
import Fugue.Theorem.HistoricalBinaryFiber

namespace Fugue
local notation "Z5" => ZMod 5
local instance historicalCycleRecordPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A change of moving rank at least six cannot preserve a three-dimensional
record on more than a five-dimensional subspace of a seven-dimensional space. -/
theorem card_record_preserving_space_le_three_thousand_one_hundred_twenty_five
    {W Q : Type*} [AddCommGroup W] [Module Z5 W] [FiniteDimensional Z5 W] [Finite W]
    [AddCommGroup Q] [Module Z5 Q]
    (R : Module.End Z5 W) (record : W →ₗ[Z5] Q)
    (hW : Module.finrank Z5 W = 7) (hQ : Module.finrank Z5 Q = 3)
    (onto : Function.Surjective record) (hR : 6 ≤ Module.finrank Z5 R.range) :
    Nat.card (record.comp R).ker ≤ 3125 := by
  let E := (record.comp R).ker
  let J := record.ker
  let restricted : E →ₗ[Z5] J :=
    LinearMap.codRestrict J (R.comp E.subtype) fun x => x.property
  have hJ := record.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, hQ, hW] at hJ
  have dimRker := R.finrank_range_add_finrank_ker
  rw [hW] at dimRker
  have hkerLe : Module.finrank Z5 restricted.ker ≤ Module.finrank Z5 R.ker := by
    let inject : restricted.ker →ₗ[Z5] R.ker :=
      LinearMap.codRestrict R.ker (E.subtype.comp restricted.ker.subtype) fun x => by
        exact congrArg Subtype.val x.property
    apply LinearMap.finrank_le_finrank_of_injective (f := inject)
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : R.ker => t.val) h))
  have hrangeLe : Module.finrank Z5 restricted.range ≤ Module.finrank Z5 J :=
    Submodule.finrank_le _
  change 3 + Module.finrank Z5 J = 7 at hJ
  have hE := restricted.finrank_range_add_finrank_ker
  have hDim : Module.finrank Z5 E ≤ 5 := by omega
  let : Fintype E := Fintype.ofFinite _
  change Nat.card E ≤ 3125
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card]
  exact Nat.pow_le_pow_right (by decide : 0 < 5) hDim


open scoped BigOperators

/-- With at most `limit` meanings per record and at most `single` meanings
supported by one record, count all supported meanings by double incidence. -/
theorem record_incidence_card_bound
    {Meaning Record Slot : Type*} [Finite Meaning] [Finite Record] [Finite Slot]
    (fits : Meaning → Record → Prop) (limit : ℕ)
    (covered : ∀ m, ∃ q, fits m q)
    (recordBound : ∀ q, Nat.card {m // fits m q} ≤ limit)
    (singleCode : {m // ∃! q, fits m q} ↪ Slot) :
    2 * Nat.card Meaning ≤ Nat.card Record * limit + Nat.card Slot := by
  classical
  let := Fintype.ofFinite Meaning
  let := Fintype.ofFinite Record
  let rows (m : Meaning) := Finset.univ.filter (fits m)
  let cols (q : Record) := Finset.univ.filter fun m => fits m q
  let single := Finset.univ.filter fun m : Meaning => (rows m).card = 1
  have hrow (m : Meaning) : 0 < (rows m).card := by
    obtain ⟨q, hq⟩ := covered m
    exact Finset.card_pos.mpr ⟨q, by simp [rows, hq]⟩
  have hcol (q : Record) : (cols q).card ≤ limit := by
    let e : ↥(cols q) ↪ {m // fits m q} :=
      ⟨fun m => ⟨m.val, (Finset.mem_filter.mp m.prop).2⟩,
        fun _ _ h => Subtype.ext (congrArg (fun x : {m // fits m q} => x.val) h)⟩
    have hc := (Nat.card_le_card_of_injective e e.injective).trans (recordBound q)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  let singleEmbed : ↥single ↪ {m // ∃! q, fits m q} :=
    ⟨fun m => ⟨m.val, by
      have hsize := (Finset.mem_filter.mp m.prop).2
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hsize
      refine ⟨q, ?_, ?_⟩
      · have hmem : q ∈ rows m.val := hq.symm ▸ Finset.mem_singleton_self q
        exact (Finset.mem_filter.mp hmem).2
      · intro r hr
        have hmem : r ∈ rows m.val := by simp [rows, hr]
        rwa [hq, Finset.mem_singleton] at hmem⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : {m // ∃! q, fits m q} => x.val) h)⟩
  have hsingle := Nat.card_le_card_of_injective (singleEmbed.trans singleCode)
    (singleEmbed.trans singleCode).injective
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hsingle
  have htranspose : (∑ m : Meaning, (rows m).card) = ∑ q : Record, (cols q).card := by
    calc
      (∑ m : Meaning, (rows m).card) =
          ∑ m : Meaning, ∑ q : Record, if fits m q then (1 : ℕ) else 0 := by
        simp only [rows, Finset.sum_boole, Nat.cast_id]
      _ = ∑ q : Record, ∑ m : Meaning, if fits m q then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ q : Record, (cols q).card := by
        simp only [cols, Finset.sum_boole, Nat.cast_id]
  have htotal : (∑ q : Record, (cols q).card) ≤ Fintype.card Record * limit := by
    calc
      (∑ q : Record, (cols q).card) ≤ ∑ _q : Record, limit :=
        Finset.sum_le_sum fun q _ => hcol q
      _ = Fintype.card Record * limit := by simp
  have htwo : (∑ _m : Meaning, 2) ≤ ∑ m : Meaning, ((rows m).card + if m ∈ single then 1 else 0) := by
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : m ∈ single
    · simp only [ite_eq_left hm, (Finset.mem_filter.mp hm).2]
      decide
    · rw [ite_eq_right hm, add_zero]
      have hne : (rows m).card ≠ 1 := by simpa [single] using hm
      have := hrow m
      omega
  rw [Finset.sum_add_distrib, htranspose, Finset.sum_boole,
    show (Finset.univ.filter fun m => m ∈ single) = single by simp,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_id] at htwo
  rw [Nat.card_eq_fintype_card (α := Meaning), Nat.card_eq_fintype_card (α := Record)]
  omega


/-- Matching binary endpoints cap every quotient cell, while a cube acting
as semantic identity preserves a single-record meaning's quotient value. -/
theorem seven_dimensional_cycle_cube_eq_of_record_capacity
    {W Q : Type*} [AddCommGroup W] [Module Z5 W] [FiniteDimensional Z5 W] [Finite W]
    [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q] [Finite Q]
    (T : Module.End Z5 W) (record : W →ₗ[Z5] Q)
    (hW : Module.finrank Z5 W = 7) (hQ : Module.finrank Z5 Q = 3)
    (onto : Function.Surjective record) (hT : T ^ 9 = 1)
    (fits : NineTernarySurjections → Q → Prop)
    (recordBound : ∀ q, Nat.card {m // fits m q} ≤ 253)
    (point : NineTernarySurjections ↪ W)
    (startFits : ∀ m, fits m (record (point m)))
    (cubeFits : ∀ m, fits m (record ((T ^ 3) (point m)))) :
    T ^ 3 = 1 := by
  classical
  by_contra hne
  let R : Module.End Z5 W := T ^ 3 - 1
  have hr := five_linear_ninth_root_nontrivial_cube_moving_rank T hT hne
  have henough := card_record_preserving_space_le_three_thousand_one_hundred_twenty_five
    R record hW hQ onto hr
  let singletonPoint : {m // ∃! q, fits m q} ↪ (record.comp R).ker :=
    ⟨fun m => ⟨point m.val, by
      have same := (m.prop.unique (cubeFits m.val) (startFits m.val))
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
        map_sub, sub_eq_zero]
      exact same⟩, fun _ _ h => Subtype.ext (point.injective (congrArg (fun v : (record.comp R).ker => v.val) h))⟩
  have hcount := record_incidence_card_bound fits 253 (fun m => ⟨_, startFits m⟩) recordBound singletonPoint
  let : Fintype Q := Fintype.ofFinite _
  have h125 : Nat.card Q = 125 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card, hQ]
    decide
  rw [h125] at hcount
  have := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega


section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))
private abbrev ternaryIdentity : Function.End (Fin 9) := prefixRetraction (by decide) 3
private abbrev threeToNine (i : Fin 3) : Fin 9 := i.castLE (by decide)

set_option maxHeartbeats 2500000 in
/-- The actual rank-seven ternary corner has inverse lifts with the exact
three-cycle law. A ninth-order lift would violate the paired record capacity. -/
theorem historical_rank_seven_ternary_cycle_lift_exact
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = ternaryIdentity) (hpp : p * p = p) (hp7 : rnk(p) = 7) :
    ∃ u v : S.transitionMonoid, sem u = forwardTernaryCycle ∧ sem v = inverseTernaryCycle ∧
      p * u = u ∧ u * p = u ∧ p * v = v ∧ v * p = v ∧ u * v = p ∧ v * u = p ∧ u * u = v := by
  classical
  obtain ⟨u,v,hu,hv,huL,huR,hvL,hvR,huv,hvu,h9⟩ :=
    historical_rank_seven_ternary_cycle_lift_ninth_power S hgen p hp hpp hp7
  obtain ⟨d⟩ := historical_rank_seven_ternary_select_cyclic_rank_five_erasures S hgen p hp hpp hp7
  let a := d.first.word
  let b := d.second.word
  let W := p.val.range
  let U := a.val.range
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  let : Finite Q := Finite.of_surjective J.mkQ J.mkQ_surjective
  have ha := d.first.meaning
  have hb := d.second.meaning
  have hTwo := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  have floorTwo (t : S.transitionMonoid) (i j : Fin 9) (h : sem t i ≠ sem t j) : 5 ≤ rnk(t) := by
    let labels : Fin 2 ↪ Fin 9 :=
      ⟨fun z => if z = 0 then sem t i else sem t j, by
        intro x y he
        fin_cases x <;> fin_cases y <;> simp_all⟩
    apply hTwo t labels
    intro z
    fin_cases z
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  have hQ := finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7
    d.first.imageRank d.second.imageRank
    (stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb
      d.first.rightAbsorbed d.second.rightAbsorbed hp7)
  have qA := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val d.first.idempotent)
    J le_sup_left
  obtain ⟨empty,full,hempty,hfull,heLeft,hfLeft,heQ,hfQ⟩ :=
    stream_pair_constant_words S hgen p a b hp ha hb hpp d.first.idempotent d.second.idempotent
      d.first.rightAbsorbed d.second.rightAbsorbed d.first.imageRank d.second.imageRank floorTwo
  obtain ⟨right,hright,hrLeft,hrQ⟩ := stream_paired_endpoint_word S hgen a b ha hb d.first.idempotent
    d.second.idempotent d.first.imageRank d.second.imageRank floorTwo
  have lands (t : S.transitionMonoid) (h : a * t = t) (x : Fin D → Z5) : t.val x ∈ U :=
    ⟨t.val x, congrArg (fun r : S.transitionMonoid => r.val x) h⟩
  let record : W →ₗ[Z5] Q := J.mkQ.comp W.subtype
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨x,rfl⟩ := J.mkQ_surjective q
    refine ⟨⟨a.val x, ⟨a.val x, congrArg (fun r : S.transitionMonoid => r.val x) d.first.leftAbsorbed⟩⟩, ?_⟩
    exact qA x
  let ubin : U →ₗ[Z5] Q := linearPairRecord a.val b.val
  let Point (q : Q) := {x : S.reachableIn U // ubin x.val = q}
  let dec (q : Q) (x : Point q) : Finset (Fin 9) :=
    Finset.univ.filter fun i => S.reachedMeaning Function.injective_id x.val i = 0
  let fits (m : NineTernarySurjections) (q : Q) :=
    ternaryLowerEndpoint m.val ∈ Set.range (dec q) ∧ ternaryUpperEndpoint m.val ∈ Set.range (dec q)
  have constants (q : Q) (x : Point q) :
      ∅ ∈ Set.range (dec q) ∧ Finset.univ ∈ Set.range (dec q) := by
    let erase := S.actOnReachable empty (fun y : U => lands empty heLeft y.val) x.val
    let fill := S.actOnReachable full (fun y : U => lands full hfLeft y.val) x.val
    have erQ : ubin erase.val = q := (heQ x.val.val.val).trans x.property
    have fiQ : ubin fill.val = q := (hfQ x.val.val.val).trans x.property
    refine ⟨⟨⟨erase,erQ⟩, ?_⟩, ⟨⟨fill,fiQ⟩, ?_⟩⟩
    · ext i
      simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, hempty]
      change (1 : Fin 9) = 0 ↔ False
      decide
    · ext i
      simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, hfull]
      exact ⟨fun _ => trivial, fun _ => rfl⟩
  have recordBound (q : Q) : Nat.card {m // fits m q} ≤ 253 := by
    by_cases hq : Nonempty (Point q)
    · obtain ⟨x⟩ := hq
      have cap25 := card_reachable_record_fiber_le_twenty_five ubin
        (linearPairRecord_surjective a.val b.val (congrArg Subtype.val d.first.idempotent))
        d.first.imageRank hQ (S.reachableIn U) q
      let code := ternaryCodeFromBinaryFiber (dec q) cap25 (constants q x).1 (constants q x).2
        (fun f => ternaryLowerEndpoint f ∈ Set.range (dec q) ∧ ternaryUpperEndpoint f ∈ Set.range (dec q))
        (fun _ hf => hf)
      let e : {m // fits m q} ↪ Fin 238 :=
        ⟨fun m => code ⟨m.val.val,m.val.prop,m.prop⟩, by
          intro f g h
          have hh := code.injective h
          exact Subtype.ext (Subtype.ext (congrArg (fun z : {f : Fin 9 → Fin 3 // Function.Surjective f ∧ (ternaryLowerEndpoint f ∈ Set.range (dec q) ∧ ternaryUpperEndpoint f ∈ Set.range (dec q))} => z.val) hh))⟩
      exact (Nat.card_le_card_of_injective e e.injective).trans (by rw [Nat.card_fin]; decide)
    · have : IsEmpty {m // fits m q} := ⟨fun m => by
        obtain ⟨x, _⟩ := m.prop.1
        exact hq ⟨x⟩⟩
      rw [(Nat.card_eq_zero.mpr (Or.inl this) : Nat.card {m // fits m q} = 0)]
      decide
  have fit_of_point (m : NineTernarySurjections) (x : S.reachableIn W)
      (meaning : S.reachedMeaning Function.injective_id x = fun i => threeToNine (m.val i)) :
      fits m (record x.val) := by
    let low := S.actOnReachable a (fun y : W => LinearMap.mem_range_self a.val y.val) x
    let high := S.actOnReachable right (fun y : W => lands right hrLeft y.val) x
    have lowQ : ubin low.val = record x.val := qA x.val.val
    have highQ : ubin high.val = record x.val := (hrQ x.val.val).symm.trans lowQ
    refine ⟨⟨⟨low,lowQ⟩, ?_⟩, ⟨⟨high,highQ⟩, ?_⟩⟩
    · ext i
      simp only [dec, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, meaning, ha]
      have label (j : Fin 3) : ternaryErasure 2 1 (threeToNine j) = 0 ↔ j = 0 := by
        fin_cases j <;> decide
      exact label (m.val i)
    · ext i
      simp only [dec, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [S.reachedMeaning_actOnReachable Function.injective_id, meaning, hright]
      have label (j : Fin 3) : ternaryErasure 2 0 (threeToNine j) = 0 ↔ j ≠ 1 := by
        fin_cases j <;> decide
      exact label (m.val i)
  have source (m : NineTernarySurjections) :
      ∃ x : S.reachableIn W, S.reachedMeaning Function.injective_id x = fun i => threeToNine (m.val i) := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    rw [hp]
    have label (j : Fin 3) : ternaryIdentity (threeToNine j) = threeToNine j := by
      fin_cases j <;> rfl
    exact label (m.val i)
  let point : NineTernarySurjections ↪ W :=
    ⟨fun m => (source m).choose.val, by
      intro m n h
      have he : (source m).choose = (source n).choose := Subtype.ext h
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact congrArg (fun j : Fin 9 => j.val) (congrFun ((source m).choose_spec.symm.trans
        ((congrArg (S.reachedMeaning Function.injective_id) he).trans (source n).choose_spec)) i)⟩
  have uLands (x : W) : u.val x.val ∈ W :=
    ⟨u.val x.val, congrArg (fun r : S.transitionMonoid => r.val x.val) huL⟩
  let T : Module.End Z5 W := LinearMap.codRestrict W (u.val.comp W.subtype) uLands
  have applyPower (n : ℕ) (x : W) : ((T ^ n) x : (Fin D → Z5)) = (u ^ n).val x.val := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
      rfl
  have hp9 : T ^ 9 = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((T ^ 9) x : (Fin D → Z5)) = x.val
    rw [applyPower,h9]
    obtain ⟨z,hz⟩ := x.property
    rw [← hz]
    exact congrArg (fun r : S.transitionMonoid => r.val z) hpp
  have cubeLands (x : W) : (u ^ 3).val x.val ∈ W := by
    have hl : p * u ^ 3 = u ^ 3 := by rw [pow_succ', ← mul_assoc, huL]
    exact ⟨(u ^ 3).val x.val, congrArg (fun r : S.transitionMonoid => r.val x.val) hl⟩
  have cubeMeaning : sem (u ^ 3) = sem p := by
    rw [map_pow,hu,hp]
    funext i
    fin_cases i <;> decide
  have cubeFits (m : NineTernarySurjections) : fits m (record ((T ^ 3) (point m))) := by
    let x := (source m).choose
    let moved := S.actOnReachable (u ^ 3) cubeLands x
    have hmoved : moved.val = (T ^ 3) (point m) :=
      Subtype.ext (applyPower 3 x.val).symm
    rw [← hmoved]
    apply fit_of_point m moved
    rw [S.reachedMeaning_actOnReachable Function.injective_id,cubeMeaning,(source m).choose_spec,hp]
    funext i
    have label (j : Fin 3) : ternaryIdentity (threeToNine j) = threeToNine j := by
      fin_cases j <;> rfl
    exact label (m.val i)
  have hT3 := seven_dimensional_cycle_cube_eq_of_record_capacity T record hp7 hQ onto hp9
    fits recordBound point (fun m => fit_of_point m (source m).choose (source m).choose_spec) cubeFits
  have h3 : u ^ 3 = p := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hfix : u ^ 3 * p = u ^ 3 := by rw [pow_succ,mul_assoc,huR]
    have hval : (u ^ 3).val * p.val = (u ^ 3).val := congrArg Subtype.val hfix
    change (u ^ 3).val x = p.val x
    calc
      (u ^ 3).val x = (u ^ 3).val (p.val x) := by rw [← Module.End.mul_apply,hval]
      _ = (((T ^ 3) ⟨p.val x, LinearMap.mem_range_self p.val x⟩ : W) : (Fin D → Z5)) :=
        (applyPower 3 ⟨p.val x, LinearMap.mem_range_self p.val x⟩).symm
      _ = p.val x := by rw [hT3]; rfl
  have hsq : u * u = v := by
    calc
      u * u = (u * u) * p := by rw [mul_assoc,huR]
      _ = u ^ 3 * v := by simp only [← huv, pow_succ, pow_zero, one_mul, mul_assoc]
      _ = v := by rw [h3,hvL]
  exact ⟨u,v,hu,hv,huL,huR,hvL,hvR,huv,hvu,hsq⟩

end Actual
end Fugue




