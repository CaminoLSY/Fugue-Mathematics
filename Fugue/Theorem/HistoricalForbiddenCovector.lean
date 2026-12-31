import Fugue.Theorem.HistoricalCyclicTerminal
import Fugue.Theorem.HistoricalPairFiber
import Fugue.Theorem.HistoricalFourHubOperators
import Fugue.Theorem.ExactTransformationHistoryFifteen

namespace Fugue

section Factorization

private noncomputable def relabelAlong {K I : Type*} (source : K ↪ I) (target : K → I) :
    Function.End I := by
  classical
  exact fun x => if h : x ∈ Set.range source then target h.choose else x

private theorem relabelAlong_at_source {K I : Type*} (source : K ↪ I) (target : K → I) (i : K) :
    relabelAlong source target (source i) = target i := by
  classical
  unfold relabelAlong
  rw [dite_eq_left (Set.mem_range_self i)]
  congr 1
  exact source.injective (Set.mem_range_self (f := source) i).choose_spec

private theorem relabelAlong_idempotent_of_disjoint {K I : Type*} (source : K ↪ I) (target : K → I)
    (disjoint : ∀ i, target i ∉ Set.range source) :
    IsIdempotentElem (relabelAlong source target) := by
  classical
  funext x
  change relabelAlong source target (relabelAlong source target x) = relabelAlong source target x
  by_cases h : x ∈ Set.range source
  · have hx : relabelAlong source target x = target h.choose := by
      unfold relabelAlong
      rw [dite_eq_left h]
    rw [hx]
    unfold relabelAlong
    rw [dite_eq_right (disjoint h.choose)]
  · have hx : relabelAlong source target x = x := by
      unfold relabelAlong
      rw [dite_eq_right h]
    conv_lhs => rw [hx]

private abbrev threeLabels : Fin 3 ↪ Fin 9 := Fin.castLEEmb (by decide)

/-- Every surjection from nine inputs to the first three labels is a
composition of three idempotent transformations. There are three spare
labels after excluding the outputs and a representative of every fiber. -/
theorem nine_to_three_surjection_factors_as_three_idempotents (f : NineTernarySurjections) :
    ∃ e a b : Function.End (Fin 9), IsIdempotentElem e ∧ IsIdempotentElem a ∧ IsIdempotentElem b ∧
      b * a * e = (fun i => threeLabels (f.val i)) := by
  classical
  let rep : Fin 3 ↪ Fin 9 :=
    ⟨fun j => (f.prop j).choose, fun j k h => by
      have eq := congrArg f.val h
      exact ((f.prop j).choose_spec.symm.trans eq).trans (f.prop k).choose_spec⟩
  have hrep (j : Fin 3) : f.val (rep j) = j := (f.prop j).choose_spec
  let used := Finset.univ.image rep ∪ Finset.univ.image threeLabels
  let free := usedᶜ
  have hused : used.card ≤ 6 := by
    have hleft : (Finset.univ.image rep).card ≤ 3 :=
      Finset.card_image_le.trans (by simp)
    have hright : (Finset.univ.image threeLabels).card ≤ 3 :=
      Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hleft hright)
  have hfree : 3 ≤ free.card := by
    change 3 ≤ usedᶜ.card
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let mid : Fin 3 ↪ Fin 9 := (free.orderEmbOfCardLe hfree).toEmbedding
  have hfmem (j : Fin 3) : mid j ∉ used :=
    Finset.mem_compl.mp (free.orderEmbOfCardLe_mem hfree j)
  have hmrep (j : Fin 3) : mid j ∉ Set.range rep := by
    rintro ⟨k, h⟩
    exact hfmem j (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
  have hmLabels (j : Fin 3) : threeLabels j ∉ Set.range mid := by
    rintro ⟨k, h⟩
    exact hfmem k (h ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  let e : Function.End (Fin 9) := fun i => rep (f.val i)
  let a := relabelAlong rep mid
  let b := relabelAlong mid threeLabels
  have he : IsIdempotentElem e := by
    funext i
    change rep (f.val (rep (f.val i))) = rep (f.val i)
    rw [hrep]
  refine ⟨e, a, b, he, relabelAlong_idempotent_of_disjoint rep mid hmrep,
    relabelAlong_idempotent_of_disjoint mid threeLabels hmLabels, ?_⟩
  funext i
  change relabelAlong mid threeLabels (relabelAlong rep mid (rep (f.val i))) = threeLabels (f.val i)
  rw [relabelAlong_at_source, relabelAlong_at_source]

end Factorization


section Actual

local notation "Z5" => ZMod 5
local instance historicalRayPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

set_option maxHeartbeats 1100000 in
/-- An invariant forbidden covector would put all reachable full-label
meanings of the rank-seven corner on one six-dimensional affine slice. -/
theorem historical_rank_seven_rules_out_invariant_forbidden_covector
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoids : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (scales : ∀ t : S.transitionMonoid, ∃ a : Z5, ∀ x, phi (t.val x) = a * phi x) :
    False := by
  classical
  have fixed (t : S.transitionMonoid) (ht : t * t = t) (x : Fin D → Z5) :
      phi (t.val x) = phi x := by
    obtain ⟨a, ha⟩ := scales t
    have atImage := ha (t.val S.initial)
    have hAgain : phi (t.val (t.val S.initial)) = phi (t.val S.initial) :=
      congrArg (fun s : S.transitionMonoid => phi (s.val S.initial)) ht
    rw [hAgain] at atImage
    have ha1 : a = 1 := mul_right_cancel₀ (avoids t) (by simpa only [one_mul] using atImage.symm)
    rw [ha, ha1, one_mul]
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let : Finite S.transitionMonoid := Finite.of_injective
    (Subtype.val : S.transitionMonoid → Module.End Z5 (Fin D → Z5)) Subtype.val_injective
  have lift (e : Function.End (Fin 9)) (he : IsIdempotentElem e) :
      ∃ t : S.transitionMonoid, sem t = e ∧ ∀ x, phi (t.val x) = phi x := by
    obtain ⟨t, ht, htt, _, _⟩ := finite_idempotent_corner_lift sem
      (S.transitionMeaning_surjective hgen Function.injective_id)
      1 (one_mul _) e he (by rw [map_one, one_mul]) (by rw [map_one, mul_one])
    exact ⟨t, ht, fixed t htt⟩
  have source (f : NineTernarySurjections) :
      ∃ t : S.transitionMonoid, sem t = (fun i => threeLabels (f.val i)) ∧
        ∀ x, phi (t.val x) = phi x := by
    obtain ⟨e,a,b,he,ha,hb,hf⟩ := nine_to_three_surjection_factors_as_three_idempotents f
    obtain ⟨te, teMean, teFixed⟩ := lift e he
    obtain ⟨ta, taMean, taFixed⟩ := lift a ha
    obtain ⟨tb, tbMean, tbFixed⟩ := lift b hb
    refine ⟨tb * ta * te, ?_, ?_⟩
    · rw [map_mul, map_mul, tbMean, taMean, teMean, hf]
    · intro x
      change phi (tb.val (ta.val (te.val x))) = phi x
      rw [tbFixed, taFixed, teFixed]
  let W := p.val.range
  let record : W →ₗ[Z5] Z5 := phi.comp W.subtype
  let anchor : W := ⟨p.val S.initial, LinearMap.mem_range_self p.val _⟩
  have hanchor : record anchor = phi S.initial := fixed p hpp S.initial
  have hnonzero : record anchor ≠ 0 := avoids p
  have onto : Function.Surjective record := by
    intro z
    refine ⟨(z * (record anchor)⁻¹) • anchor, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hnonzero, mul_one]
  let Slice := {x : W // record x = phi S.initial}
  let difference : Slice → record.ker := fun x =>
    ⟨x.val - anchor, by rw [LinearMap.mem_ker, map_sub, x.prop, hanchor, sub_self]⟩
  have differenceInj : Function.Injective difference := by
    intro x y he
    have hv := congrArg (fun v : record.ker => v.val) he
    exact Subtype.ext (sub_left_injective hv)
  have hdim := record.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self] at hdim
  change 1 + Module.finrank Z5 record.ker = rnk(p) at hdim
  have h6 : Module.finrank Z5 record.ker = 6 := by omega
  let : Fintype record.ker := Fintype.ofFinite _
  have hcap : Nat.card record.ker = 15625 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card, h6]
    decide
  let word (f : NineTernarySurjections) := p * (source f).choose
  have wordMeaning (f : NineTernarySurjections) : sem (word f) = fun i => threeLabels (f.val i) := by
    change sem (p * (source f).choose) = _
    rw [map_mul, hp, (source f).choose_spec.1]
    funext i
    have h (j : Fin 3) :
        prefixRetraction (by decide : 0 < 9) 3 (threeLabels j) = threeLabels j := by
      fin_cases j <;> rfl
    exact h (f.val i)
  let point (f : NineTernarySurjections) : Slice :=
    ⟨⟨(word f).val S.initial, ⟨(source f).choose.val S.initial, rfl⟩⟩, by
      change phi (p.val ((source f).choose.val S.initial)) = phi S.initial
      rw [fixed p hpp, (source f).choose_spec.2]⟩
  have pointInj : Function.Injective point := by
    intro f g he
    have same : (word f).val S.initial = (word g).val S.initial :=
      congrArg (fun x : Slice => x.val.val) he
    have sameMeaning := S.transitionMeaning_eq_of_state_eq Function.injective_id same
    rw [wordMeaning, wordMeaning] at sameMeaning
    apply Subtype.ext
    funext i
    exact threeLabels.injective (congrFun sameMeaning i)
  have bound := Nat.card_le_card_of_injective (difference ∘ point) (differenceInj.comp pointInj)
  rw [hcap] at bound
  have needed := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega


/-- A putative nineteen-coordinate stream necessarily has two forbidden
covectors on distinct lines. Excluding this case suffices to lift the
global lower bound from nineteen to twenty. -/
theorem exact_transformation_five_nine_nineteen_requires_distinct_forbidden_covectors
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) :
    ∃ phi psi : (Fin D → Z5) →ₗ[Z5] Z5,
      (∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) ∧
      (∀ t : S.transitionMonoid, psi (t.val S.initial) ≠ 0) ∧
      ∀ a : Z5, psi ≠ a • phi := by
  classical
  obtain ⟨four, fourMeaning, fourIdem, fourRank⟩ :=
    exact_transformation_five_nine_rank_nine_prefix_four hgen hD S
  obtain ⟨p, hp, hpp, hp7⟩ :=
    historical_rank_seven_prefix_three_of_rank_nine_prefix_four S hgen four fourMeaning fourIdem fourRank
  obtain ⟨phi, _, avoids⟩ :=
    historical_rank_seven_ternary_forces_forbidden_hyperplane S hgen p hp hpp hp7
  by_contra hnone
  apply historical_rank_seven_rules_out_invariant_forbidden_covector S hgen p hp hpp hp7 phi avoids
  intro t
  let psi := phi.comp t.val
  have psiAvoid (u : S.transitionMonoid) : psi (u.val S.initial) ≠ 0 := avoids (t * u)
  by_contra hno
  apply hnone
  refine ⟨phi, psi, avoids, psiAvoid, ?_⟩
  intro a ha
  apply hno
  refine ⟨a, fun x => ?_⟩
  exact congrArg (fun f : (Fin D → Z5) →ₗ[Z5] Z5 => f x) ha
end Actual
end Fugue
