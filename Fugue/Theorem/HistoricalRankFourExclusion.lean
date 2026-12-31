import Fugue.Theorem.HistoricalBinaryRankFour
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Fibre

variable {W U R : Type*}
variable [AddCommGroup W] [Module Z5 W] [FiniteDimensional Z5 W]
variable [AddCommGroup U] [Module Z5 U] [FiniteDimensional Z5 U] [Finite U]

omit [Finite U] in
private theorem joint_relation_in_rank_seven
    (hW : Module.finrank Z5 W = 7) (hU : Module.finrank Z5 U = 4)
    (a b : W →ₗ[Z5] U) (onto : Function.Surjective a) :
    ∃ l r : U →ₗ[Z5] Z5, r ≠ 0 ∧ ∀ x, l (a x) = r (b x) := by
  let j := a.prod b
  have hjdim := LinearMap.finrank_range_add_finrank_ker (K := Z5) (V := W) (V₂ := U × U) j
  have hj : j.range ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_prod, hU, hW] at hjdim
    omega
  have hann : j.range.dualAnnihilator ≠ ⊥ :=
    fun h => hj (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  have hf : ∃ f : (U × U) →ₗ[Z5] Z5, f ∈ j.range.dualAnnihilator ∧ f ≠ 0 := by
    by_contra h
    apply hann
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    by_contra hzero
    exact h ⟨f, hf, hzero⟩
  obtain ⟨f, hf, hf0⟩ := hf
  let l := f.comp (LinearMap.inl Z5 U U)
  let r := -(f.comp (LinearMap.inr Z5 U U))
  have split (x y : U) : f (x, y) = l x - r y := by
    change f (x, y) = f (x, 0) - (- f (0, y))
    rw [sub_neg_eq_add]
    simpa using (map_add f (x, 0) (0, y))
  have relation (x : W) : l (a x) = r (b x) := by
    apply sub_eq_zero.mp
    rw [← split]
    exact (j.range.mem_dualAnnihilator f).mp hf _ (LinearMap.mem_range_self j x)
  refine ⟨l, r, ?_, relation⟩
  intro hr
  apply hf0
  apply LinearMap.ext
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := onto x
  rw [split, relation, hr]
  simp

private theorem rank_four_fibre_card_le
    (hU : Module.finrank Z5 U = 4) (r : U →ₗ[Z5] Z5) (hr : r ≠ 0) (c : Z5) :
    Nat.card {y : U // r y = c} ≤ 125 := by
  classical
  have existsNonzero : ∃ u, r u ≠ 0 := by
    by_contra h
    apply hr
    apply LinearMap.ext
    intro y
    have hy : r y = 0 := by
      by_contra hne
      exact h ⟨y, hne⟩
    exact hy
  obtain ⟨u, hu⟩ := existsNonzero
  let lift (d : Z5) : U := (d / r u) • u
  have hlift (d : Z5) : r (lift d) = d := by
    change r ((d / r u) • u) = d
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  have onto : Function.Surjective r := fun d => ⟨lift d, hlift d⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker (K := Z5) (V := U) (V₂ := Z5) r
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self, hU] at hdim
  have hker : Module.finrank Z5 r.ker = 3 := by omega
  let shift (y : {y : U // r y = c}) : r.ker := ⟨y.val - lift c, by
    rw [LinearMap.mem_ker, map_sub, y.prop, hlift, sub_self]⟩
  have hinj : Function.Injective shift := by
    intro a b h
    apply Subtype.ext
    exact sub_left_injective (congrArg (fun v : r.ker => v.val) h)
  have bound := Nat.card_le_card_of_injective shift hinj
  let : Fintype r.ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := r.ker), Module.card_eq_pow_finrank (K := Z5),
    ZMod.card, hker] at bound
  exact bound

/-- Two maps from seven dimensions into four cannot realize all disjoint
pairs when the specified subsets have unique representatives. -/
theorem historical_rank_four_same_image_fibre_obstruction
    (hW : Module.finrank Z5 W = 7) (hU : Module.finrank Z5 U = 4)
    (a b : W →ₗ[Z5] U) (onto : Function.Surjective a)
    (state : R → U) (hinj : Function.Injective state) (decode : R → Finset (Fin 9))
    (cover : ∀ s t : Finset (Fin 9), Disjoint s t →
      ∃ x y : R, ∃ z : W, decode x = s ∧ decode y = t ∧ a z = state x ∧ b z = state y)
    (s t : Finset (Fin 9)) (hs : ∃! x, decode x = s) (ht : ∃! x, decode x = t)
    (common : Finset (Fin 9)) (hcs : Disjoint common s) (hct : Disjoint common t)
    (hc : ∃! x, decode x = common)
    (combined : Finset (Finset (Fin 9))) (hcard : 149 ≤ combined.card)
    (hgood : ∀ u ∈ combined, (Disjoint u s ∨ Disjoint u t) ∧ ∃! x, decode x = u) : False := by
  classical
  obtain ⟨l, r, hr, relation⟩ := joint_relation_in_rank_seven hW hU a b onto
  obtain ⟨xs, _, hxsu⟩ := hs
  obtain ⟨xt, _, hxtu⟩ := ht
  obtain ⟨xc, _, hxcu⟩ := hc
  have compare {i j : Finset (Fin 9)} {x y : R}
      (hx : ∀ z, decode z = i → z = x) (hy : ∀ z, decode z = j → z = y)
      (hd : Disjoint j i) : l (state x) = r (state y) := by
    obtain ⟨x', y', z, hx', hy', haz, hbz⟩ := cover i j hd.symm
    rw [hx _ hx'] at haz
    rw [hy _ hy'] at hbz
    exact (congrArg l haz).symm.trans ((relation z).trans (congrArg r hbz))
  have same : l (state xs) = l (state xt) :=
    (compare hxsu hxcu hcs).trans (compare hxtu hxcu hct).symm
  let chosen (u : combined) := ((hgood u.val u.prop).2).exists.choose
  have hchosen (u : combined) : decode (chosen u) = u.val :=
    ((hgood u.val u.prop).2).exists.choose_spec
  have hunique (u : combined) (v : R) (hv : decode v = u.val) : v = chosen u :=
    ((hgood u.val u.prop).2).unique hv (hchosen u)
  let push (u : combined) : {y : U // r y = l (state xs)} := ⟨state (chosen u), by
    rcases (hgood u.val u.prop).1 with h | h
    · exact (compare hxsu (hunique u) h).symm
    · exact (compare hxtu (hunique u) h).symm.trans same.symm⟩
  have hp : Function.Injective push := by
    intro u v h
    have he : state (chosen u) = state (chosen v) := congrArg (fun x => x.val) h
    exact Subtype.ext ((hchosen u).symm.trans ((congrArg decode (hinj he)).trans (hchosen v)))
  have cap := (Nat.card_le_card_of_injective push hp).trans
    (rank_four_fibre_card_le hU r hr (l (state xs)))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at cap
  omega

end Fibre

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rank(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private theorem binary_prefix_has_rank_ge_four (hgen : Function.Surjective interpret)
    (q : S.transitionMonoid) (hq : sem q = prefixRetraction (by decide) 2) : 4 ≤ rank(q) := by
  let labels : Fin 2 ↪ Fin 9 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  have him (i : Fin 2) : labels i ∈ Set.range (sem q) := by
    refine ⟨labels i, ?_⟩
    rw [hq]
    exact ite_eq_left i.isLt
  have hbound := exact_transformation_image_card_bound_of_semantic_embedding
    (by decide : 2 ≤ 9) hgen S q labels him
  rw [ZMod.card] at hbound
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 3 < 2 ^ 9).trans hbound)

/-- Fit a minimum-rank binary prefix inside a prescribed ternary corner. -/
theorem historical_minimal_binary_prefix_inside_ternary
    (p q : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p)
    (hq : sem q = prefixRetraction (by decide) 2)
    (minimum : ∀ b : S.transitionMonoid, sem b = prefixRetraction (by decide) 2 → rank(q) ≤ rank(b)) :
    ∃ a : S.transitionMonoid, sem a = prefixRetraction (by decide) 2 ∧ a * a = a ∧
      p * a = a ∧ a * p = a ∧ rank(a) = rank(q) := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  let clamp := p * q * p
  have hclampSem : sem clamp = prefixRetraction (by decide) 2 := by
    change sem (p * q * p) = _
    rw [map_mul, map_mul, hp, hq]
    have h := prefixRetraction_absorb (by decide : 0 < 9) (by decide : 2 ≤ 3)
    rw [h.2, h.1]
  have idemSem : sem clamp * sem clamp = sem clamp := by
    rw [hclampSem]
    exact prefixRetraction_idempotent _ _
  obtain ⟨z, hz, hzz, hzr⟩ := finite_linear_idempotent_below_lift _ sem clamp idemSem
  have hzle : z.val.range ≤ p.val.range := by
    apply hzr.trans
    change (p.val * q.val * p.val).range ≤ p.val.range
    rw [mul_assoc]
    exact LinearMap.range_comp_le_range _ _
  have hclamp4 : rank(clamp) ≤ rank(q) := by
    change Module.finrank Z5 (p.val * q.val * p.val).range ≤ _
    rw [mul_assoc]
    have hcomp : Module.finrank Z5 (p.val * (q.val * p.val)).range ≤
        Module.finrank Z5 (q.val * p.val).range :=
      Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right (q.val * p.val) p.val)
        (Module.rank_lt_aleph0 _ _)
    exact hcomp.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range p.val q.val))
  have hl : p * z = z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change p.val (z.val x) = z.val x
    exact (LinearMap.IsIdempotentElem.mem_range_iff
      (show IsIdempotentElem p.val from congrArg Subtype.val hpp)).mp
      (hzle (LinearMap.mem_range_self z.val x))
  let a := z * p
  have ha : sem a = prefixRetraction (by decide) 2 := by
    change sem (z * p) = _
    rw [map_mul, hz, hclampSem, hp]
    exact (prefixRetraction_absorb (by decide : 0 < 9) (by decide : 2 ≤ 3)).1
  have haa : a * a = a := by
    change (z * p) * (z * p) = z * p
    calc
      (z * p) * (z * p) = z * (p * z) * p := by simp only [mul_assoc]
      _ = z * p := by rw [hl, hzz]
  have haL : p * a = a := by change p * (z * p) = z * p; rw [← mul_assoc, hl]
  have haR : a * p = a := by change z * p * p = z * p; rw [mul_assoc, hpp]
  have haBound : rank(a) ≤ rank(z) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range p.val z.val)
  have lower := minimum a ha
  have upper := haBound.trans ((Submodule.finrank_mono hzr).trans hclamp4)
  exact ⟨a, ha, haa, haL, haR, le_antisymm upper lower⟩

private def swapTernarySources : Function.End (Fin 9) := fun i =>
  if i = 1 then 2 else if i = 2 then 1 else 0

private theorem actual_ternary_source_swap (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) :
    ∃ u : S.transitionMonoid, sem u = swapTernarySources ∧ p * u = u ∧ u * p = u := by
  obtain ⟨v, hv⟩ := S.transitionMeaning_surjective hgen Function.injective_id swapTernarySources
  refine ⟨p * v * p, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, hv, hp]
    funext i
    fin_cases i <;> decide
  · rw [← mul_assoc, ← mul_assoc, hpp]
  · rw [mul_assoc, hpp]

set_option maxHeartbeats 1600000 in
/-- A rank-seven ternary prefix excludes a rank-four binary prefix in an
actual linear history realization. -/
theorem historical_rank_seven_ternary_excludes_rank_four_binary
    (hgen : Function.Surjective interpret) (p q : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rank(p) = 7)
    (hq : sem q = prefixRetraction (by decide) 2) (hq4 : rank(q) = 4) : False := by
  classical
  obtain ⟨a, ha, haa, _, har, hrank⟩ := historical_minimal_binary_prefix_inside_ternary S p q hp hpp hq (by
    intro b hb
    rw [hq4]
    exact binary_prefix_has_rank_ge_four S hgen b hb)
  have ha4 := hrank.trans hq4
  obtain ⟨u, hu, _, _⟩ := actual_ternary_source_swap S hgen p hp hpp
  let W := p.val.range
  let U := a.val.range
  let toFirst (v : W) : a.val v.val ∈ U := LinearMap.mem_range_self a.val v.val
  let toSecond (v : W) : (a * u).val v.val ∈ U := ⟨u.val v.val, rfl⟩
  let first : W →ₗ[Z5] U := (a.val.domRestrict W).codRestrict U toFirst
  let second : W →ₗ[Z5] U := ((a * u).val.domRestrict W).codRestrict U toSecond
  have onto : Function.Surjective first := by
    intro y
    obtain ⟨w, hw⟩ := y.prop
    refine ⟨⟨p.val w, LinearMap.mem_range_self p.val w⟩, Subtype.ext ?_⟩
    change a.val (p.val w) = y.val
    exact (congrArg (fun t : S.transitionMonoid => t.val w) har).trans hw
  have cover (s t : Finset (Fin 9)) (hd : Disjoint s t) :
      ∃ x y : S.reachableIn U, ∃ z : W,
        historicalBinarySubset S a x = s ∧ historicalBinarySubset S a y = t ∧
        first z = x.val ∧ second z = y.val := by
    let f : Function.End (Fin 9) := fun i => if i ∈ s then 1 else if i ∈ t then 2 else 0
    have fixed : sem p * f = f := by
      rw [hp]
      funext i
      change prefixRetraction (by decide : 0 < 9) 3 (f i) = f i
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [f, hs, ht, prefixRetraction]
    obtain ⟨z, hz⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen p f fixed
    let x := S.actOnReachable a toFirst z
    let y := S.actOnReachable (a * u) toSecond z
    have hfirst := S.reachedMeaning_actOnReachable Function.injective_id a toFirst z
    have hsecond := S.reachedMeaning_actOnReachable Function.injective_id (a * u) toSecond z
    rw [ha, hz] at hfirst
    rw [map_mul, ha, hu, hz] at hsecond
    have readFirst (i : Fin 9) : S.reachedMeaning Function.injective_id x i = if i ∈ s then 1 else 0 := by
      refine (congrFun hfirst i).trans ?_
      change prefixRetraction (by decide : 0 < 9) 2 (f i) = _
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [f, hs, ht, prefixRetraction]
    have readSecond (i : Fin 9) : S.reachedMeaning Function.injective_id y i = if i ∈ t then 1 else 0 := by
      refine (congrFun hsecond i).trans ?_
      change prefixRetraction (by decide : 0 < 9) 2 (swapTernarySources (f i)) = _
      by_cases hs : i ∈ s
      · have ht : i ∉ t := fun h => Finset.disjoint_left.mp hd hs h
        simp [f, hs, ht, prefixRetraction, swapTernarySources]
      · by_cases ht : i ∈ t <;> simp [f, hs, ht, prefixRetraction, swapTernarySources]
    refine ⟨x, y, z.val, ?_, ?_, rfl, rfl⟩
    · ext i
      simp only [historicalBinarySubset, Finset.mem_filter, Finset.mem_univ, true_and, readFirst]
      by_cases hi : i ∈ s <;> simp [hi]
    · ext i
      simp only [historicalBinarySubset, Finset.mem_filter, Finset.mem_univ, true_and, readSecond]
      by_cases hi : i ∈ t <;> simp [hi]
  obtain ⟨s, t, hs, ht, hst, hdisjoint, huS, huT⟩ :=
    historical_binary_rank_four_intersecting_unique_pairs S hgen a ha haa ha4
  obtain ⟨common, combined, hcc, hbc, hc, hb⟩ :=
    historical_binary_rank_four_unique_disjoint_neighbours S hgen a ha haa ha4 s t hs ht hst hdisjoint
  have hn : common.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hcMem⟩ := hn
  obtain ⟨_, hcs, hct, hcUnique⟩ := hc c hcMem
  exact historical_rank_four_same_image_fibre_obstruction hp7 ha4 first second
    onto Subtype.val Subtype.val_injective (historicalBinarySubset S a) cover
    s t huS huT c hcs hct hcUnique combined hbc
    (fun k hk => ⟨(hb k hk).2.1, (hb k hk).2.2⟩)

/-- In a rank-seven ternary prefix, every actual transition retaining two
labels has rank at least five. -/
theorem historical_rank_seven_ternary_implies_binary_floor_five
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rank(p) = 7) :
    HistoricalImageRankFloor S 2 5 := by
  intro b labels him
  by_contra hr
  obtain ⟨q, hq, _, hle⟩ := exact_transformation_prefix_below_semantic_embedding
    (k := 2) (by decide) (by decide) hgen S b labels him
  have lower := binary_prefix_has_rank_ge_four S hgen q hq
  have hq4 : rank(q) = 4 := by omega
  exact historical_rank_seven_ternary_excludes_rank_four_binary S hgen p q hp hpp hp7 hq hq4

/-- An actual rank-seven ternary corner contains a rank-five standard
binary idempotent, and rank five is minimal for two-label meanings. -/
theorem historical_rank_five_binary_prefix_inside_rank_seven_ternary
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rank(p) = 7) :
    ∃ a : S.transitionMonoid, sem a = prefixRetraction (by decide) 2 ∧ a * a = a ∧
      p * a = a ∧ a * p = a ∧ rank(a) = 5 := by
  have floor := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  obtain ⟨q, hq, _, _, hqUpper⟩ := historical_binary_prefix_rank_four_or_five_of_rank_seven S hgen p hp hpp hp7
  let labels : Fin 2 ↪ Fin 9 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  have h5 (z : S.transitionMonoid) (hz : sem z = prefixRetraction (by decide) 2) : 5 ≤ rank(z) := by
    apply floor z labels
    intro i
    refine ⟨labels i, ?_⟩
    rw [hz]
    exact ite_eq_left i.isLt
  have hq5 := le_antisymm hqUpper (h5 q hq)
  obtain ⟨a, ha, haa, haL, haR, hrank⟩ := historical_minimal_binary_prefix_inside_ternary S p q hp hpp hq (by
    intro b hb
    rw [hq5]
    exact h5 b hb)
  exact ⟨a, ha, haa, haL, haR, hrank.trans hq5⟩

end Actual

end Fugue
