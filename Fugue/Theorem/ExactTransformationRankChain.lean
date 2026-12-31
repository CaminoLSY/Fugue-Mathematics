/-
# ExactTransformationRankChain: image counts in arbitrary-history covers

No target representation or canonical-state hypothesis is assumed. A strict
semantic retraction chain lifts inside the actual finite operator monoid.
The terminal image contains k^n distinguishable reachable states, excludes
zero from those states, and has lost at least n-k ambient dimensions.
-/

import Fugue.Theorem.FiniteLinearCover
import Fugue.Theorem.ExactTransformationStream

namespace Fugue

/-- Fix the first `k` semantic points and send all other points to zero. -/
def prefixRetraction {n : ℕ} (hn : 0 < n) (k : ℕ) : Function.End (Fin n) :=
  fun x => if x.val < k then x else ⟨0, hn⟩

theorem prefixRetraction_idempotent {n : ℕ} (hn : 0 < n) (k : ℕ) :
    prefixRetraction hn k * prefixRetraction hn k = prefixRetraction hn k := by
  funext x
  change prefixRetraction hn k (prefixRetraction hn k x) = prefixRetraction hn k x
  by_cases hx : x.val < k <;> simp [prefixRetraction, hx]

theorem prefixRetraction_absorb {n a b : ℕ} (hn : 0 < n) (hab : a ≤ b) :
    prefixRetraction hn a * prefixRetraction hn b = prefixRetraction hn a ∧
      prefixRetraction hn b * prefixRetraction hn a = prefixRetraction hn a := by
  constructor
  · funext x
    change prefixRetraction hn a (prefixRetraction hn b x) = prefixRetraction hn a x
    by_cases hb : x.val < b
    · simp [prefixRetraction, hb]
    · have ha : ¬ x.val < a := by omega
      simp [prefixRetraction, hb, ha]
  · funext x
    change prefixRetraction hn b (prefixRetraction hn a x) = prefixRetraction hn a x
    by_cases ha : x.val < a
    · have hb : x.val < b := by omega
      simp [prefixRetraction, ha, hb]
    · simp [prefixRetraction, ha]

theorem prefixRetraction_adjacent_ne {n k : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) (hkn : k < n) :
    prefixRetraction hn (k + 1) ≠ prefixRetraction hn k := by
  intro h
  have hv := congrArg Fin.val (congrFun h ⟨k, hkn⟩)
  simp [prefixRetraction] at hv
  omega

/-- In a nontrivial full-transformation task, reaching zero would make all
future constant outputs indistinguishable. This holds for arbitrary histories. -/
theorem exact_transformation_state_ne_zero
    {A K : Type*} [Field K] {n D : ℕ} (hn : 2 ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D)
    (w : FreeMonoid A) : S.state w ≠ 0 := by
  intro hz
  have hprefix (u : FreeMonoid A) : S.state (u * w) = 0 := by
    change (FreeMonoid.lift S.step) (u * w) S.initial = 0
    rw [map_mul, Module.End.mul_apply]
    change (FreeMonoid.lift S.step) u (S.state w) = 0
    rw [hz, map_zero]
  obtain ⟨u, hu⟩ := hgen (transformationConstant (⟨0, by omega⟩ : Fin n))
  obtain ⟨v, hv⟩ := hgen (transformationConstant (⟨1, by omega⟩ : Fin n))
  have he := S.state_eq_implies_observation_eq ((hprefix u).trans (hprefix v).symm)
  change interpret (u * w) = interpret (v * w) at he
  rw [map_mul, map_mul, hu, hv] at he
  have hp := congrArg (fun f : Function.End (Fin n) => (f ⟨0, by omega⟩).val) he
  change (0 : ℕ) = 1 at hp
  omega

theorem exact_transformation_operator_state_ne_zero
    {A K : Type*} [Field K] {n D : ℕ} (hn : 2 ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D)
    (p : S.transitionMonoid) : p.val S.initial ≠ 0 := by
  obtain ⟨w, hw⟩ := p.property
  rw [← hw]
  exact exact_transformation_state_ne_zero hn hgen S w

/-- Every map with outputs in an embedded set of semantic image labels has
a distinct reachable representative in the operator's linear image. -/
theorem exact_transformation_image_card_bound_of_semantic_embedding
    {A K : Type*} [Field K] [Fintype K] {n k D : ℕ}
    (hn : 2 ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D)
    (p : S.transitionMonoid) (labels : Fin k ↪ Fin n)
    (him : ∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) p)) :
    k ^ n < Fintype.card K ^ Module.finrank K (LinearMap.range p.val) := by
  classical
  let π := S.transitionMeaning (fun _ _ h => h)
  let preimage (i : Fin k) : Fin n := Classical.choose (him i)
  have hpreimage (i : Fin k) : π p (preimage i) = labels i := Classical.choose_spec (him i)
  let request : (Fin n → Fin k) → Function.End (Fin n) := fun g x => preimage (g x)
  let result : (Fin n → Fin k) → Function.End (Fin n) := fun g x => labels (g x)
  let word : (Fin n → Fin k) → FreeMonoid A :=
    fun g => Function.surjInv hgen (request g)
  let lift : (Fin n → Fin k) → S.transitionMonoid :=
    fun g => (FreeMonoid.lift S.step).mrangeRestrict (word g)
  have hlift (g : Fin n → Fin k) : π (lift g) = request g := by
    exact (S.transitionMeaning_word (fun _ _ h => h) (word g)).trans
      (Function.surjInv_eq hgen (request g))
  let encode : (Fin n → Fin k) → LinearMap.range p.val := fun g =>
    ⟨(p * lift g).val S.initial, ⟨(lift g).val S.initial, rfl⟩⟩
  have hmeaning (g : Fin n → Fin k) : π (p * lift g) = result g := by
    rw [π.map_mul, hlift]
    funext x
    exact hpreimage (g x)
  have hinj : Function.Injective encode := by
    intro g h heq
    have hm := S.transitionMeaning_eq_of_state_eq (fun _ _ h => h)
      (congrArg Subtype.val heq)
    change π (p * lift g) = π (p * lift h) at hm
    rw [hmeaning, hmeaning] at hm
    funext x
    exact labels.injective (congrFun hm x)
  have hzero : (0 : LinearMap.range p.val) ∉ Set.range encode := by
    rintro ⟨g, hg⟩
    exact exact_transformation_operator_state_ne_zero hn hgen S (p * lift g)
      (congrArg Subtype.val hg)
  let : Fintype (LinearMap.range p.val) := Fintype.ofFinite _
  have hcard := Fintype.card_lt_of_injective_of_notMem encode hinj hzero
  rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.range p.val)] at hcard
  simpa only [Fintype.card_fun, Fintype.card_fin] using hcard

/-- A rank bound for idempotents realizing the prefix retraction applies to
every actual operator whose semantic image contains as many labels. -/
theorem exact_transformation_prefix_below_semantic_embedding
    {A K : Type*} [Field K] [Fintype K] {n k D : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D)
    (b : S.transitionMonoid) (labels : Fin k ↪ Fin n)
    (him : ∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) b)) :
    ∃ p : S.transitionMonoid,
      S.transitionMeaning (fun _ _ h => h) p = prefixRetraction (by omega) k ∧
      p * p = p ∧ Module.finrank K p.val.range ≤ Module.finrank K b.val.range := by
  classical
  let : Finite (Module.End K (Fin D → K)) :=
    Finite.of_injective (fun T : Module.End K (Fin D → K) =>
      (T : (Fin D → K) → (Fin D → K))) DFunLike.coe_injective
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let π := S.transitionMeaning (fun _ _ h => h)
  let suffix (i : Fin n) : Fin k := if hi : i.val < k then ⟨i.val, hi⟩ else ⟨0, hk⟩
  let r : Function.End (Fin n) := fun i => Classical.choose (him (suffix i))
  let l : Function.End (Fin n) := fun i => Fin.castLE hkn (Function.invFun labels i)
  have hsem : l * π b * r = prefixRetraction (by omega : 0 < n) k := by
    funext x
    change Fin.castLE hkn (Function.invFun labels (π b (Classical.choose (him (suffix x))))) = _
    rw [Classical.choose_spec (him (suffix x)), Function.leftInverse_invFun labels.injective]
    by_cases hx : x.val < k
    · exact Fin.ext (by simp [suffix, prefixRetraction, hx])
    · exact Fin.ext (by simp [suffix, prefixRetraction, hx])
  obtain ⟨u, hu⟩ := S.transitionMeaning_surjective hgen (fun _ _ h => h) l
  obtain ⟨v, hv⟩ := S.transitionMeaning_surjective hgen (fun _ _ h => h) r
  have hprod : π (u * b * v) = prefixRetraction (by omega : 0 < n) k := by
    have hu' : π u = l := hu
    have hv' : π v = r := hv
    rw [map_mul, map_mul, hu', hv', hsem]
  obtain ⟨p, hp, hpp, hle⟩ := finite_linear_idempotent_below_lift
    (MonoidHom.mrange (FreeMonoid.lift S.step)) π (u * b * v)
    (by rw [hprod]; apply prefixRetraction_idempotent)
  refine ⟨p, hp.trans hprod, hpp, (Submodule.finrank_mono hle).trans ?_⟩
  have hleft : (u * b * v).val.range ≤ (u * b).val.range :=
    LinearMap.range_comp_le_range v.val (u * b).val
  have hright : Module.finrank K (u * b).val.range ≤ Module.finrank K b.val.range :=
    Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right b.val u.val)
      (Module.rank_lt_aleph0 _ _)
  exact (Submodule.finrank_mono hleft).trans hright

/-- Keep the actual terminal idempotent of the lifting chain as well as its
strict image count and its dimension budget. -/
theorem exact_transformation_rank_chain_retraction
    {A K : Type*} [Field K] [Fintype K] {n k D : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D) :
    ∃ p : S.transitionMonoid,
      S.transitionMeaning (fun _ _ h => h) p = prefixRetraction (by omega) k ∧
      p * p = p ∧
      k ^ n < Fintype.card K ^ Module.finrank K (LinearMap.range p.val) ∧
      Module.finrank K (LinearMap.range p.val) + (n - k) ≤ D := by
  classical
  let : Finite (Module.End K (Fin D → K)) :=
    Finite.of_injective (fun T : Module.End K (Fin D → K) =>
      (T : (Fin D → K) → (Fin D → K))) DFunLike.coe_injective
  let π := S.transitionMeaning (fun _ _ h => h)
  let e : ℕ → Function.End (Fin n) := fun i => prefixRetraction (by omega) (n - i)
  have hidem (i : ℕ) (_ : i ≤ n - k) : e i * e i = e i :=
    prefixRetraction_idempotent _ _
  have hstep (i : ℕ) (hi : i < n - k) :
      e i * e (i + 1) = e (i + 1) ∧ e (i + 1) * e i = e (i + 1) ∧
        e i ≠ e (i + 1) := by
    obtain ⟨hl, hr⟩ := prefixRetraction_absorb (by omega : 0 < n)
      (by omega : n - (i + 1) ≤ n - i)
    refine ⟨hr, hl, ?_⟩
    have hindex : n - i = (n - (i + 1)) + 1 := by omega
    change prefixRetraction _ (n - i) ≠ prefixRetraction _ (n - (i + 1))
    rw [hindex]
    exact prefixRetraction_adjacent_ne _ (by omega) (by omega)
  obtain ⟨p, hp, hpp, hdim⟩ := finite_linear_cover_chain_rank_bound
    (MonoidHom.mrange (FreeMonoid.lift S.step)) π
    (S.transitionMeaning_surjective hgen (fun _ _ h => h)) e (n - k) hidem hstep
  have hp' : π p = prefixRetraction (by omega : 0 < n) k := by
    simpa only [e, Nat.sub_sub_self hkn] using hp
  refine ⟨p, hp', hpp, ?_, ?_⟩
  · apply exact_transformation_image_card_bound_of_semantic_embedding hn hgen S p
      ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
    intro i
    refine ⟨Fin.castLE hkn i, ?_⟩
    have hp'' : S.transitionMeaning (fun _ _ h => h) p = prefixRetraction (by omega) k := hp'
    rw [hp'']
    change (if i.val < k then Fin.castLE hkn i else ⟨0, _⟩) = Fin.castLE hkn i
    rw [ite_eq_left i.isLt]
  · simpa only [Module.finrank_pi, Fintype.card_fin] using hdim

/-- The image-rank budget for every semantic prefix size, without canonical
states. The strict count uses the extra unreachable zero vector. -/
theorem exact_transformation_rank_chain_bound
    {A K : Type*} [Field K] [Fintype K] {n k D : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D) :
    ∃ r : ℕ, k ^ n < Fintype.card K ^ r ∧ r + (n - k) ≤ D := by
  obtain ⟨p, _, _, hcount, hdim⟩ := exact_transformation_rank_chain_retraction hn hk hkn hgen S
  exact ⟨Module.finrank K (LinearMap.range p.val), hcount, hdim⟩

/-- The fourteen-dimensional rank budget leaves a saturated six-point
idempotent corner of exactly eleven linear dimensions. -/
theorem exact_transformation_five_nine_six_point_corner
    {A : Type*} {D : ℕ} (hD : D ≤ 14)
    {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id D) :
    ∃ p : S.transitionMonoid,
      S.transitionMeaning (fun _ _ h => h) p = prefixRetraction (by decide) 6 ∧
      p * p = p ∧ Module.finrank (ZMod 5) (LinearMap.range p.val) = 11 := by
  obtain ⟨p, hp, hidem, hcount, hdim⟩ := exact_transformation_rank_chain_retraction
    (by decide : 2 ≤ 9) (by decide : 1 ≤ 6) (by decide : 6 ≤ 9) hgen S
  rw [ZMod.card] at hcount
  have hr : 10 < Module.finrank (ZMod 5) (LinearMap.range p.val) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
      ((by decide : 5 ^ 10 < 6 ^ 9).trans hcount)
  exact ⟨p, hp, hidem, by omega⟩

theorem exact_transformation_rank_profile
    {A K : Type*} [Field K] [Fintype K] {n k D : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D) :
    k ^ n < Fintype.card K ^ (D - (n - k)) := by
  obtain ⟨r, hr, hdim⟩ := exact_transformation_rank_chain_bound hn hk hkn hgen S
  exact hr.trans_le (Nat.pow_le_pow_right (by have := Fintype.one_lt_card (α := K); omega)
    (by omega : r ≤ D - (n - k)))

/-- Taking the retained semantic prefix to have as many points as the field
gives an elementary uniform lower bound for all n at least that size. -/
theorem exact_transformation_field_card_dimension_lower_bound
    {A K : Type*} [Field K] [Fintype K] {n D : ℕ}
    (hqn : Fintype.card K ≤ n)
    {interpret : FreeMonoid A →* Function.End (Fin n)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin n)) K (Fin n → Fin n) interpret id D) :
    n + (n - Fintype.card K) + 1 ≤ D := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨r, hr, hdim⟩ := exact_transformation_rank_chain_bound
    (by omega : 2 ≤ n) (by omega : 1 ≤ Fintype.card K) hqn hgen S
  have hnr : n < r := (Nat.pow_lt_pow_iff_right hq).mp hr
  omega

theorem exact_transformation_five_nine_lower_bound_fourteen
    {A : Type*} {D : ℕ}
    {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id D) : 14 ≤ D := by
  have h := exact_transformation_field_card_dimension_lower_bound
    (by norm_num [ZMod.card] : Fintype.card (ZMod 5) ≤ 9) hgen S
  norm_num [ZMod.card] at h
  exact h

/-- The improved unrestricted interval. Its upper endpoint is inherited from
the canonical construction; neither endpoint is claimed optimal here. -/
theorem exact_transformation_five_nine_dimension_bounds_fourteen
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    (14 : WithTop ℕ) ≤
        exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
          (Fin 9 → Fin 9) interpret id ∧
      exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
          (Fin 9 → Fin 9) interpret id ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D h
    obtain ⟨S⟩ := h
    exact exact_transformation_five_nine_lower_bound_fourteen hgen S
  · exact (exact_transformation_five_nine_dimension_bounds interpret hgen).2

end Fugue
