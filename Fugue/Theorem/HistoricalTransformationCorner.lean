/-
# HistoricalTransformationCorner: saturation and same-image lifts

The rank-11 six-point corner forced by the fourteen-dimensional budget has
rank-ten lifts for every semantic map with five image labels. Once one
idempotent is chosen, a compatible semantic retraction can be lifted with
exactly the same image. The count still uses all nine original input points.
-/

import Fugue.Theorem.ExactTransformationRankChain

namespace Fugue

private theorem range_le_of_left_absorb
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p q : Module.End K V} (h : p * q = q) : q.range ≤ p.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨q x, congrArg (fun f : Module.End K V => f x) h⟩

section Restriction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Regard a corner operator as an endomorphism of the projection's range. -/
def linearCornerRestrict (p q : Module.End K V) (hleft : p * q = q) : Module.End K p.range :=
  (q.domRestrict p.range).codRestrict p.range fun v =>
    range_le_of_left_absorb hleft (LinearMap.mem_range_self q v)

theorem mem_linearCornerRestrict_range_iff (p q : Module.End K V)
    (hleft : p * q = q) (hright : q * p = q) (y : p.range) :
    y ∈ (linearCornerRestrict p q hleft).range ↔ (y : V) ∈ q.range := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨⟨p v, LinearMap.mem_range_self p v⟩, Subtype.ext ?_⟩
    exact (congrArg (fun f : Module.End K V => f v) hright).trans hv

/-- Restricting a two-sided corner element retains its linear rank. -/
theorem linearCornerRestrict_finrank_range (p q : Module.End K V)
    (hleft : p * q = q) (hright : q * p = q) :
    Module.finrank K (linearCornerRestrict p q hleft).range = Module.finrank K q.range := by
  let r := linearCornerRestrict p q hleft
  let incl : r.range →ₗ[K] V := p.range.subtype.comp r.range.subtype
  have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hrange : incl.range = q.range := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (mem_linearCornerRestrict_range_iff p q hleft hright z).mp z.property
    · intro hy
      let z : p.range := ⟨y, range_le_of_left_absorb hleft hy⟩
      exact ⟨⟨z, (mem_linearCornerRestrict_range_iff p q hleft hright z).mpr hy⟩, rfl⟩
  rw [← hrange]
  exact (LinearMap.finrank_range_of_inj hinj).symm

/-- Products restrict to the corresponding products of endomorphisms. -/
theorem linearCornerRestrict_mul (p a b : Module.End K V)
    (ha : p * a = a) (hb : p * b = b) :
    linearCornerRestrict p (a * b) (by rw [← mul_assoc, ha]) =
      linearCornerRestrict p a ha * linearCornerRestrict p b hb := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem linearCornerRestrict_isIdempotent (p q : Module.End K V)
    (hleft : p * q = q) (hidem : q * q = q) :
    IsIdempotentElem (linearCornerRestrict p q hleft) := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  exact congrArg (fun f : Module.End K V => f y) hidem

/-- The kernel in the corner has the expected one extra dimension when the
operator rank is one below the rank of the corner projection. -/
theorem linearCornerRestrict_finrank_ker_one [FiniteDimensional K V]
    (p q : Module.End K V) (hleft : p * q = q) (hright : q * p = q)
    (hcodim : Module.finrank K q.range + 1 = Module.finrank K p.range) :
    Module.finrank K (linearCornerRestrict p q hleft).ker = 1 := by
  have h := (linearCornerRestrict p q hleft).finrank_range_add_finrank_ker
  rw [linearCornerRestrict_finrank_range p q hleft hright] at h
  omega

end Restriction

/-- A two-sided lift with a missing label cannot fill the corner. A lower
bound on its rank is exact when the corner is only one dimension larger. -/
theorem linear_corner_rank_eq_of_missing
    {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite V] (S : Submonoid (Module.End K V))
    (π : S →* Function.End X) (p q : S) (r : ℕ)
    (hcorner : Module.finrank K p.val.range = r + 1)
    (hleft : p * q = q) (hright : q * p = q) (hlow : r ≤ Module.finrank K q.val.range)
    (label : X) (hfix : π p label = label) (homits : ∀ x, π q x ≠ label) :
    Module.finrank K q.val.range = r := by
  have him := range_le_of_left_absorb (congrArg Subtype.val hleft)
  have hle := Submodule.finrank_mono him
  by_contra hne
  have himEq : q.val.range = p.val.range :=
    Submodule.eq_of_le_of_finrank_le him (by omega)
  obtain ⟨m, hm, hpow⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb
    p.val q.val himEq (congrArg Subtype.val hright)
  have hpowSub : q ^ m = p := Subtype.ext hpow
  have hpowSem : π q ^ m = π p := by rw [← map_pow, hpowSub]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pow_succ'] at hpowSem
  have heval : π q ((π q ^ k) label) = π p label := congrFun hpowSem label
  exact homits _ (heval.trans hfix)

section FiveNine

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}

local notation "Z5" => ZMod 5

variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "meaning" => S.transitionMeaning (fun _ _ h => h)

/-- Six distinct retained image labels already fill the eleven-dimensional
linear corner. -/
theorem exact_transformation_five_nine_corner_rank_eleven
    (hgen : Function.Surjective interpret) (p q : S.transitionMonoid)
    (hdim : Module.finrank Z5 p.val.range = 11) (hleft : p * q = q)
    (labels : Fin 6 ↪ Fin 9) (hlabels : ∀ i, labels i ∈ Set.range (meaning q)) :
    Module.finrank Z5 q.val.range = 11 := by
  have hcount := exact_transformation_image_card_bound_of_semantic_embedding
    (by decide : 2 ≤ 9) hgen S q labels hlabels
  rw [ZMod.card] at hcount
  have hr : 10 < Module.finrank Z5 q.val.range :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
      ((by decide : 5 ^ 10 < 6 ^ 9).trans hcount)
  have hle := Submodule.finrank_mono (range_le_of_left_absorb (congrArg Subtype.val hleft))
  omega

/-- A corner element that reaches five distinct retained labels and omits
one retained label has linear rank ten. -/
theorem exact_transformation_five_nine_corner_rank_ten
    (hgen : Function.Surjective interpret) (p q : S.transitionMonoid)
    (hp : meaning p = prefixRetraction (by decide) 6)
    (hdim : Module.finrank Z5 p.val.range = 11) (hleft : p * q = q) (hright : q * p = q)
    (labels : Fin 5 ↪ Fin 9) (hlabels : ∀ i, labels i ∈ Set.range (meaning q))
    (missing : Fin 9) (hmissing : missing.val < 6)
    (havoids : ∀ t, meaning q t ≠ missing) :
    Module.finrank Z5 q.val.range = 10 := by
  have hcount := exact_transformation_image_card_bound_of_semantic_embedding
    (by decide : 2 ≤ 9) hgen S q labels hlabels
  rw [ZMod.card] at hcount
  have hlow : 9 < Module.finrank Z5 q.val.range :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hcount
  have hfixed : meaning p missing = missing := by
    rw [hp]
    exact ite_eq_left hmissing
  exact linear_corner_rank_eq_of_missing _ meaning p q 10 hdim hleft hright hlow
    missing hfixed havoids

/-- Saturation upgrades a one-sided compatible idempotent lift to an
equal-image lift. Its semantic retraction can differ from `a`'s. -/
theorem exact_transformation_five_nine_corner_same_image_lift
    (hgen : Function.Surjective interpret) (p a : S.transitionMonoid)
    (hp : meaning p = prefixRetraction (by decide) 6)
    (hdim : Module.finrank Z5 p.val.range = 11)
    (hpIdem : p * p = p) (haIdem : a * a = a) (hpa : p * a = a)
    (haDim : Module.finrank Z5 a.val.range = 10)
    (e : Function.End (Fin 9)) (he : e * e = e)
    (hae : meaning a * e = e) (hep : e * meaning p = e)
    (labels : Fin 5 ↪ Fin 9) (hlabels : ∀ i, labels i ∈ Set.range e)
    (missing : Fin 9) (hmissing : missing.val < 6) (havoids : ∀ t, e t ≠ missing) :
    ∃ z : S.transitionMonoid, meaning z = e ∧ z * z = z ∧
      p * z = z ∧ z * p = z ∧ z.val.range = a.val.range := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  obtain ⟨z, hz, hzz, hpz, hzp, haz⟩ := finite_idempotent_corner_lift_left_absorbed
    meaning (S.transitionMeaning_surjective hgen (fun _ _ h => h))
    p a hpIdem haIdem hpa e he hae hep
  have hzDim := exact_transformation_five_nine_corner_rank_ten S hgen p z hp hdim hpz hzp
    labels (by simpa only [hz] using hlabels) missing hmissing (by simpa only [hz] using havoids)
  have hle := range_le_of_left_absorb (congrArg Subtype.val haz)
  exact ⟨z, hz, hzz, hpz, hzp, Submodule.eq_of_le_of_finrank_le hle (by omega)⟩

end FiveNine

end Fugue
