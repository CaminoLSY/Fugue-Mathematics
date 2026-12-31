/-
# FiniteLinearCover: classical idempotent lifting and linear rank budgets

A finite monoid of actual operators can cover a semantic monoid without
representing it faithfully. Strict chains of semantic idempotents still lift
inside successive corners and cost one image dimension at each step.
Ordered-idempotent lifting is classical; no priority is claimed here.
-/

import Fugue.Theorem.ExactLinearStream
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic

namespace Fugue

private theorem finite_semigroup_idempotent
    (S : Type*) [Semigroup S] [Finite S] [Nonempty S] : ∃ e : S, e * e = e := by
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  exact exists_idempotent_of_compact_t2_of_continuous_mul_left
    (fun _ => continuous_of_discreteTopology)

/-- An idempotent semantic fiber contains an idempotent whose linear image is
contained in that of any prescribed lift. -/
theorem finite_linear_idempotent_below_lift
    {K V M : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid M]
    (S : Submonoid (Module.End K V)) [Finite S]
    (π : S →* M) (a : S) (ha : π a * π a = π a) :
    ∃ p : S, π p = π a ∧ p * p = p ∧ p.val.range ≤ a.val.range := by
  let C : Subsemigroup S := {
    carrier := {s | π s = π a ∧ s.val.range ≤ a.val.range}
    mul_mem' := by
      intro x y hx hy
      refine ⟨?_, ?_⟩
      · rw [map_mul, hx.1, hy.1, ha]
      · exact (LinearMap.range_comp_le_range y.val x.val).trans hx.2 }
  let : Nonempty C := ⟨⟨a, rfl, le_rfl⟩⟩
  obtain ⟨p, hp⟩ := finite_semigroup_idempotent C
  exact ⟨p.val, p.property.1, congrArg Subtype.val hp, p.property.2⟩

/-- A lift in the corner is chosen for this one step. No section of all
semantic idempotents is assumed. -/
theorem finite_idempotent_corner_lift
    {S M : Type*} [Monoid S] [Monoid M] [Finite S]
    (π : S →* M) (hπ : Function.Surjective π)
    (p : S) (hp : p * p = p) (e : M) (he : e * e = e)
    (hleft : π p * e = e) (hright : e * π p = e) :
    ∃ z : S, π z = e ∧ z * z = z ∧ p * z = z ∧ z * p = z := by
  obtain ⟨x, hx⟩ := hπ e
  let C : Subsemigroup S := {
    carrier := {s | π s = e ∧ p * s = s ∧ s * p = s}
    mul_mem' := by
      intro a b ha hb
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, ha.1, hb.1, he]
      · rw [← mul_assoc, ha.2.1]
      · rw [mul_assoc, hb.2.2] }
  have hmem : p * x * p ∈ C := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hx, hleft, hright]
    · simp only [← mul_assoc, hp]
    · simp only [mul_assoc, hp]
  let : Nonempty C := ⟨⟨p * x * p, hmem⟩⟩
  obtain ⟨z, hz⟩ := finite_semigroup_idempotent C
  exact ⟨z.val, z.property.1, congrArg Subtype.val hz, z.property.2.1, z.property.2.2⟩

/-- Lift a semantic idempotent in `p`'s corner while placing its linear image
inside the image of a selected idempotent `a`. The extra relation is only
left absorption, so distinct semantic idempotents may share the image. -/
theorem finite_idempotent_corner_lift_left_absorbed
    {S M : Type*} [Monoid S] [Monoid M] [Finite S]
    (π : S →* M) (hπ : Function.Surjective π)
    (p a : S) (hp : p * p = p) (ha : a * a = a) (hpa : p * a = a)
    (e : M) (he : e * e = e) (hae : π a * e = e) (hep : e * π p = e) :
    ∃ z : S, π z = e ∧ z * z = z ∧ p * z = z ∧ z * p = z ∧ a * z = z := by
  obtain ⟨x, hx⟩ := hπ e
  let C : Subsemigroup S := {
    carrier := {s | π s = e ∧ a * s = s ∧ s * p = s}
    mul_mem' := by
      intro u v hu hv
      refine ⟨?_, ?_, ?_⟩
      · rw [map_mul, hu.1, hv.1, he]
      · rw [← mul_assoc, hu.2.1]
      · rw [mul_assoc, hv.2.2] }
  have hmem : a * x * p ∈ C := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul, hx, hae, hep]
    · simp only [← mul_assoc, ha]
    · simp only [mul_assoc, hp]
  let : Nonempty C := ⟨⟨a * x * p, hmem⟩⟩
  obtain ⟨z, hz⟩ := finite_semigroup_idempotent C
  have haz := z.property.2.1
  have hpz : p * z.val = z.val := by
    calc
      p * z.val = p * (a * z.val) := congrArg (p * ·) haz.symm
      _ = z.val := by rw [← mul_assoc, hpa, haz]
  exact ⟨z.val, z.property.1, congrArg Subtype.val hz, hpz, z.property.2.2, haz⟩

/-- If a finite linear operator has the same image as a projection and
absorbs it on the right, a positive power is exactly that projection. -/
theorem finite_linear_pow_eq_of_range_eq_and_right_absorb
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
    (p q : Module.End K V) (hrange : q.range = p.range) (habsorb : q * p = q) :
    ∃ m : ℕ, 0 < m ∧ q ^ m = p := by
  classical
  let act (y : p.range) : p.range :=
    ⟨q y, (le_of_eq hrange) (LinearMap.mem_range_self q y)⟩
  have hsurj : Function.Surjective act := by
    intro y
    have hy : (y : V) ∈ q.range := (le_of_eq hrange.symm) y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨⟨p x, LinearMap.mem_range_self p x⟩, Subtype.ext ?_⟩
    exact (congrArg (fun T : Module.End K V => T x) habsorb).trans hx
  let perm : Equiv.Perm p.range := Equiv.ofBijective act
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hact (m : ℕ) (y : p.range) : ((perm ^ m) y : V) = (q ^ m) y := by
    induction m generalizing y with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Module.End.mul_apply]
      exact ih (perm y)
  have hm : 0 < orderOf perm := (isOfFinOrder_of_finite perm).orderOf_pos
  have hfix (y : p.range) : (q ^ orderOf perm) y = y := by
    rw [← hact, pow_orderOf_eq_one]
    rfl
  have hright (m : ℕ) (hm : 0 < m) : q ^ m * p = q ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [pow_succ, mul_assoc, habsorb]
  refine ⟨orderOf perm, hm, LinearMap.ext fun y => ?_⟩
  calc
    (q ^ orderOf perm) y = (q ^ orderOf perm) (p y) := by
      rw [← Module.End.mul_apply, hright _ hm]
    _ = p y := hfix ⟨p y, LinearMap.mem_range_self p y⟩

/-- If both products retain their designated image ranks, the rotated
operator has a positive power equal to the chosen corner projection. -/
theorem finite_linear_rotated_power_of_full_rank
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite V] (p a u : Module.End K V)
    (hp : p * p = p)
    (hrank : Module.finrank K (a * p).range = Module.finrank K a.range)
    (halign : Module.finrank K (p * u * a).range = Module.finrank K p.range) :
    ∃ m : ℕ, 0 < m ∧ (p * u * a * p) ^ m = p := by
  have haRange : (a * p).range = a.range :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range p a) (by rw [hrank])
  have halignLe : (p * u * a).range ≤ p.range := by
    rw [mul_assoc]
    exact LinearMap.range_comp_le_range (u * a) p
  have hpRange : (p * u * a).range = p.range :=
    Submodule.eq_of_le_of_finrank_le halignLe (by rw [halign])
  have hrotatedRange : (p * u * a * p).range = p.range := by
    rw [mul_assoc (p * u) a p, ← hpRange]
    change ((p * u).comp (a * p)).range = ((p * u).comp a).range
    rw [LinearMap.range_comp, LinearMap.range_comp, haRange]
  exact finite_linear_pow_eq_of_range_eq_and_right_absorb p (p * u * a * p)
    hrotatedRange (by rw [mul_assoc, hp])

/-- A semantic label fixed by the projection and missing from a rotated
product forces an actual rank drop when the aligned product has full rank. -/
theorem finite_linear_cover_rank_drop_of_rotated_missing
    {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite V] (S : Submonoid (Module.End K V))
    (π : S →* Function.End X) (p a u : S) (hp : p * p = p)
    (halign : Module.finrank K (p * u * a).val.range = Module.finrank K p.val.range)
    (label : X) (hfix : π p label = label) (hmissing : ∀ x, π (p * u * a * p) x ≠ label) :
    Module.finrank K (a * p).val.range < Module.finrank K a.val.range := by
  by_contra hdrop
  change ¬ Module.finrank K (a.val * p.val).range < Module.finrank K a.val.range at hdrop
  have hle : (a.val * p.val).range ≤ a.val.range := LinearMap.range_comp_le_range p.val a.val
  have hrank := le_antisymm (Submodule.finrank_mono hle) (Nat.le_of_not_gt hdrop)
  obtain ⟨m, hm, hpow⟩ := finite_linear_rotated_power_of_full_rank
    p.val a.val u.val (congrArg Subtype.val hp) hrank halign
  have hpowSub : (p * u * a * p) ^ m = p := Subtype.ext hpow
  have hpowSem : π (p * u * a * p) ^ m = π p := by rw [← map_pow, hpowSub]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pow_succ'] at hpowSem
  have heval := congrFun hpowSem label
  change π (p * u * a * p) ((π (p * u * a * p) ^ k) label) = π p label at heval
  exact hmissing _ (heval.trans hfix)

theorem nested_linear_range_finrank_lt
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {a b : Module.End K V}
    (hbb : b * b = b) (hab : a * b = b) (hba : b * a = b) (hne : a ≠ b) :
    Module.finrank K (LinearMap.range b) < Module.finrank K (LinearMap.range a) := by
  have hle : LinearMap.range b ≤ LinearMap.range a := by
    rintro y ⟨v, rfl⟩
    refine ⟨b v, ?_⟩
    exact congrArg (fun T : Module.End K V => T v) hab
  have hneRange : LinearMap.range b ≠ LinearMap.range a := by
    intro heq
    apply hne
    apply LinearMap.ext
    intro v
    have hv : a v ∈ LinearMap.range b := by rw [heq]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    have hfix : b (a v) = a v := by
      rw [← hw]
      exact congrArg (fun T : Module.End K V => T w) hbb
    exact hfix.symm.trans (congrArg (fun T : Module.End K V => T v) hba)
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hneRange)

/-- Each strict semantic step costs a dimension, even though the map from
the actual operator monoid onto the semantic monoid need not be injective. -/
theorem finite_linear_cover_chain_rank_bound
    {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Monoid M]
    (S : Submonoid (Module.End K V)) [Finite S]
    (π : S →* M) (hπ : Function.Surjective π) (e : ℕ → M) (L : ℕ)
    (hidem : ∀ i ≤ L, e i * e i = e i)
    (hstep : ∀ i < L,
      e i * e (i + 1) = e (i + 1) ∧
      e (i + 1) * e i = e (i + 1) ∧ e i ≠ e (i + 1)) :
    ∃ p : S, π p = e L ∧ p * p = p ∧
      Module.finrank K (LinearMap.range p.val) + L ≤ Module.finrank K V := by
  induction L with
  | zero =>
      obtain ⟨p, hp, hpp, _, _⟩ := finite_idempotent_corner_lift π hπ
        1 (one_mul 1) (e 0) (hidem 0 le_rfl)
        (by rw [π.map_one, one_mul]) (by rw [π.map_one, mul_one])
      exact ⟨p, hp, hpp, by simpa using (LinearMap.range p.val).finrank_le⟩
  | succ L ih =>
      obtain ⟨p, hp, hpp, hdim⟩ := ih
        (fun i hi => hidem i (by omega)) (fun i hi => hstep i (by omega))
      obtain ⟨hl, hr, hne⟩ := hstep L (by omega)
      obtain ⟨z, hz, hzz, hpz, hzp⟩ := finite_idempotent_corner_lift π hπ
        p hpp (e (L + 1)) (hidem (L + 1) le_rfl)
        (by rw [hp]; exact hl) (by rw [hp]; exact hr)
      have hdiff : p.val ≠ z.val := by
        intro heq
        exact hne (hp.symm.trans ((congrArg π (Subtype.ext heq)).trans hz))
      have hlt := nested_linear_range_finrank_lt
        (congrArg Subtype.val hzz) (congrArg Subtype.val hpz)
        (congrArg Subtype.val hzp) hdiff
      exact ⟨z, hz, hzz, by omega⟩

end Fugue
