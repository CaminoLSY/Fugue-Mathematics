import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

namespace Fugue

/-- Every class has a representative, and every nonfixed representative gives a
second distinct element in its class. -/
theorem twice_card_classes_le_card_add_fixed {X Q : Type*}
    [Finite X] [Finite Q] (move : X → X) (classOf : X → Q) (rep : Q → X)
    (hrep : Function.LeftInverse classOf rep)
    (hmove : ∀ x, classOf (move x) = classOf x) :
    2 * Nat.card Q ≤ Nat.card X + Nat.card {x : X // move x = x} := by
  classical
  let record : Q × Bool → X ⊕ {x : X // move x = x} := fun (q, b) =>
    if b then
      if h : move (rep q) = rep q then Sum.inr ⟨rep q, h⟩
      else Sum.inl (move (rep q))
    else Sum.inl (rep q)
  let readClass : X ⊕ {x : X // move x = x} → Q :=
    Sum.elim classOf (fun x => classOf x.val)
  have hclass (q : Q) (b : Bool) : readClass (record (q, b)) = q := by
    cases b with
    | false => exact hrep q
    | true =>
      by_cases h : move (rep q) = rep q
      · simpa [record, readClass, h] using hrep q
      · simpa [record, readClass, h, hmove] using hrep q
  have htwo (q : Q) : record (q, false) ≠ record (q, true) := by
    by_cases h : move (rep q) = rep q
    · simp [record, h]
    · simpa [record, h] using Ne.symm h
  have hinj : Function.Injective record := by
    rintro ⟨q, b⟩ ⟨q', b'⟩ h
    have hq : q = q' := by
      simpa only [hclass] using congrArg readClass h
    subst q'
    cases b <;> cases b'
    · rfl
    · exact (htwo q h).elim
    · exact (htwo q h.symm).elim
    · rfl
  have hcard := Nat.card_le_card_of_injective record hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_sum] at hcard
  simpa [Nat.mul_comm] using hcard

/-- The orbit quotient for repeated applications of a permutation and its inverse. -/
abbrev PermutationOrbits {X : Type*} (p : Equiv.Perm X) :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers p) X

/-- A permutation with few fixed points has correspondingly few distinct orbits. -/
theorem twice_card_permutation_orbits_le {X : Type*} [Finite X] (p : Equiv.Perm X) :
    2 * Nat.card (PermutationOrbits p) ≤ Nat.card X + Nat.card {x : X // p x = x} := by
  apply twice_card_classes_le_card_add_fixed p
    (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers p) X)) Quotient.out Quotient.out_eq
  intro x
  apply Quotient.sound
  change (MulAction.orbitRel (Subgroup.zpowers p) X) (p x) x
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨⟨p, Subgroup.mem_zpowers p⟩, rfl⟩

/-- If a semantic item can be transported inside a quotient orbit, it is
enough to allocate code slots in one selected fiber per orbit. -/
noncomputable def orbit_normalized_fiber_embedding
    {G X A : Type*} [Group G] [MulAction G X] {m : ℕ}
    (fits : A → X → Prop) (cover : ∀ a, ∃ x, fits a x)
    (transport : ∀ a x (g : G), fits a x → fits a (g • x))
    (encode : ∀ x, {a : A // fits a x} ↪ Fin m) :
    A ↪ MulAction.orbitRel.Quotient G X × Fin m := by
  let initial := fun a => (cover a).choose
  let orbit := fun a => Quotient.mk (MulAction.orbitRel G X) (initial a)
  have fitsRep (a : A) : fits a (orbit a).out := by
    have hrel : (MulAction.orbitRel G X) (orbit a).out (initial a) :=
      Quotient.exact (Quotient.out_eq (orbit a))
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
    rw [← hg]
    exact transport a _ g (cover a).choose_spec
  let slot (a : A) (q : MulAction.orbitRel.Quotient G X) (h : q = orbit a) : Fin m :=
    (encode q.out) ⟨a, h ▸ fitsRep a⟩
  refine ⟨fun a => (orbit a, slot a (orbit a) rfl), ?_⟩
  intro a b hab
  have horbit := congrArg Prod.fst hab
  have hslot := congrArg Prod.snd hab
  change orbit a = orbit b at horbit
  change slot a (orbit a) rfl = slot b (orbit b) rfl at hslot
  have hsame : slot b (orbit a) horbit = slot b (orbit b) rfl := by
    exact (Eq.rec (motive := fun q h => slot b q h.symm = slot b (orbit b) rfl) rfl
      horbit.symm)
  rw [← hsame] at hslot
  exact congrArg Subtype.val ((encode (orbit a).out).injective hslot)

/-- Cardinality of a finite-dimensional vector space over a finite field. -/
private theorem card_eq_field_pow_finrank (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Nat.card V = Nat.card K ^ Module.finrank K V := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let basis := Module.finBasis K V
  calc
    Nat.card V = Nat.card (Fin (Module.finrank K V) → K) :=
      Nat.card_congr basis.equivFun.toEquiv
    _ = Nat.card K ^ Module.finrank K V := by
      simp [Nat.card_eq_fintype_card]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- For a nonidentity linear automorphism in dimension three over F5 the
fixed subspace has at most 25 points, so its permutation has at most 75 orbits. -/
theorem card_linear_pair_orbits_le_seventy_five {V : Type*}
    [AddCommGroup V] [Module (ZMod 5) V] [FiniteDimensional (ZMod 5) V]
    [Finite V] (move : V ≃ₗ[ZMod 5] V) (hdim : Module.finrank (ZMod 5) V = 3)
    (hne : move ≠ LinearEquiv.refl (ZMod 5) V) :
    Nat.card (PermutationOrbits move.toEquiv) ≤ 75 := by
  let difference := move.toLinearMap - LinearMap.id
  have hproper : difference.ker ≠ ⊤ := by
    intro h
    apply hne
    ext v
    have hzero := LinearMap.ker_eq_top.mp h
    exact sub_eq_zero.mp (LinearMap.congr_fun hzero v)
  have hrank : Module.finrank (ZMod 5) difference.ker ≤ 2 := by
    have h := Submodule.finrank_lt hproper
    omega
  have hfixed : Nat.card {x : V // move x = x} ≤ 25 := by
    have equiv : {x : V // move x = x} ≃ difference.ker :=
      Equiv.subtypeEquivRight (fun x => by
        change (move x = x) ↔ move x - x = 0
        exact sub_eq_zero.symm)
    rw [Nat.card_congr equiv, card_eq_field_pow_finrank (ZMod 5)]
    simpa using Nat.pow_le_pow_right (show 0 < 5 by decide) hrank
  have hspace : Nat.card V = 125 := by
    rw [card_eq_field_pow_finrank (ZMod 5), hdim]
    norm_num [Nat.card_eq_fintype_card, ZMod.card]
  have horbits := twice_card_permutation_orbits_le move.toEquiv
  change 2 * Nat.card (PermutationOrbits move.toEquiv) ≤
    Nat.card V + Nat.card {x : V // move x = x} at horbits
  omega

/-- The numerical contradiction once the normalized pair encoding into at
most 241 slots per quotient orbit has been constructed. -/
theorem linear_pair_orbit_identity_of_capacity {V : Type*}
    [AddCommGroup V] [Module (ZMod 5) V] [FiniteDimensional (ZMod 5) V]
    [Finite V] (move : V ≃ₗ[ZMod 5] V) (hdim : Module.finrank (ZMod 5) V = 3)
    {m : ℕ} (hslots : m ≤ 241)
    (encode : Fin 18150 ↪ PermutationOrbits move.toEquiv × Fin m) :
    move = LinearEquiv.refl (ZMod 5) V := by
  by_contra hne
  have horbit := card_linear_pair_orbits_le_seventy_five move hdim hne
  have hcard := Nat.card_le_card_of_injective encode encode.injective
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
  have hcap := Nat.mul_le_mul horbit hslots
  omega

/-- The quotient action of the square of the binary exchange. -/
def binaryPairQuotientAction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (gain : V ≃ₗ[K] V) (hook : V →ₗ[K] K) : (K × V) ≃ₗ[K] (K × V) where
  toFun x := (x.1 + hook x.2, gain x.2)
  invFun x := (x.1 - hook (gain.symm x.2), gain.symm x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    ext
    · change x.1 + y.1 + hook (x.2 + y.2) = (x.1 + hook x.2) + (y.1 + hook y.2)
      rw [map_add]
      abel
    · exact map_add gain x.2 y.2
  map_smul' a x := by simp [mul_add]

/-- Evaluate the common quotient record on the retained two-label image. -/
def binaryPairRecord {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (gain : V ≃ₗ[K] V) (hook : V →ₗ[K] K) (d : K) (x y : V) : K × V :=
  (d + hook x + hook (gain x), gain (gain x) + y)

/-- Applying the binary exchange square preserves equality of pair records. -/
theorem binary_exchange_square_descends {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (gain : V ≃ₗ[K] V) (hook : V →ₗ[K] K) (d : K) (x y : V) :
    binaryPairRecord gain hook (d + hook (x + y)) (gain x) (gain y) =
      binaryPairQuotientAction gain hook (binaryPairRecord gain hook d x y) := by
  change (d + hook (x + y) + hook (gain x) + hook (gain (gain x)),
      gain (gain (gain x)) + gain y) =
    (d + hook x + hook (gain x) + hook (gain (gain x) + y),
      gain (gain (gain x) + y))
  rw [map_add hook, map_add hook, map_add gain]
  congr 1
  abel

/-- The trivial quotient action forces identity gain and zero line increment. -/
theorem binary_pair_quotient_trivial_parameters {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (gain : V ≃ₗ[K] V) (hook : V →ₗ[K] K)
    (h : binaryPairQuotientAction gain hook = LinearEquiv.refl K (K × V)) :
    gain = LinearEquiv.refl K V ∧ hook = 0 := by
  have heval (v : V) : (hook v, gain v) = (0, v) := by
    simpa [binaryPairQuotientAction] using DFunLike.congr_fun h (0, v)
  constructor
  · ext v
    exact congrArg Prod.snd (heval v)
  · ext v
    exact congrArg Prod.fst (heval v)

/-- The one line coordinate and the sum of the three label coordinates. -/
def labelCoordinateSum (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (K × V × V × V) →ₗ[K] K × V where
  toFun x := (x.1, x.2.1 + x.2.2.1 + x.2.2.2)
  map_add' x y := by
    change (x.1 + y.1, (x.2.1 + y.2.1) + (x.2.2.1 + y.2.2.1) + (x.2.2.2 + y.2.2.2)) =
      (x.1 + y.1, (x.2.1 + x.2.2.1 + x.2.2.2) + (y.2.1 + y.2.2.1 + y.2.2.2))
    congr 1
    abel
  map_smul' a x := by
    change (a * x.1, a • x.2.1 + a • x.2.2.1 + a • x.2.2.2) =
      (a * x.1, a • (x.2.1 + x.2.2.1 + x.2.2.2))
    simp only [smul_add]

/-- The zero-sum space for three d-dimensional labels and one line has dimension 2d. -/
theorem finrank_labelCoordinateSum_ker (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    Module.finrank K (labelCoordinateSum K V).ker = 2 * Module.finrank K V := by
  have hsurj : Function.Surjective (labelCoordinateSum K V) := by
    rintro ⟨d, v⟩
    exact ⟨(d, v, 0, 0), by simp [labelCoordinateSum]⟩
  have hdim := (labelCoordinateSum K V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj] at hdim
  simp only [finrank_top, Module.finrank_prod, Module.finrank_self] at hdim
  omega

/-- Identity-gain erasures preserve the line and total; their three kernels are
confined to the four-dimensional zero-sum space when each label has two coordinates. -/
theorem finrank_three_identity_gain_kernels_le_four {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hdim : Module.finrank K V = 2)
    (a b c : (K × V × V × V) →ₗ[K] K × V × V × V)
    (ha : (labelCoordinateSum K V).comp a = labelCoordinateSum K V)
    (hb : (labelCoordinateSum K V).comp b = labelCoordinateSum K V)
    (hc : (labelCoordinateSum K V).comp c = labelCoordinateSum K V) :
    Module.finrank K ↥(a.ker ⊔ b.ker ⊔ c.ker) ≤ 4 := by
  let sum := labelCoordinateSum K V
  have hin {f : (K × V × V × V) →ₗ[K] K × V × V × V}
      (hf : sum.comp f = sum) : f.ker ≤ sum.ker := by
    intro x hx
    change sum x = 0
    rw [← LinearMap.congr_fun hf x, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hle := Submodule.finrank_mono (sup_le (sup_le (hin ha) (hin hb)) (hin hc))
  change Module.finrank K ↥(a.ker ⊔ b.ker ⊔ c.ker) ≤
    Module.finrank K (labelCoordinateSum K V).ker at hle
  rw [finrank_labelCoordinateSum_ker, hdim] at hle
  exact hle

/-- The final local contradiction. The caller supplies the normalized codes, the
five-dimensional kernel lower bound and the erasure coordinate equations in
their conservation form. -/
theorem no_normalized_pair_codes_with_large_kernel_sum {V : Type*}
    [AddCommGroup V] [Module (ZMod 5) V] [FiniteDimensional (ZMod 5) V]
    [Finite V] (hdim : Module.finrank (ZMod 5) V = 2)
    (gain : V ≃ₗ[ZMod 5] V) (hook : V →ₗ[ZMod 5] ZMod 5)
    {m : ℕ} (hslots : m ≤ 241)
    (encode : Fin 18150 ↪ PermutationOrbits (binaryPairQuotientAction gain hook).toEquiv × Fin m)
    (a b c : (ZMod 5 × V × V × V) →ₗ[ZMod 5] ZMod 5 × V × V × V)
    (preservesTotal : gain = LinearEquiv.refl (ZMod 5) V → hook = 0 →
      (labelCoordinateSum (ZMod 5) V).comp a = labelCoordinateSum (ZMod 5) V ∧
      (labelCoordinateSum (ZMod 5) V).comp b = labelCoordinateSum (ZMod 5) V ∧
      (labelCoordinateSum (ZMod 5) V).comp c = labelCoordinateSum (ZMod 5) V)
    (hlarge : 5 ≤ Module.finrank (ZMod 5) ↥(a.ker ⊔ b.ker ⊔ c.ker)) : False := by
  have hq : Module.finrank (ZMod 5) (ZMod 5 × V) = 3 := by
    simp [Module.finrank_prod, hdim]
  have hid := linear_pair_orbit_identity_of_capacity
    (binaryPairQuotientAction gain hook) hq hslots encode
  obtain ⟨hGain, hHook⟩ := binary_pair_quotient_trivial_parameters gain hook hid
  obtain ⟨ha, hb, hc⟩ := preservesTotal hGain hHook
  have hsmall := finrank_three_identity_gain_kernels_le_four hdim a b c ha hb hc
  omega

end Fugue
