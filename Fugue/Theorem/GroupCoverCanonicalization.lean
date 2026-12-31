import Fugue.Theorem.PGroupCoinvariantNorm
import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Canonical factors of a cyclic group-cover representation

The semantic kernel is a normal subgroup. Imposing the equal-coset equations on
the cyclic orbit gives precisely the coinvariants by that subgroup. The induced
orbit is exact if and only if its initial stabilizer is the semantic kernel.
-/

namespace Fugue.GroupCover

open Representation

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (ρ : Representation K G V) (H : Subgroup G) [H.Normal]

/-- Linear relations required by canonical states on the semantic cosets. -/
def orbitRelations (v : V) : Submodule K V :=
  Submodule.span K {x | ∃ g h : G, (g : G ⧸ H) = h ∧ ρ g v - ρ h v = x}

abbrev project : V →ₗ[K] Coinvariants (ρ.comp H.subtype) :=
  Coinvariants.mk (ρ.comp H.subtype)

theorem orbitRelations_eq_coinvariants_ker (v : V)
    (hcyclic : Submodule.span K (Set.range fun g => ρ g v) = ⊤) :
    orbitRelations ρ H v = Coinvariants.ker (ρ.comp H.subtype) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, h, hcoset, rfl⟩
    apply (Coinvariants.mk_eq_iff _).mp
    exact congrArg (fun q => quotientToCoinvariants ρ H q (project ρ H v)) hcoset
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨h, x⟩, rfl⟩
    have horbit : Submodule.span K (Set.range fun g => ρ g v) ≤
        (orbitRelations ρ H v).comap (ρ h - LinearMap.id) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      change ρ h (ρ g v) - ρ g v ∈ orbitRelations ρ H v
      apply Submodule.subset_span
      refine ⟨(h : G) * g, g, ?_, ?_⟩
      · change QuotientGroup.mk' H ((h : G) * g) = QuotientGroup.mk' H g
        rw [map_mul]
        have hq : ((h : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
        rw [show QuotientGroup.mk' H h = (h : G ⧸ H) from rfl, hq, one_mul]
      · simp only [map_mul, Module.End.mul_apply]
    rw [hcyclic] at horbit
    exact horbit Submodule.mem_top

/-- Every canonical linear image of the cyclic orbit factors uniquely through
the semantic coinvariants. The target need not be cyclic. -/
theorem linear_factor_descends (v : V)
    (hcyclic : Submodule.span K (Set.range fun g => ρ g v) = ⊤)
    (f : V →ₗ[K] W)
    (hfactor : ∀ g h : G, (g : G ⧸ H) = h → f (ρ g v) = f (ρ h v)) :
    ∃! lift : Coinvariants (ρ.comp H.subtype) →ₗ[K] W,
      ∀ x, lift (project ρ H x) = f x := by
  have hker : Coinvariants.ker (ρ.comp H.subtype) ≤ LinearMap.ker f := by
    rw [← orbitRelations_eq_coinvariants_ker ρ H v hcyclic]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, h, hcoset, rfl⟩
    simp [hfactor g h hcoset]
  refine ⟨Submodule.liftQ _ f hker, fun _ => rfl, ?_⟩
  intro other hother
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (ρ.comp H.subtype) q
  exact hother x

theorem coset_separation_iff_stabilizer_le (τ : Representation K G W) (v : W) :
    (∀ g h : G, τ g v = τ h v → (g : G ⧸ H) = h) ↔ τ.stabilizer v ≤ H := by
  constructor
  · intro h g hg
    exact (QuotientGroup.eq_one_iff g).mp
      (h g 1 (by simpa using Representation.mem_stabilizer.mp hg))
  · intro h g t heq
    have ht : g⁻¹ * t ∈ τ.stabilizer v := by
      apply Representation.mem_stabilizer.mpr
      rw [map_mul, Module.End.mul_apply, ← heq, ← Module.End.mul_apply, ← map_mul]
      simp
    exact QuotientGroup.eq.mpr (h ht)

/-- Coinvariants preserve every coset distinction exactly when the initial
coinvariant has no stabilizer larger than the semantic kernel. -/
theorem coinvariants_exact_iff_stabilizer_eq (v : V) :
    (∀ g h : G, project ρ H (ρ g v) = project ρ H (ρ h v) ↔ (g : G ⧸ H) = h) ↔
      (toCoinvariants ρ H).stabilizer (project ρ H v) = H := by
  have hcanonical (g h : G) (hq : (g : G ⧸ H) = h) :
      project ρ H (ρ g v) = project ρ H (ρ h v) :=
    congrArg (fun q => quotientToCoinvariants ρ H q (project ρ H v)) hq
  have hsub : H ≤ (toCoinvariants ρ H).stabilizer (project ρ H v) := by
    intro h hh
    apply Representation.mem_stabilizer.mpr
    exact Coinvariants.mk_self_apply (ρ.comp H.subtype) (⟨h, hh⟩ : H) v
  have hsep := coset_separation_iff_stabilizer_le H (toCoinvariants ρ H) (project ρ H v)
  constructor
  · intro h
    apply le_antisymm (hsep.mp fun g t => (h g t).mp) hsub
  · intro h g t
    exact ⟨hsep.mpr (le_of_eq h) g t, hcanonical g t⟩

/-- If any linear factor is exact, then the canonical quotient is exact. -/
theorem coinvariants_exact_of_linear_factor (v : V)
    (hcyclic : Submodule.span K (Set.range fun g => ρ g v) = ⊤)
    (f : V →ₗ[K] W)
    (hf : ∀ g h : G, f (ρ g v) = f (ρ h v) ↔ (g : G ⧸ H) = h) :
    (toCoinvariants ρ H).stabilizer (project ρ H v) = H := by
  obtain ⟨lift, hlift, _⟩ := linear_factor_descends ρ H v hcyclic f
    (fun g h => (hf g h).mpr)
  apply (coinvariants_exact_iff_stabilizer_eq ρ H v).mp
  intro g h
  refine ⟨fun heq => (hf g h).mp ?_, ?_⟩
  · simpa only [hlift] using congrArg lift heq
  · intro hq
    exact congrArg (fun q => quotientToCoinvariants ρ H q (project ρ H v)) hq

omit [H.Normal] in
/-- Invariant linear observations separate exactly the coinvariant states. -/
theorem project_eq_iff_invariant_functionals (x y : V) :
    project ρ H x = project ρ H y ↔
      ∀ f : V →ₗ[K] K, (∀ h : H, f ∘ₗ ρ h = f) → f x = f y := by
  constructor
  · intro h f hf
    exact congrArg (Coinvariants.lift (ρ.comp H.subtype) f hf) h
  · intro h
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro d
    rw [map_sub, sub_eq_zero]
    apply h (d ∘ₗ project ρ H)
    intro g
    apply LinearMap.ext
    intro z
    change d (project ρ H (ρ g z)) = d (project ρ H z)
    exact congrArg d (Coinvariants.mk_self_apply (ρ.comp H.subtype) g z)

omit [H.Normal] in
theorem coinvariants_ker_eq_bot_of_trivial (hfixed : ∀ (h : H) (x : V), ρ h x = x) :
    Coinvariants.ker (ρ.comp H.subtype) = ⊥ := by
  apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
  rintro _ ⟨⟨h, x⟩, rfl⟩
  change ρ h x - x ∈ (⊥ : Submodule K V)
  rw [hfixed, sub_self]
  exact Submodule.zero_mem _

section Norm

variable [Fintype H]

/-- The subgroup norm factors through the coinvariants in every characteristic. -/
noncomputable def normOnCoinvariants : Coinvariants (ρ.comp H.subtype) →ₗ[K] V :=
  Fugue.CoinvariantNorm.map (ρ.comp H.subtype)

omit [H.Normal] in
@[simp]
theorem normOnCoinvariants_project (x : V) :
    normOnCoinvariants ρ H (project ρ H x) = Representation.norm (ρ.comp H.subtype) x := rfl

omit [H.Normal] in
theorem project_norm (x : V) :
    project ρ H (Representation.norm (ρ.comp H.subtype) x) =
      (Fintype.card H : K) • project ρ H x := by
  simp only [project, Representation.norm, LinearMap.sum_apply, map_sum,
    Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

omit [H.Normal] in
theorem normOnCoinvariants_injective (hcard : (Fintype.card H : K) ≠ 0) :
    Function.Injective (normOnCoinvariants ρ H) := by
  intro x y heq
  obtain ⟨a, rfl⟩ := Coinvariants.mk_surjective (ρ.comp H.subtype) x
  obtain ⟨b, rfl⟩ := Coinvariants.mk_surjective (ρ.comp H.subtype) y
  change Representation.norm (ρ.comp H.subtype) a = Representation.norm (ρ.comp H.subtype) b at heq
  have hh := congrArg (fun z => (Fintype.card H : K)⁻¹ • project ρ H z) heq
  simpa only [project_norm, smul_smul, inv_mul_cancel₀ hcard, one_smul] using hh

omit [H.Normal] in
theorem normOnCoinvariants_fixed (q : Coinvariants (ρ.comp H.subtype)) (h : H) :
    ρ h (normOnCoinvariants ρ H q) = normOnCoinvariants ρ H q := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (ρ.comp H.subtype) q
  exact Representation.self_norm_apply (ρ.comp H.subtype) h x

omit [H.Normal] in
theorem normOnCoinvariants_injective_of_projective
    [Module.Projective (MonoidAlgebra K H) (Representation.asModule (ρ.comp H.subtype))] :
    Function.Injective (normOnCoinvariants ρ H) :=
  Fugue.CoinvariantNorm.projective_injective (ρ.comp H.subtype)

omit [H.Normal] in
theorem normOnCoinvariants_injective_iff_free_pGroup {p : ℕ} [Fact p.Prime] [CharP K p]
    (hH : IsPGroup p H) : Function.Injective (normOnCoinvariants ρ H) ↔
      Module.Free (MonoidAlgebra K H) (Representation.asModule (ρ.comp H.subtype)) :=
  Fugue.CoinvariantNorm.injective_iff_free_asModule (ρ.comp H.subtype) hH

omit [H.Normal] in
/-- If a subgroup acts trivially, its norm can still erase all coinvariants
when its order vanishes in the coefficient field. -/
theorem normOnCoinvariants_zero_of_trivial (hcard : (Fintype.card H : K) = 0)
    (hfixed : ∀ (h : H) (x : V), ρ h x = x) : normOnCoinvariants ρ H = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (ρ.comp H.subtype) q
  change Representation.norm (ρ.comp H.subtype) x = 0
  simp only [Representation.norm, LinearMap.sum_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, hfixed, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, hcard, zero_smul]

omit [H.Normal] in
theorem normOnCoinvariants_existsUnique_of_fixed (x : V)
    (hfixed : ∀ h : H, ρ h x = x) (hcard : (Fintype.card H : K) ≠ 0) :
    ∃! q, normOnCoinvariants ρ H q = x := by
  have hnorm : Representation.norm (ρ.comp H.subtype) x = (Fintype.card H : K) • x := by
    simp only [Representation.norm, LinearMap.sum_apply, MonoidHom.comp_apply,
      Subgroup.subtype_apply, hfixed, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  let q := project ρ H ((Fintype.card H : K)⁻¹ • x)
  have hq : normOnCoinvariants ρ H q = x := by
    simp only [q, normOnCoinvariants_project, map_smul, hnorm, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  exact ⟨q, hq, fun y hy => normOnCoinvariants_injective ρ H hcard (hy.trans hq.symm)⟩

theorem subgroup_norm_commutes (g : G) (x : V) :
    Representation.norm (ρ.comp H.subtype) (ρ g x) =
      ρ g (Representation.norm (ρ.comp H.subtype) x) := by
  classical
  simp only [Representation.norm, LinearMap.sum_apply, map_sum, MonoidHom.comp_apply,
    Subgroup.subtype_apply, ← Module.End.mul_apply, ← map_mul]
  refine Fintype.sum_bijective (MulAut.conjNormal (H := H) g⁻¹)
    (MulAut.conjNormal (H := H) g⁻¹).bijective _ _ ?_
  intro h
  simp [mul_assoc]

/-- When the subgroup order is nonzero in the field, its norm and the
coinvariant projection give exactly the same initial stabilizer. -/
theorem norm_stabilizer_eq_coinvariants (v : V) (hcard : (Fintype.card H : K) ≠ 0) :
    ρ.stabilizer (Representation.norm (ρ.comp H.subtype) v) =
      (toCoinvariants ρ H).stabilizer (project ρ H v) := by
  ext g
  simp only [Representation.mem_stabilizer, toCoinvariants_mk]
  rw [← subgroup_norm_commutes ρ H g v]
  change (normOnCoinvariants ρ H) (project ρ H (ρ g v)) =
      (normOnCoinvariants ρ H) (project ρ H v) ↔ _
  exact (normOnCoinvariants_injective ρ H hcard).eq_iff

theorem average_stabilizer_eq_coinvariants (v : V) (hcard : (Fintype.card H : K) ≠ 0) :
    ρ.stabilizer ((Fintype.card H : K)⁻¹ • Representation.norm (ρ.comp H.subtype) v) =
      (toCoinvariants ρ H).stabilizer (project ρ H v) := by
  rw [← norm_stabilizer_eq_coinvariants ρ H v hcard]
  have hinj : Function.Injective (fun x : V => (Fintype.card H : K)⁻¹ • x) := by
    intro a b h
    have hh := congrArg (fun x : V => (Fintype.card H : K) • x) h
    simpa only [smul_smul, mul_inv_cancel₀ hcard, one_smul] using hh
  ext g
  simp only [Representation.mem_stabilizer, map_smul]
  exact hinj.eq_iff

end Norm

end Fugue.GroupCover
