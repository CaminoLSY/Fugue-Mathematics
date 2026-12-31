import Fugue.Theorem.CoinvariantNorm
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coinvariant norm and freeness for finite p-groups

A nonzero orbit spans a finite space over the prime field. Its number of
fixed vectors is divisible by p, and it already contains the zero vector.
Use this fixed-vector lemma on a quotient and a kernel of a free cover to
show that injectivity of the norm on coinvariants forces freeness.
-/

namespace Fugue.CoinvariantNorm

open Representation
open scoped MonoidAlgebra

variable {p : ℕ} {K G V : Type*} [Fact p.Prime]
  [Group G] [Finite G] [AddCommGroup V]

private theorem exists_nonzero_fixed_prime_field [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V) (hG : IsPGroup p G)
    [Nontrivial V] : ∃ x : V, x ≠ 0 ∧ ∀ g : G, ρ g x = x := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let U : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range fun g : G => ρ g v)
  have hmem (g : G) (x : V) (hx : x ∈ U) : ρ g x ∈ U := by
    have hle : U ≤ U.comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨h, rfl⟩
      change ρ g (ρ h v) ∈ U
      exact Submodule.subset_span ⟨g * h, by
        change ρ (g * h) v = ρ g (ρ h v)
        rw [map_mul, Module.End.mul_apply]⟩
    exact hle hx
  let : MulAction G U :=
    { smul := fun g x => ⟨ρ g x, hmem g x x.property⟩
      one_smul := fun x => Subtype.ext (by change ρ 1 (x : V) = x; simp)
      mul_smul := fun g h x => Subtype.ext (by
        change ρ (g * h) (x : V) = ρ g (ρ h (x : V))
        rw [map_mul, Module.End.mul_apply]) }
  let : Module.Finite (ZMod p) U := Module.Finite.span_of_finite (ZMod p) (Set.finite_range _)
  let : Finite U := Module.finite_of_finite (ZMod p)
  let : Fintype U := Fintype.ofFinite U
  have hvU : v ∈ U := Submodule.subset_span ⟨1, by simp⟩
  let : Nontrivial U := nontrivial_of_ne ⟨v, hvU⟩ 0 (fun h => hv (congrArg Subtype.val h))
  have hdvd : p ∣ Nat.card U := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact dvd_pow_self _ (ne_of_gt (Module.finrank_pos (R := ZMod p) (M := U)))
  have hz : (0 : U) ∈ MulAction.fixedPoints G U :=
    MulAction.mem_fixedPoints.mpr (fun g => Subtype.ext ((ρ g).map_zero))
  obtain ⟨x, hx, hxn⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hdvd hz
  refine ⟨x, fun h => hxn (Subtype.ext h.symm), fun g => ?_⟩
  exact congrArg Subtype.val (MulAction.mem_fixedPoints.mp hx g)

private def asPrimeField {p : ℕ} [Field K] [Module K V] [Module (ZMod p) V]
    (ρ : Representation K G V) : Representation (ZMod p) G V where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap p
  map_one' := LinearMap.ext (fun x => by change ρ 1 x = x; simp)
  map_mul' g h := LinearMap.ext (fun x => by
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul, Module.End.mul_apply])

theorem exists_nonzero_fixed [Field K] [CharP K p] [Module K V]
    (ρ : Representation K G V) (hG : IsPGroup p G)
    [Nontrivial V] : ∃ x : V, x ≠ 0 ∧ ∀ g : G, ρ g x = x := by
  let : Module (ZMod p) V := AddCommGroup.zmodModule
    (fun x => by simp [← Nat.cast_smul_eq_nsmul K])
  exact exists_nonzero_fixed_prime_field (asPrimeField ρ) hG

section Converse

variable [Field K] [CharP K p] [Module K V]

private theorem coinvariants_nontrivial (ρ : Representation K G V) (hG : IsPGroup p G)
    [Nontrivial V] : Nontrivial (Coinvariants ρ) := by
  obtain ⟨f, hf, hfixed⟩ := exists_nonzero_fixed ρ.dual hG
  have hcomm (g : G) : f ∘ₗ ρ g = f := by
    simpa only [Representation.dual_apply, inv_inv, Module.Dual.transpose_apply] using hfixed g⁻¹
  obtain ⟨x, hx⟩ : ∃ x : V, f x ≠ 0 := by
    by_contra! he
    exact hf (LinearMap.ext fun x => he x)
  refine nontrivial_of_ne (Coinvariants.mk ρ x) 0 (fun he => hx ?_)
  simpa only [Coinvariants.lift_mk, map_zero] using
    congrArg (Coinvariants.lift ρ f hcomm) he

private theorem surjective_of_coinvariants_surjective
    {W : Type*} [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (hG : IsPGroup p G) (f : σ.IntertwiningMap ρ)
    (hf : Function.Surjective (Coinvariants.map σ ρ f)) : Function.Surjective f := by
  let R := f.range.toSubmodule
  suffices R = ⊤ by exact LinearMap.range_eq_top.mp this
  by_contra hn
  let τ := ρ.quotient R (fun g _ hx => f.range.apply_mem_toSubmodule g hx)
  let q : ρ.IntertwiningMap τ := ⟨R.mkQ, fun _ => LinearMap.ext (fun _ => rfl)⟩
  let : Nontrivial (V ⧸ R) := Submodule.Quotient.nontrivial_iff.mpr hn
  let : Nontrivial (Coinvariants τ) := coinvariants_nontrivial τ hG
  have hzero (x : V) : Coinvariants.mk τ (q x) = 0 := by
    obtain ⟨y, hy⟩ := hf (Coinvariants.mk ρ x)
    obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective σ y
    have hq : q (f z) = 0 := (Submodule.Quotient.mk_eq_zero R).mpr ⟨z, rfl⟩
    have hh := congrArg (Coinvariants.map ρ τ q) hy
    simpa only [Coinvariants.map_mk, hq, map_zero] using hh.symm
  obtain ⟨a, ha⟩ := exists_ne (0 : Coinvariants τ)
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective τ a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R y
  exact ha (hzero x)

omit [Finite G] in
private theorem free_cover_coinvariants_bijective [Fintype G]
    (ρ : Representation K G V) {ι : Type*} (b : Module.Basis ι K (Coinvariants ρ))
    (u : ι → V) (hu : ∀ i, Coinvariants.mk ρ (u i) = b i) :
    Function.Bijective (Coinvariants.map _ _ (freeLift ρ u)) := by
  let σ := Representation.free K G ι
  let f := freeLift ρ u
  let c := Coinvariants.map σ ρ f
  let e := freeCoinvariantsEquiv (K := K) (G := G) ι
  have hc : c ∘ₗ e.toLinearMap = b.repr.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i a
    change c (e (Finsupp.single i a)) = b.repr.symm (Finsupp.single i a)
    rw [show Finsupp.single i a = a • Finsupp.single i (1 : K) by simp [Finsupp.smul_single],
      map_smul, map_smul, map_smul]
    congr 1
    simp [σ, c, e, f, hu]
  have heq : c = (e.symm ≪≫ₗ b.repr.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa using DFunLike.congr_fun hc y
  rw [show Coinvariants.map σ ρ f = c from rfl, heq]
  exact (e.symm ≪≫ₗ b.repr.symm).bijective

theorem free_asModule_of_injective [Fintype G]
    (ρ : Representation K G V) (hG : IsPGroup p G) (hn : Function.Injective (map ρ)) :
    Module.Free K[G] ρ.asModule := by
  classical
  let b := Module.Free.chooseBasis K (Coinvariants ρ)
  let ι := Module.Free.ChooseBasisIndex K (Coinvariants ρ)
  choose u hu using fun i : ι => Coinvariants.mk_surjective ρ (b i)
  let σ := Representation.free K G ι
  let f := freeLift ρ u
  have hcoin := free_cover_coinvariants_bijective ρ b u hu
  have hs : Function.Surjective f := surjective_of_coinvariants_surjective hG f hcoin.2
  have hi : Function.Injective f := by
    change Function.Injective f.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro x hx
    by_contra hnot
    have hx0 : x ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
    let : Nontrivial f.ker.toSubmodule :=
      nontrivial_of_ne ⟨x, hx⟩ 0 (fun h => hx0 (congrArg Subtype.val h))
    let : AddCommGroup f.ker.toSubmodule := Module.addCommMonoidToAddCommGroup K
    obtain ⟨y, hy, hfixed⟩ := exists_nonzero_fixed f.ker.toRepresentation hG
    obtain ⟨z, hz⟩ := free_norm_surjective_fixed (y : ι →₀ K[G])
      (fun g => congrArg Subtype.val (hfixed g))
    have hfz : ρ.norm (f z) = 0 := by
      rw [← intertwining_norm f, hz]
      exact y.property
    have hq := (map_injective_iff ρ).mp hn (f z) hfz
    have hzq : Coinvariants.mk σ z = 0 := by
      apply hcoin.1
      change (Coinvariants.map σ ρ f) (Coinvariants.mk σ z) =
        (Coinvariants.map σ ρ f) 0
      rw [Coinvariants.map_mk, map_zero]
      exact hq
    have hy0 := congrArg (map σ) hzq
    have hzn : σ.norm z = (y : ι →₀ K[G]) := hz
    apply hy
    apply Subtype.ext
    change (y : ι →₀ K[G]) = 0
    rw [← hzn]
    simpa only [map_mk, map_zero] using hy0
  let g := IntertwiningMap.equivLinearMapAsModule σ ρ f
  have he : Function.Bijective g := ⟨hi, hs⟩
  let e := LinearEquiv.ofBijective g he
  exact Module.Free.of_basis ((freeAsModuleBasis K G ι).map e)

theorem injective_iff_free_asModule [Fintype G]
    (ρ : Representation K G V) (hG : IsPGroup p G) :
    Function.Injective (map ρ) ↔ Module.Free K[G] ρ.asModule :=
  ⟨free_asModule_of_injective ρ hG, fun h => by
    let : Module.Free K[G] ρ.asModule := h
    exact free_asModule_injective ρ⟩

end Converse

end Fugue.CoinvariantNorm
