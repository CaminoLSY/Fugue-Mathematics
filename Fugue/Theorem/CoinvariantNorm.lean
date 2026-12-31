import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Equiv
import Mathlib.Algebra.Module.Projective

/-!
# Norm injectivity on group coinvariants

The norm of a regular representation detects its augmentation. Coinvariants
and the norm both respect direct sums and equivariant retracts, so the induced
norm is injective on every projective group-algebra module.
-/

namespace Fugue.CoinvariantNorm

open Representation
open scoped MonoidAlgebra

variable {K G V W : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The group norm as a map out of the coinvariants. Its image lies in the invariants. -/
noncomputable def map (ρ : Representation K G V) : Coinvariants ρ →ₗ[K] V :=
  Coinvariants.lift ρ ρ.norm (norm_comp_self ρ)

@[simp]
theorem map_mk (ρ : Representation K G V) (x : V) :
    map ρ (Coinvariants.mk ρ x) = ρ.norm x := rfl

theorem map_injective_iff (ρ : Representation K G V) :
    Function.Injective (map ρ) ↔ ∀ x, ρ.norm x = 0 → Coinvariants.mk ρ x = 0 := by
  constructor
  · intro hinj x h
    apply hinj
    simpa only [map_mk, map_zero] using h
  · intro h x y heq
    obtain ⟨a, rfl⟩ := Coinvariants.mk_surjective ρ x
    obtain ⟨b, rfl⟩ := Coinvariants.mk_surjective ρ y
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h (a - b) (by simpa only [map_sub, sub_eq_zero, map_mk] using heq)

private noncomputable def augmentation :
    K[G] →ₗ[K] K :=
  (Finsupp.linearCombination K (fun _ : G => (1 : K))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

omit [Fintype G] in
private theorem regular_project (x : K[G]) :
    Coinvariants.mk (leftRegular K G) x =
      augmentation x • Coinvariants.mk (leftRegular K G) (MonoidAlgebra.single 1 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, add_smul, ha, hb]
  | single g r =>
    have hm := Coinvariants.mk_self_apply (leftRegular K G) g (MonoidAlgebra.single 1 r)
    rw [show augmentation (MonoidAlgebra.single g r) = r by
      simp [augmentation, MonoidAlgebra.coeff_single]]
    calc
      _ = Coinvariants.mk (leftRegular K G) (MonoidAlgebra.single 1 r) := by simpa using hm
      _ = _ := by rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

theorem leftRegular_injective :
    Function.Injective (map (leftRegular K G)) := by
  apply (map_injective_iff _).mpr
  intro x hx
  have hε : augmentation x = 0 := (leftRegular_norm_eq_zero_iff x).mp hx
  rw [regular_project, hε, zero_smul]

private theorem regular_norm_single_coeff (r : K) (g : G) :
    ((leftRegular K G).norm (MonoidAlgebra.single 1 r)).coeff g = r := by
  classical
  let c : K[G] →ₗ[K] K := (Finsupp.lapply g) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  change c ((leftRegular K G).norm (MonoidAlgebra.single 1 r)) = r
  simp only [Representation.norm, LinearMap.sum_apply, map_sum]
  simp [c, leftRegular, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem leftRegular_norm_surjective_fixed (x : K[G]) (hx : ∀ g : G, leftRegular K G g x = x) :
    ∃ y : K[G], (leftRegular K G).norm y = x := by
  refine ⟨MonoidAlgebra.single 1 (x.coeff 1), ?_⟩
  ext g
  rw [regular_norm_single_coeff]
  have h := congrArg (fun y : K[G] => y.coeff g) (hx g)
  change (ofMulAction K G G g x).coeff g = x.coeff g at h
  simpa [coeff_ofMulAction, smul_eq_mul] using h

noncomputable def regularCoinvariantsEquiv : K ≃ₗ[K] Coinvariants (leftRegular K G) :=
  LinearEquiv.ofBijective (LinearMap.id.smulRight
    (Coinvariants.mk (leftRegular K G) (MonoidAlgebra.single 1 1))) <| by
  refine ⟨?_, ?_⟩
  · intro r s h
    let q := Coinvariants.mk (leftRegular K G) (MonoidAlgebra.single 1 1)
    change r • q = s • q at h
    have hh := congrArg (fun x => (map (leftRegular K G) x).coeff 1) h
    simpa [q, regular_norm_single_coeff] using hh
  · intro q
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (leftRegular K G) q
    exact ⟨augmentation x, (regular_project x).symm⟩

@[simp]
theorem regularCoinvariantsEquiv_apply (r : K) :
    regularCoinvariantsEquiv (G := G) r =
      r • Coinvariants.mk (leftRegular K G) (MonoidAlgebra.single 1 1) := rfl

omit [Fintype G] in
private theorem finsupp_action_apply (ρ : Representation K G V) {α : Type*}
    (g : G) (x : α →₀ V) (i : α) :
    (ρ.finsupp α g x) i = ρ g (x i) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single j v => by_cases h : j = i <;> simp [h]

private theorem finsupp_norm_apply (ρ : Representation K G V) {α : Type*}
    (x : α →₀ V) (i : α) :
    (ρ.finsupp α).norm x i = ρ.norm (x i) := by
  classical
  simp only [Representation.norm, LinearMap.sum_apply, Finsupp.finsetSum_apply,
    finsupp_action_apply]

theorem finsupp_injective (ρ : Representation K G V) (α : Type*)
    (hinj : Function.Injective (map ρ)) : Function.Injective (map (ρ.finsupp α)) := by
  apply (map_injective_iff _).mpr
  intro x hx
  apply (coinvariantsFinsuppLEquiv ρ α).injective
  ext i
  have hi : ρ.norm (x i) = 0 := by
    rw [← finsupp_norm_apply, hx, Finsupp.zero_apply]
  simpa [coinvariantsToFinsupp] using (map_injective_iff ρ).mp hinj (x i) hi

theorem free_injective (α : Type*) : Function.Injective (map (Representation.free K G α)) :=
  finsupp_injective (leftRegular K G) α leftRegular_injective

theorem free_norm_surjective_fixed {α : Type*} (x : α →₀ K[G])
    (hx : ∀ g : G, Representation.free K G α g x = x) :
    ∃ y : α →₀ K[G], (Representation.free K G α).norm y = x := by
  classical
  refine ⟨x.mapRange (fun w => MonoidAlgebra.single 1 (w.coeff 1)) (by simp), ?_⟩
  ext i g
  change ((Representation.free K G α).norm _ i).coeff g = (x i).coeff g
  rw [finsupp_norm_apply, Finsupp.mapRange_apply, regular_norm_single_coeff]
  have h := congrArg (fun y : α →₀ K[G] => y i) (hx g)
  rw [finsupp_action_apply] at h
  have hh := congrArg (fun y : K[G] => y.coeff g) h
  change (ofMulAction K G G g (x i)).coeff g = (x i).coeff g at hh
  simpa [coeff_ofMulAction, smul_eq_mul] using hh

noncomputable def freeCoinvariantsEquiv (α : Type*) :
    (α →₀ K) ≃ₗ[K] Coinvariants (Representation.free K G α) :=
  Finsupp.mapRange.linearEquiv (regularCoinvariantsEquiv (G := G)) ≪≫ₗ
    (coinvariantsFinsuppLEquiv (leftRegular K G) α).symm

@[simp]
theorem freeCoinvariantsEquiv_single_one {α : Type*} (i : α) :
    freeCoinvariantsEquiv (K := K) (G := G) α (Finsupp.single i 1) =
      Coinvariants.mk (Representation.free K G α) (Finsupp.single i (MonoidAlgebra.single 1 1)) := by
  simp [freeCoinvariantsEquiv]

theorem intertwining_norm {ρ : Representation K G V} {σ : Representation K G W}
    (f : ρ.IntertwiningMap σ) (x : V) : f (ρ.norm x) = σ.norm (f x) := by
  classical
  simp only [Representation.norm, LinearMap.sum_apply, map_sum, IntertwiningMap.isIntertwining]

theorem injective_of_retract {ρ : Representation K G V} {σ : Representation K G W}
    (f : ρ.IntertwiningMap σ) (r : σ.IntertwiningMap ρ) (hr : Function.LeftInverse r f)
    (hinj : Function.Injective (map σ)) : Function.Injective (map ρ) := by
  apply (map_injective_iff _).mpr
  intro x hx
  have hn : σ.norm (f x) = 0 := by rw [← intertwining_norm f, hx, map_zero]
  have hq := (map_injective_iff _).mp hinj (f x) hn
  have hs := congrArg (Coinvariants.map σ ρ r) hq
  simpa only [map_zero, Coinvariants.map_mk, hr x] using hs

/-- In any characteristic, a projective group-algebra module has injective
norm on coinvariants. No finite generation hypothesis is needed. -/
theorem projective_injective (ρ : Representation K G V) [Module.Projective K[G] ρ.asModule] :
    Function.Injective (map ρ) := by
  let σ := Representation.free K G V
  let f : σ.IntertwiningMap ρ := freeLift ρ id
  let fe := IntertwiningMap.equivLinearMapAsModule σ ρ
  let re := IntertwiningMap.equivLinearMapAsModule ρ σ
  have hf : Function.Surjective (fe f) := by
    intro x
    let y : V := x
    refine ⟨Finsupp.single y (MonoidAlgebra.single 1 1), ?_⟩
    change freeLift ρ (id : V → V) (Finsupp.single y (MonoidAlgebra.single 1 1)) = y
    rw [freeLift_single_single]
    simp
  obtain ⟨r, hr⟩ := (fe f).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  refine injective_of_retract (re.symm r) f ?_ (free_injective V)
  intro x
  exact DFunLike.congr_fun hr x

theorem free_asModule_injective (ρ : Representation K G V) [Module.Free K[G] ρ.asModule] :
    Function.Injective (map ρ) := projective_injective ρ

end Fugue.CoinvariantNorm
