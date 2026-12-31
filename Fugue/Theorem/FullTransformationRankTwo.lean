/-
# FullTransformationRankTwo: replicating a local image by matrix units

Two-output maps give a local counting obstruction. Differences from the
constant-zero operator replicate this image into n - 1 independent copies.
-/

import Fugue.Theorem.FullTransformationScalarExtension
import Fugue.Theorem.LinearCyclicModule

namespace Fugue

open scoped BigOperators

/-- Split matrix units force independent copies of the local idempotent image. -/
theorem split_matrix_units_dimension_bound
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ}
    (E Z : Module.End K V) (P T : Fin k → Module.End K V) (w : V)
    (hE : E * E = E)
    (hPT : ∀ i j, P i * T j = if i = j then E else 0)
    (hZT : ∀ i, Z * T i = 0) (hZw : Z w = w) (hw : w ≠ 0) :
    k * Module.finrank K (LinearMap.range E) + 1 ≤ Module.finrank K V := by
  classical
  let F : ((Fin k → LinearMap.range E) × K) →ₗ[K] V := {
    toFun := fun x => (∑ i, T i (x.1 i)) + x.2 • w
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,
        map_add, Finset.sum_add_distrib, add_smul]
      abel
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul,
        map_smul, Finset.smul_sum, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply] }
  have hEx (x : LinearMap.range E) : E (x : V) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun f : Module.End K V => f y) hE
  have hF : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, c⟩ hc
    change (∑ i, T i (x i)) + c • w = 0 at hc
    have hZ := congrArg Z hc
    simp only [map_add, map_sum, map_smul, map_zero, hZw] at hZ
    have hzt (i : Fin k) : Z (T i (x i)) = 0 := by
      exact congrArg (fun f : Module.End K V => f (x i)) (hZT i)
    simp only [hzt, Finset.sum_const_zero, zero_add] at hZ
    have hc0 : c = 0 := (smul_eq_zero.mp hZ).resolve_right hw
    have hx0 : x = 0 := by
      funext j
      apply Subtype.ext
      have hp := congrArg (P j) hc
      have hpt (i : Fin k) : P j (T i (x i)) = if j = i then (x i : V) else 0 := by
        have he := congrArg (fun f : Module.End K V => f (x i)) (hPT j i)
        by_cases hji : j = i <;> simpa [hji, hEx] using he
      simp only [map_sum, map_zero, hc0, zero_smul, add_zero, hpt] at hp
      simpa [eq_comm] using hp
    exact Prod.ext hx0 hc0
  have h := F.finrank_le_finrank_of_injective hF
  simpa [Module.finrank_prod, Module.finrank_pi_fintype] using h

private noncomputable def matrixModuleAction
    {M K : Type*} [Monoid M] [Field K] {D : ℕ} (R : LinearCyclicRep M K D) :
    M →* Module.End K (Fin D → K) where
  toFun := fun g => (R.rep.toFun g).mulVecLin
  map_one' := by
    change (R.rep.toFun 1).mulVecLin = 1
    rw [R.rep.map_one, Matrix.mulVecLin_one]
    rfl
  map_mul' := by
    intro g h
    change (R.rep.toFun (g * h)).mulVecLin =
      (R.rep.toFun g).mulVecLin.comp (R.rep.toFun h).mulVecLin
    rw [R.rep.map_mul, Matrix.mulVecLin_mul]

private def nonzeroPoint {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

private lemma nonzeroPoint_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (nonzeroPoint hn) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [nonzeroPoint] at hv
  omega

/-- Every representation contains n - 1 independent copies of a two-output image.
The local image must itself contain all 2^n binary-map orbit states. -/
theorem full_transformation_rank_two_capacity_bound
    {K : Type*} [Field K] [Fintype K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) :
    ∃ d : ℕ, 2 ^ n ≤ Fintype.card K ^ d ∧ (n - 1) * d + 1 ≤ D := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let z : Function.End (Fin n) := transformationConstant a
  let e : Function.End (Fin n) := fun x => if x = b then b else a
  let p : Fin (n - 1) → Function.End (Fin n) :=
    fun i x => if x = nonzeroPoint hn i then b else a
  let t : Fin (n - 1) → Function.End (Fin n) :=
    fun i x => if x = b then nonzeroPoint hn i else a
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv
  have hia (i : Fin (n - 1)) : nonzeroPoint hn i ≠ a := by
    intro h
    have hv := congrArg Fin.val h
    simp only [nonzeroPoint, a] at hv
    omega
  have hpt (i j : Fin (n - 1)) : p i * t j = if i = j then e else z := by
    funext x
    change (if (if x = b then nonzeroPoint hn j else a) = nonzeroPoint hn i
      then b else a) = (if i = j then e else z) x
    by_cases hx : x = b <;> by_cases hij : i = j
    · subst j; simp [hx, e]
    · have hji : nonzeroPoint hn j ≠ nonzeroPoint hn i := by
        intro he
        exact hij ((nonzeroPoint_injective hn he).symm)
      simp [hx, hij, hji, z, transformationConstant]
    · subst j; simp [hx, e, Ne.symm (hia i)]
    · simp [hx, hij, z, transformationConstant, Ne.symm (hia i)]
  have hee : e * e = e := by
    funext x
    change e (e x) = e x
    by_cases hx : x = b <;> simp [e, hx, hab]
  have hez : e * z = z := by
    funext x
    change e a = a
    simp [e, hab]
  have hpz (i : Fin (n - 1)) : p i * z = z := by
    funext x
    change p i a = a
    simp [p, Ne.symm (hia i)]
  let A := matrixModuleAction R
  let Z := A z
  let E := A e - Z
  let P := fun i => A (p i) - Z
  let T := fun i => A (t i) - Z
  have hmul (f g : Function.End (Fin n)) : A f * A g = A (f * g) := (A.map_mul f g).symm
  have hz (f : Function.End (Fin n)) : z * f = z := rfl
  have hE : E * E = E := by
    dsimp [E, Z]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hee, hez, hz, hz]
    abel
  have hPT (i j : Fin (n - 1)) : P i * T j = if i = j then E else 0 := by
    dsimp [P, T, E, Z]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hpt, hpz, hz, hz]
    by_cases hij : i = j <;> simp [hij]
  have hZT (i : Fin (n - 1)) : Z * T i = 0 := by
    dsimp [Z, T]
    rw [mul_sub, hmul, hmul, hz, hz, sub_self]
  let w := A z R.v₀
  have hZw : Z w = w := by
    change (A z * A z) R.v₀ = A z R.v₀
    rw [hmul, hz]
  have hne : transformationConstant b ≠ z := by
    intro he
    exact hab (congrFun he a).symm
  have hw : w ≠ 0 := linear_cyclic_left_zero_orbit_ne_zero R z
    (transformationConstant b) rfl hne
  have hdim := split_matrix_units_dimension_bound E Z P T w hE hPT hZT hZw hw
  let U := LinearMap.range E
  let encode : (Fin n → Bool) → Function.End (Fin n) :=
    fun f i => if f i then b else a
  have hencode : Function.Injective encode := by
    intro f g h
    funext i
    have hi := congrFun h i
    cases hf : f i <;> cases hg : g i <;> simp_all [encode]
  have heh (f : Fin n → Bool) : e * encode f = encode f := by
    funext i
    change e (encode f i) = encode f i
    cases hf : f i <;> simp [e, encode, hf, hab]
  let localOrbit : (Fin n → Bool) → U := fun f =>
    ⟨A (encode f) R.v₀ - w, by
      refine ⟨A (encode f) R.v₀, ?_⟩
      change (A e - A z) (A (encode f) R.v₀) = A (encode f) R.v₀ - A z R.v₀
      simp only [LinearMap.sub_apply, ← Module.End.mul_apply, hmul, heh, hz]⟩
  have hlocal : Function.Injective localOrbit := by
    intro f g he
    apply hencode
    apply R.cyclic
    have hv := congrArg Subtype.val he
    exact sub_left_inj.mp hv
  have hcard := Fintype.card_le_of_injective localOrbit hlocal
  have hpow : 2 ^ n ≤ Fintype.card K ^ Module.finrank K U := by
    rw [Module.card_eq_pow_finrank (K := K) (V := U)] at hcard
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
  refine ⟨Module.finrank K U, hpow, ?_⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using hdim

/-- The sharp lower bound in every finite binary extension. -/
theorem full_transformation_binary_extension_dimension_lower_bound
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n D : ℕ} (hn : 2 ≤ n)
    (R : LinearCyclicRep (Function.End (Fin n)) K D) :
    (n - 1) * (n ⌈/⌉ Module.finrank (ZMod 2) K) + 1 ≤ D := by
  obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound hn R
  have hr : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
  have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa only [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [hcard, ← pow_mul] at hd
  have hnr : n ≤ Module.finrank (ZMod 2) K * d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  have hceil : n ⌈/⌉ Module.finrank (ZMod 2) K ≤ d :=
    (ceilDiv_le_iff_le_mul hr).mpr hnr
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left (n - 1) hceil) 1).trans hdim

theorem full_transformation_binary_galois_dimension_lower_bound
    {n r D : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0)
    (R : LinearCyclicRep (Function.End (Fin n)) (GaloisField 2 r) D) :
    (n - 1) * (n ⌈/⌉ r) + 1 ≤ D := by
  let : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  simpa only [GaloisField.finrank 2 hr] using
    full_transformation_binary_extension_dimension_lower_bound hn R

end Fugue
