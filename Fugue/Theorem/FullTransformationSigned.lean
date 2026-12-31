/-
# FullTransformationSigned

Two-point cuts detect independent corrections indexed by unordered pairs.
This gives an extra dimension cost for the positive part of the local
involution, without assuming that the original split map is surjective.
-/

import Fugue.Theorem.FullTransformationRankTwo
import Mathlib.Data.Finset.Powerset

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 1000000

/-- Coordinate-free linear-map action associated with a matrix cyclic
representation. -/
noncomputable def linearCyclicModuleAction
    {M K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) : M →* Module.End K (Fin D → K) where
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

/-- Two independently detected families of blocks and a constant direction
give an injective map into the ambient representation. -/
theorem detected_blocks_dimension_bound
    {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U W : Submodule K V) (T : I → U →ₗ[K] V) (S : J → W →ₗ[K] V)
    (Z : Module.End K V) (P : I → Module.End K V) (Q : J → Module.End K V)
    (w : V) (c : K) (hc : c ≠ 0) (hw : w ≠ 0)
    (hZT : ∀ i x, Z (T i x) = 0) (hZS : ∀ j y, Z (S j y) = 0)
    (hZw : Z w = w)
    (hPT : ∀ i l x, P i (T l x) = if i = l then (x : V) else 0)
    (hPS : ∀ i j y, P i (S j y) = 0) (hPw : ∀ i, P i w = 0)
    (hQT : ∀ j i x, Q j (T i x) = 0)
    (hQS : ∀ j l y, Q j (S l y) = if j = l then c • (y : V) else 0)
    (hQw : ∀ j, Q j w = 0) :
    Fintype.card I * Module.finrank K U +
      Fintype.card J * Module.finrank K W + 1 ≤ Module.finrank K V := by
  classical
  let F : (((I → U) × (J → W)) × K) →ₗ[K] V := {
    toFun := fun x => (∑ i, T i (x.1.1 i)) + (∑ j, S j (x.1.2 j)) + x.2 • w
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
        Finset.sum_add_distrib, add_smul]
      abel
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
        Finset.smul_sum, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply] }
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨x, y⟩, d⟩ hv
    change (∑ i, T i (x i)) + (∑ j, S j (y j)) + d • w = 0 at hv
    have hz := congrArg Z hv
    simp only [map_add, map_sum, map_smul, map_zero, hZT, hZS,
      Finset.sum_const_zero, hZw, zero_add] at hz
    have hd : d = 0 := (smul_eq_zero.mp hz).resolve_right hw
    have hx : x = 0 := by
      funext i
      apply Subtype.ext
      have hp := congrArg (P i) hv
      simp only [map_add, map_sum, map_smul, map_zero, hPT, hPS,
        Finset.sum_const_zero, hPw, smul_zero, add_zero] at hp
      simpa [eq_comm] using hp
    have hy : y = 0 := by
      funext j
      apply Subtype.ext
      have hq := congrArg (Q j) hv
      simp only [map_add, map_sum, map_smul, map_zero, hQT, hQS,
        Finset.sum_const_zero, hQw, smul_zero, zero_add, add_zero] at hq
      have hcy : c • (y j : V) = 0 := by simpa [eq_comm] using hq
      exact (smul_eq_zero.mp hcy).resolve_left hc
    exact Prod.ext (Prod.ext hx hy) hd
  have h := F.finrank_le_finrank_of_injective hF
  simpa [Module.finrank_prod, Module.finrank_pi_fintype, add_assoc] using h

namespace TransformationCut

def zeroMap {n : ℕ} : Function.End (Fin (n + 1)) := transformationConstant 0

def localMap {n : ℕ} (o : Fin n) : Function.End (Fin (n + 1)) :=
  fun x => if x = o.succ then o.succ else 0

def flipMap {n : ℕ} (o : Fin n) : Function.End (Fin (n + 1)) :=
  fun x => if x = o.succ then 0 else o.succ

def probeMap {n : ℕ} (o i : Fin n) : Function.End (Fin (n + 1)) :=
  fun x => if x = i.succ then o.succ else 0

def transportMap {n : ℕ} (o i : Fin n) : Function.End (Fin (n + 1)) :=
  fun x => if x = o.succ then i.succ else 0

def cutMap {n : ℕ} (o : Fin n) (s : Finset (Fin n)) :
    Function.End (Fin (n + 1)) :=
  fun x => if x ∈ s.image Fin.succ then o.succ else 0

noncomputable def localIdempotent
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    Module.End K V := A (localMap o) - A zeroMap

noncomputable def localFlip
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    Module.End K V := A (flipMap o) - A (transformationConstant o.succ)

noncomputable def localImage
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    Submodule K V := LinearMap.range (localIdempotent A o)

noncomputable def positiveImage
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    Submodule K V := localImage A o ⊓ LinearMap.ker (localFlip A o - LinearMap.id)

abbrev Edge (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  classical
  have h : Fintype.card (Edge n) = (Finset.univ.powersetCard 2 :
      Finset (Finset (Fin n))).card :=
    Fintype.card_of_finset' (p := {s : Finset (Fin n) | s.card = 2})
      (Finset.univ.powersetCard 2)
      (by intro s; simp [Finset.mem_powersetCard])
  exact h.trans (by simp)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem localIdempotent_idempotent
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    localIdempotent A o * localIdempotent A o = localIdempotent A o := by
  have hee : localMap o * localMap o = localMap o := by
    funext x
    change localMap o (localMap o x) = localMap o x
    by_cases hx : x = o.succ <;> simp [localMap, hx, Ne.symm (Fin.succ_ne_zero o)]
  have hez : localMap o * zeroMap = zeroMap := by
    funext x
    change localMap o 0 = 0
    simp [localMap, Ne.symm (Fin.succ_ne_zero o)]
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  have hmul (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  dsimp [localIdempotent]
  rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hee, hez, hz, hz]
  abel

theorem localIdempotent_on_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (y : V) (hy : y ∈ localImage A o) : localIdempotent A o y = y := by
  obtain ⟨v, hv⟩ := hy
  rw [← hv]
  exact congrArg (fun f : Module.End K V => f v) (localIdempotent_idempotent A o)

theorem constants_kill_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (q : Fin (n + 1)) (y : V) (hy : y ∈ localImage A o) :
    A (transformationConstant q) y = 0 := by
  obtain ⟨v, hv⟩ := hy
  rw [← hv]
  change (A (transformationConstant q) * localIdempotent A o) v = 0
  have hmul (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  have hce : transformationConstant q * localMap o = transformationConstant q := rfl
  have hcz : transformationConstant q * zeroMap = transformationConstant q := rfl
  have he : A (transformationConstant q) * localIdempotent A o = 0 := by
    unfold localIdempotent
    rw [mul_sub, hmul, hmul, hce, hcz, sub_self]
  rw [he]
  rfl

theorem localMap_on_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (y : V) (hy : y ∈ localImage A o) : A (localMap o) y = y := by
  have he := localIdempotent_on_image A o y hy
  change A (localMap o) y - A zeroMap y = y at he
  have hz : A zeroMap y = 0 := constants_kill_image A o 0 y hy
  simpa [hz] using he

theorem flipMap_on_positiveImage
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (y : V) (hy : y ∈ positiveImage A o) : A (flipMap o) y = y := by
  have he := hy.2
  change localFlip A o y - y = 0 at he
  have hf : localFlip A o y = y := sub_eq_zero.mp he
  change A (flipMap o) y - A (transformationConstant o.succ) y = y at hf
  simpa [constants_kill_image A o o.succ y hy.1] using hf

/-- The positive local eigenspace generates one additional independent block
for every unordered pair of nonzero points.  No cyclicity or saturation is
needed beyond the nonzero constant orbit vector. -/
theorem signed_dimension_bound [FiniteDimensional K V]
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hw : A zeroMap v₀ ≠ 0) (h2 : (2 : K) ≠ 0) :
    n * Module.finrank K (localImage A o) +
      n.choose 2 * Module.finrank K (positiveImage A o) + 1 ≤ Module.finrank K V := by
  classical
  let Z := A zeroMap
  let P := fun i => A (probeMap o i) - Z
  let T := fun i => A (transportMap o i) - Z
  let w := A zeroMap v₀
  let U := localImage A o
  let W := positiveImage A o
  have hmul (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  have hpt (i j : Fin n) : probeMap o i * transportMap o j =
      if i = j then localMap o else zeroMap := by
    funext x
    change probeMap o i (transportMap o j x) =
      (if i = j then localMap o else zeroMap) x
    by_cases hx : x = o.succ <;> by_cases hij : i = j <;>
      simp [probeMap, transportMap, localMap, zeroMap, transformationConstant,
        hx, hij, Fin.succ_inj, eq_comm]
  have hpz (i : Fin n) : probeMap o i * zeroMap = zeroMap := by
    funext x
    change probeMap o i 0 = 0
    simp [probeMap, Ne.symm (Fin.succ_ne_zero i)]
  have hPT (i j : Fin n) : P i * T j =
      if i = j then localIdempotent A o else 0 := by
    dsimp [P, T, Z]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hpt, hpz, hz, hz]
    by_cases hij : i = j <;> simp [hij, localIdempotent]
  have hZT (i : Fin n) : Z * T i = 0 := by
    dsimp [T, Z]
    rw [mul_sub, hmul, hmul, hz, hz, sub_self]
  have hPw (i : Fin n) : P i w = 0 := by
    change (A (probeMap o i) * A zeroMap - A zeroMap * A zeroMap) v₀ = 0
    rw [hmul, hmul, hpz, hz, sub_self]
    rfl
  have hZw : Z w = w := by
    change (A zeroMap * A zeroMap) v₀ = A zeroMap v₀
    rw [hmul, hz]
  let ends : Edge n → Fin n × Fin n := fun s =>
    ⟨Classical.choose (Finset.card_eq_two.mp s.property),
      Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp s.property))⟩
  have hends (s : Edge n) : (ends s).1 ≠ (ends s).2 ∧
      s.val = {(ends s).1, (ends s).2} :=
    Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp s.property))
  let g : Edge n → Function.End (Fin (n + 1)) :=
    fun s x => if x = o.succ then (ends s).2.succ else (ends s).1.succ
  let S := fun s => A (g s) - T (ends s).1 - T (ends s).2
  let Q := fun s : Edge n => (∑ i ∈ s.val, P i) - (A (cutMap o s.val) - Z)
  have hPTy (i j : Fin n) (y : U) : P i (T j y) =
      if i = j then (y : V) else 0 := by
    have he := congrArg (fun f : Module.End K V => f y) (hPT i j)
    by_cases hij : i = j <;>
      simpa [hij, localIdempotent_on_image A o (y : V) y.property] using he
  have hZT_y (i : Fin n) (y : U) : Z (T i y) = 0 :=
    congrArg (fun f : Module.End K V => f y) (hZT i)
  have hZT_w (i : Fin n) (y : W) : Z (T i y) = 0 :=
    congrArg (fun f : Module.End K V => f y) (hZT i)
  have hZg (s : Edge n) (y : W) : Z (A (g s) y) = 0 := by
    change (A zeroMap * A (g s)) y = 0
    rw [hmul, hz]
    exact constants_kill_image A o 0 (y : V) y.property.1
  have hZS (s : Edge n) (y : W) : Z (S s y) = 0 := by
    simp [S, hZg, hZT_w]
  have hPT_w (i j : Fin n) (y : W) : P i (T j y) =
      if i = j then (y : V) else 0 :=
    hPTy i j ⟨y, y.property.1⟩
  have hpg (i : Fin n) (s : Edge n) : probeMap o i * g s =
      if i = (ends s).1 then flipMap o else
        if i = (ends s).2 then localMap o else zeroMap := by
    funext x
    change probeMap o i (g s x) = _
    have hij := (hends s).1
    by_cases hi : i = (ends s).1
    · subst i
      by_cases hx : x = o.succ <;>
        simp [probeMap, g, flipMap, hx, Fin.succ_inj, hij, Ne.symm hij]
    · by_cases hj : i = (ends s).2
      · subst i
        by_cases hx : x = o.succ <;>
          simp [probeMap, g, localMap, hi, hx, Fin.succ_inj, hij, Ne.symm hij]
      · by_cases hx : x = o.succ <;>
          simp [probeMap, g, localMap, zeroMap, transformationConstant,
            hi, hj, hx, Fin.succ_inj, eq_comm]
  have hPgy (i : Fin n) (s : Edge n) (y : W) : P i (A (g s) y) =
      (if i = (ends s).1 then (y : V) else 0) +
        (if i = (ends s).2 then (y : V) else 0) := by
    change (A (probeMap o i) - A zeroMap) (A (g s) y) = _
    rw [LinearMap.sub_apply, ← Module.End.mul_apply, ← Module.End.mul_apply,
      hmul, hmul, hpg, hz]
    have hyz : A zeroMap (y : V) = 0 := constants_kill_image A o 0 y y.property.1
    have hyl : A (localMap o) (y : V) = y := localMap_on_image A o y y.property.1
    have hyf : A (flipMap o) (y : V) = y := flipMap_on_positiveImage A o y y.property
    by_cases hi : i = (ends s).1
    · subst i
      simp [hyf, hyz, (hends s).1]
    · by_cases hj : i = (ends s).2 <;>
        simp [hi, hj, hyz, hyl, Ne.symm (hends s).1]
  have hPS : ∀ i s (y : W), P i (S s y) = 0 := by
    intro i s y
    simp only [S, LinearMap.sub_apply, map_sub, hPgy, hPT_w]
    abel
  have hct (s : Edge n) (i : Fin n) : cutMap o s.val * transportMap o i =
      if i ∈ s.val then localMap o else zeroMap := by
    funext x
    change cutMap o s.val (transportMap o i x) = _
    by_cases hx : x = o.succ <;> by_cases hi : i ∈ s.val <;>
      simp [cutMap, transportMap, localMap, zeroMap, transformationConstant,
        hx, hi, Fin.succ_inj, Finset.mem_image, Ne.symm (Fin.succ_ne_zero o)]
  have hBty (s : Edge n) (i : Fin n) (y : U) :
      (A (cutMap o s.val) - Z) (T i y) = if i ∈ s.val then (y : V) else 0 := by
    have hcz : cutMap o s.val * zeroMap = zeroMap := by
      funext x
      change cutMap o s.val 0 = 0
      simp [cutMap, Finset.mem_image, eq_comm]
    have he : (A (cutMap o s.val) - Z) * T i =
        if i ∈ s.val then localIdempotent A o else 0 := by
      dsimp [T, Z]
      rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hct, hcz, hz, hz]
      by_cases hi : i ∈ s.val <;> simp [hi, localIdempotent]
    have he' := congrArg (fun f : Module.End K V => f y) he
    by_cases hi : i ∈ s.val <;>
      simpa [hi, localIdempotent_on_image A o y y.property] using he'
  have hQT : ∀ s i (y : U), Q s (T i y) = 0 := by
    intro s i y
    simp only [Q, LinearMap.sub_apply, LinearMap.sum_apply, hPTy, hBty]
    simp [eq_comm]
  have hcg (r s : Edge n) : cutMap o r.val * g s =
      if (ends s).1 ∈ r.val then
        (if (ends s).2 ∈ r.val then transformationConstant o.succ else flipMap o)
      else (if (ends s).2 ∈ r.val then localMap o else zeroMap) := by
    funext x
    change cutMap o r.val (g s x) = _
    by_cases hi : (ends s).1 ∈ r.val <;> by_cases hj : (ends s).2 ∈ r.val <;>
      by_cases hx : x = o.succ <;>
      simp [cutMap, g, flipMap, localMap, zeroMap, transformationConstant,
        hi, hj, hx, Fin.succ_inj, Finset.mem_image]
  have hBgy (r s : Edge n) (y : W) :
      (A (cutMap o r.val) - Z) (A (g s) y) =
        if (ends s).1 ∈ r.val then (if (ends s).2 ∈ r.val then 0 else (y : V))
        else (if (ends s).2 ∈ r.val then (y : V) else 0) := by
    change (A (cutMap o r.val) - A zeroMap) (A (g s) y) = _
    rw [LinearMap.sub_apply, ← Module.End.mul_apply, ← Module.End.mul_apply,
      hmul, hmul, hcg, hz]
    have hyz : A zeroMap (y : V) = 0 := constants_kill_image A o 0 y y.property.1
    have hyc : A (transformationConstant o.succ) (y : V) = 0 :=
      constants_kill_image A o o.succ y y.property.1
    have hyl : A (localMap o) (y : V) = y := localMap_on_image A o y y.property.1
    have hyf : A (flipMap o) (y : V) = y := flipMap_on_positiveImage A o y y.property
    by_cases hi : (ends s).1 ∈ r.val <;> by_cases hj : (ends s).2 ∈ r.val <;>
      simp [hi, hj, hyz, hyc, hyl, hyf]
  have hboth (r s : Edge n) :
      ((ends s).1 ∈ r.val ∧ (ends s).2 ∈ r.val) ↔ r = s := by
    constructor
    · intro h
      apply Subtype.ext
      have hsub : s.val ⊆ r.val := by
        rw [(hends s).2]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h.1
        · exact h.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [r.property, s.property])).symm
    · intro h
      subst r
      rw [(hends s).2]
      simp
  have hQS : ∀ r s (y : W), Q r (S s y) =
      if r = s then (2 : K) • (y : V) else 0 := by
    intro r s y
    have hQT_w (i : Fin n) : Q r (T i y) = 0 := hQT r i ⟨y, y.property.1⟩
    simp only [S, LinearMap.sub_apply, map_sub, hQT_w, sub_zero]
    simp only [Q, LinearMap.sub_apply, LinearMap.sum_apply, hPgy,
      Finset.sum_add_distrib, hBgy]
    have hsum_i : (∑ i ∈ r.val, if i = (ends s).1 then (y : V) else 0) =
        if (ends s).1 ∈ r.val then (y : V) else 0 := by simp
    have hsum_j : (∑ i ∈ r.val, if i = (ends s).2 then (y : V) else 0) =
        if (ends s).2 ∈ r.val then (y : V) else 0 := by simp
    rw [hsum_i, hsum_j]
    simp only [← hboth r s]
    by_cases hi : (ends s).1 ∈ r.val <;> by_cases hj : (ends s).2 ∈ r.val <;>
      simp [hi, hj, two_smul]
  have hQw : ∀ s, Q s w = 0 := by
    intro s
    have hcz : cutMap o s.val * zeroMap = zeroMap := by
      funext x
      change cutMap o s.val 0 = 0
      simp [cutMap, Finset.mem_image, eq_comm]
    have hcw : A (cutMap o s.val) w = w := by
      change (A (cutMap o s.val) * A zeroMap) v₀ = w
      rw [hmul, hcz]
    simp [Q, LinearMap.sum_apply, hPw, hcw, hZw]
  have hdim := detected_blocks_dimension_bound U W
    (fun i => (T i).comp U.subtype) (fun s => (S s).comp W.subtype)
    Z P Q w (2 : K) h2 hw hZT_y hZS hZw hPTy hPS hPw hQT hQS hQw
  simpa [edge_card, U, W] using hdim

theorem localFlip_squared
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    localFlip A o * localFlip A o = localIdempotent A o := by
  have hhh : flipMap o * flipMap o = localMap o := by
    funext x
    change flipMap o (flipMap o x) = localMap o x
    by_cases hx : x = o.succ <;> simp [flipMap, localMap, hx]
  have hhc : flipMap o * transformationConstant o.succ = zeroMap := by
    funext x
    change flipMap o o.succ = 0
    simp [flipMap]
  have hc (f : Function.End (Fin (n + 1))) :
      transformationConstant o.succ * f = transformationConstant o.succ := rfl
  have hmul (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  dsimp [localFlip, localIdempotent]
  rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hhh, hhc, hc, hc]
  abel

theorem localFlip_mem_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (y : V) : localFlip A o y ∈ localImage A o := by
  have heh : localMap o * flipMap o = flipMap o := by
    funext x
    change localMap o (flipMap o x) = flipMap o x
    by_cases hx : x = o.succ <;>
      simp [localMap, flipMap, hx, Ne.symm (Fin.succ_ne_zero o)]
  have hec : localMap o * transformationConstant o.succ =
      transformationConstant o.succ := by
    funext x
    change localMap o o.succ = o.succ
    simp [localMap]
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  have hmul (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  have he : localIdempotent A o * localFlip A o = localFlip A o := by
    dsimp [localIdempotent, localFlip]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, heh, hec, hz, hz]
    abel
  refine ⟨localFlip A o y, ?_⟩
  exact congrArg (fun f : Module.End K V => f y) he

theorem localFlip_negation_of_positiveImage_eq_bot
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (hpos : positiveImage A o = ⊥) (y : V) (hy : y ∈ localImage A o) :
    localFlip A o y = -y := by
  have hsq : localFlip A o (localFlip A o y) = y := by
    have he := congrArg (fun f : Module.End K V => f y) (localFlip_squared A o)
    exact he.trans (localIdempotent_on_image A o y hy)
  have hp : localFlip A o y + y ∈ positiveImage A o := by
    constructor
    · exact (localImage A o).add_mem (localFlip_mem_image A o y) hy
    · change localFlip A o (localFlip A o y + y) - (localFlip A o y + y) = 0
      rw [map_add, hsq]
      abel
  rw [hpos] at hp
  have he : localFlip A o y + y = 0 := hp
  exact eq_neg_of_add_eq_zero_left he

/-- Below the cost of one positive block, the local involution is forced to
be negation even when the split-coordinate map has a nonzero cokernel. -/
theorem localFlip_negation_of_dimension_lt [FiniteDimensional K V]
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hw : A zeroMap v₀ ≠ 0) (h2 : (2 : K) ≠ 0)
    (hdim : Module.finrank K V <
      n * Module.finrank K (localImage A o) + n.choose 2 + 1)
    (y : V) (hy : y ∈ localImage A o) : localFlip A o y = -y := by
  have hb := signed_dimension_bound A o v₀ hw h2
  have hp : positiveImage A o = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    by_contra hn
    have h1 : 1 ≤ Module.finrank K (positiveImage A o) := by omega
    have hm := Nat.mul_le_mul_left (n.choose 2) h1
    simp only [Nat.mul_one] at hm
    omega
  exact localFlip_negation_of_positiveImage_eq_bot A o hp y hy

/-- Negation on the local image is an identity of operators on all of `V`.
The square relation supplies the required extension off the local image. -/
theorem localFlip_eq_neg_idempotent_of_negation
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (hneg : ∀ y, y ∈ localImage A o → localFlip A o y = -y) :
    localFlip A o = -localIdempotent A o := by
  ext y
  have he := congrArg (fun f : Module.End K V => f y) (localFlip_squared A o)
  change localFlip A o (localFlip A o y) = localIdempotent A o y at he
  rw [hneg (localFlip A o y) (localFlip_mem_image A o y)] at he
  have hn := congrArg (fun z : V => -z) he
  simpa only [LinearMap.neg_apply, neg_neg] using hn

/-- Every binary map and its complement have the same constant operator sum.
This constrains the whole binary orbit but does not assert additive encoding. -/
theorem binary_complement_operator_identity
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (hneg : ∀ y, y ∈ localImage A o → localFlip A o y = -y)
    (f : Function.End (Fin (n + 1))) (hf : ∀ x, f x = 0 ∨ f x = o.succ) :
    A f + A (flipMap o * f) = A zeroMap + A (transformationConstant o.succ) := by
  have hzero : localFlip A o + localIdempotent A o = 0 := by
    rw [localFlip_eq_neg_idempotent_of_negation A o hneg]
    simp
  have hop : A (flipMap o) + A (localMap o) =
      A (transformationConstant o.succ) + A zeroMap := by
    change (A (flipMap o) - A (transformationConstant o.succ)) +
      (A (localMap o) - A zeroMap) = 0 at hzero
    calc
      A (flipMap o) + A (localMap o) =
          ((A (flipMap o) - A (transformationConstant o.succ)) +
            (A (localMap o) - A zeroMap)) +
              (A (transformationConstant o.succ) + A zeroMap) := by abel
      _ = A (transformationConstant o.succ) + A zeroMap := by rw [hzero]; simp
  have hef : localMap o * f = f := by
    funext x
    change localMap o (f x) = f x
    rcases hf x with hx | hx <;> simp [localMap, hx, Ne.symm (Fin.succ_ne_zero o)]
  have hcf : transformationConstant o.succ * f = transformationConstant o.succ := rfl
  have hzf : zeroMap * f = zeroMap := rfl
  have he := congrArg (fun q : Module.End K V => q * A f) hop
  rw [add_mul, add_mul, ← A.map_mul, ← A.map_mul, ← A.map_mul, ← A.map_mul,
    hef, hcf, hzf] at he
  simpa only [add_comm] using he

/-- All binary-map states lie in an affine translate of the local image. -/
theorem localImage_card_bound [FiniteDimensional K V] [Fintype K]
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hcyc : Function.Injective (fun g => A g v₀)) :
    2 ^ (n + 1) ≤ Fintype.card K ^ Module.finrank K (localImage A o) := by
  classical
  let _ : Fintype (localImage A o) := Fintype.ofEquiv
    (Fin (Module.finrank K (localImage A o)) → K)
    (Module.finBasis K (localImage A o)).equivFun.symm.toEquiv
  let encode : (Fin (n + 1) → Bool) → Function.End (Fin (n + 1)) :=
    fun f i => if f i then o.succ else 0
  have hencode : Function.Injective encode := by
    intro f g h
    funext i
    have hi := congrFun h i
    change (if f i then o.succ else 0) = (if g i then o.succ else 0) at hi
    cases hf : f i <;> cases hg : g i <;>
      simp [hf, hg, Fin.succ_ne_zero o, Ne.symm (Fin.succ_ne_zero o)] at hi ⊢
  have heh (f : Fin (n + 1) → Bool) : localMap o * encode f = encode f := by
    funext i
    change localMap o (encode f i) = encode f i
    cases hf : f i <;> simp [localMap, encode, hf, Ne.symm (Fin.succ_ne_zero o)]
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  have hmul (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  let orbit : (Fin (n + 1) → Bool) → localImage A o := fun f =>
    ⟨A (encode f) v₀ - A zeroMap v₀, by
      refine ⟨A (encode f) v₀, ?_⟩
      change (A (localMap o) - A zeroMap) (A (encode f) v₀) = _
      simp only [LinearMap.sub_apply, ← Module.End.mul_apply, hmul, heh, hz]⟩
  have horbit : Function.Injective orbit := by
    intro f g h
    apply hencode
    apply hcyc
    exact sub_left_inj.mp (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective orbit horbit
  rw [Module.card_eq_pow_finrank (K := K) (V := localImage A o)] at hcard
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard

private theorem cyclic_zero_ne_zero [Fintype K] {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin (n + 1))) K D) (o : Fin n) :
    linearCyclicModuleAction R zeroMap R.v₀ ≠ 0 := by
  have hne : transformationConstant o.succ ≠ (zeroMap : Function.End (Fin (n + 1))) := by
    intro h
    have he := congrFun h 0
    change o.succ = 0 at he
    exact Fin.succ_ne_zero o he
  exact linear_cyclic_left_zero_orbit_ne_zero R zeroMap
    (transformationConstant o.succ) rfl hne

end TransformationCut

/-- The rank-two counting certificate together with its positive-direction
dimension cost, for any finite field with `2 ≠ 0`. -/
theorem full_transformation_signed_capacity_bound
    {K : Type*} [Field K] [Fintype K] {n D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin (n + 1))) K D)
    (o : Fin n) (h2 : (2 : K) ≠ 0) :
    let A := linearCyclicModuleAction R
    let d := Module.finrank K (TransformationCut.localImage A o)
    let p := Module.finrank K (TransformationCut.positiveImage A o)
    2 ^ (n + 1) ≤ Fintype.card K ^ d ∧ n * d + n.choose 2 * p + 1 ≤ D := by
  dsimp only
  constructor
  · exact TransformationCut.localImage_card_bound (linearCyclicModuleAction R) o
      R.v₀ R.cyclic
  · simpa [Module.finrank_pi_fintype] using
      TransformationCut.signed_dimension_bound (linearCyclicModuleAction R) o R.v₀
        (TransformationCut.cyclic_zero_ne_zero R o) h2

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem full_transformation_five_nine_signed_dimension_bound {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) :
    let A := linearCyclicModuleAction R
    let d := Module.finrank (ZMod 5) (TransformationCut.localImage A (0 : Fin 8))
    let p := Module.finrank (ZMod 5) (TransformationCut.positiveImage A (0 : Fin 8))
    4 ≤ d ∧ 8 * d + 28 * p + 1 ≤ D := by
  obtain ⟨hc, hd⟩ := full_transformation_signed_capacity_bound R (0 : Fin 8)
    (by decide : (2 : ZMod 5) ≠ 0)
  dsimp only at hc hd ⊢
  constructor
  · by_contra hn
    have h3 : Module.finrank (ZMod 5)
        (TransformationCut.localImage (linearCyclicModuleAction R) (0 : Fin 8)) ≤ 3 := by
      omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 5) h3
    norm_num [ZMod.card] at hc hp
    omega
  · simpa [Nat.choose_two_right] using hd

/-- In particular, every `T₉/F₅` cyclic representation of dimension below
`61` has a purely negative local involution. -/
theorem full_transformation_five_nine_small_dimension_negation {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) (hD : D < 61)
    (y : Fin D → ZMod 5)
    (hy : y ∈ TransformationCut.localImage (linearCyclicModuleAction R) (0 : Fin 8)) :
    TransformationCut.localFlip (linearCyclicModuleAction R) (0 : Fin 8) y = -y := by
  obtain ⟨hd, _⟩ := full_transformation_five_nine_signed_dimension_bound R
  apply TransformationCut.localFlip_negation_of_dimension_lt
    (linearCyclicModuleAction R) (0 : Fin 8) R.v₀
    (TransformationCut.cyclic_zero_ne_zero R (0 : Fin 8)) (by decide) _ y hy
  simp only [Module.finrank_pi_fintype, Fintype.card_fin]
  norm_num [Nat.choose_two_right]
  omega

/-- All representations in the unresolved `[34,40]` interval have the same
four-dimensional, purely negative local structure. -/
theorem full_transformation_five_nine_low_dimension_structure {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) (hD : D ≤ 40) :
    Module.finrank (ZMod 5)
        (TransformationCut.localImage (linearCyclicModuleAction R) (0 : Fin 8)) = 4 ∧
      TransformationCut.positiveImage (linearCyclicModuleAction R) (0 : Fin 8) = ⊥ := by
  obtain ⟨hd, hb⟩ := full_transformation_five_nine_signed_dimension_bound R
  have he : Module.finrank (ZMod 5)
      (TransformationCut.localImage (linearCyclicModuleAction R) (0 : Fin 8)) = 4 := by
    omega
  refine ⟨he, Submodule.finrank_eq_zero.mp ?_⟩
  omega

theorem full_transformation_five_nine_binary_complement_identity {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) (hD : D < 61)
    (f : Function.End (Fin 9)) (hf : ∀ x, f x = 0 ∨ f x = (1 : Fin 9)) :
    let A := linearCyclicModuleAction R
    A f + A (TransformationCut.flipMap (0 : Fin 8) * f) =
      A TransformationCut.zeroMap + A (transformationConstant (1 : Fin 9)) := by
  exact TransformationCut.binary_complement_operator_identity (linearCyclicModuleAction R)
    (0 : Fin 8) (fun y hy => full_transformation_five_nine_small_dimension_negation R hD y hy)
    f hf

end Fugue
