/-
# FullTransformationTight

At a counting-tight rank-two certificate, the split matrix units detect
every vector.  A two-point cut then kills every positive local involution
direction, forcing the local twist to be negation.  The previously proved
eight-weight sum cover gives a forbidden collision of the two binary halves.

This excludes dimension 33 for `T₉` over `F₅` and strengthens the certified
linear interval to `[34,41]`.  The proof uses global transformation relations;
it does not assume the still-open twisted-cover conjecture for arbitrary
local subset-sum cubes.
-/

import Fugue.Theorem.FullTransformationRankTwo
import Fugue.Theorem.FiveTernaryCover

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 200000

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def tightMatrixModuleAction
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

private def tightPoint (i : Fin 8) : Fin 9 :=
  ⟨i.val + 1, by omega⟩

private lemma tightPoint_injective : Function.Injective tightPoint := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [tightPoint] at hv
  omega

/-- The counting-tight `33`-dimensional endpoint is impossible.  Split
matrix units plus a two-point cut force the local involution to be negation,
contradicting the eight-weight sum-cover theorem. -/
theorem full_transformation_five_nine_tight_impossible {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D)
    (hD : D = 33) : False := by
  classical
  let K := ZMod 5
  let a : Fin 9 := ⟨0, by omega⟩
  let b : Fin 9 := ⟨1, by omega⟩
  let z : Function.End (Fin 9) := transformationConstant a
  let e : Function.End (Fin 9) := fun x => if x = b then b else a
  let p : Fin 8 → Function.End (Fin 9) :=
    fun i x => if x = tightPoint i then b else a
  let t : Fin 8 → Function.End (Fin 9) :=
    fun i x => if x = b then tightPoint i else a
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  have hia (i : Fin 8) : tightPoint i ≠ a := by
    intro h
    have hv := congrArg Fin.val h
    simp [tightPoint, a] at hv
  have hpt (i j : Fin 8) : p i * t j = if i = j then e else z := by
    funext x
    change (if (if x = b then tightPoint j else a) = tightPoint i
      then b else a) = (if i = j then e else z) x
    by_cases hx : x = b <;> by_cases hij : i = j
    · subst j
      simp [hx, e]
    · have hji : tightPoint j ≠ tightPoint i := by
        intro heq
        exact hij ((tightPoint_injective heq).symm)
      simp [hx, hij, hji, z, transformationConstant]
    · subst j
      simp [hx, e, Ne.symm (hia i)]
    · simp [hx, hij, z, transformationConstant, Ne.symm (hia i)]
  have hee : e * e = e := by
    funext x
    change e (e x) = e x
    by_cases hx : x = b <;> simp [e, hx, hab]
  have hez : e * z = z := by
    funext x
    change e a = a
    simp [e, hab]
  have hpz (i : Fin 8) : p i * z = z := by
    funext x
    change p i a = a
    simp [p, Ne.symm (hia i)]
  let A := tightMatrixModuleAction R
  let Z := A z
  let E := A e - Z
  let P := fun i => A (p i) - Z
  let T := fun i => A (t i) - Z
  have hmul (f g : Function.End (Fin 9)) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  have hz (f : Function.End (Fin 9)) : z * f = z := rfl
  have hE : E * E = E := by
    dsimp [E, Z]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hee, hez, hz, hz]
    abel
  have hPT (i j : Fin 8) : P i * T j = if i = j then E else 0 := by
    dsimp [P, T, E, Z]
    rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hpt, hpz, hz, hz]
    by_cases hij : i = j <;> simp [hij]
  have hZT (i : Fin 8) : Z * T i = 0 := by
    dsimp [Z, T]
    rw [mul_sub, hmul, hmul, hz, hz, sub_self]
  let wa := A z R.v₀
  have hZwa : Z wa = wa := by
    change (A z * A z) R.v₀ = A z R.v₀
    rw [hmul, hz]
  have hne_b : transformationConstant b ≠ z := by
    intro heq
    exact hab (congrFun heq a).symm
  have hwa : wa ≠ 0 := linear_cyclic_left_zero_orbit_ne_zero R z
    (transformationConstant b) rfl hne_b
  let U := LinearMap.range E
  let F : ((Fin 8 → U) × K) →ₗ[K] (Fin D → K) := {
    toFun := fun x => (∑ i, T i (x.1 i)) + x.2 • wa
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,
        map_add, Finset.sum_add_distrib, add_smul]
      abel
    map_smul' := by
      intro c x
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul,
        map_smul, Finset.smul_sum, smul_add, smul_smul, smul_eq_mul,
        RingHom.id_apply] }
  have hEx (x : U) : E (x : (Fin D → K)) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun f : Module.End K (Fin D → K) => f y) hE
  have hF : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, c⟩ hc
    change (∑ i, T i (x i)) + c • wa = 0 at hc
    have hZ := congrArg Z hc
    simp only [map_add, map_sum, map_smul, map_zero, hZwa] at hZ
    have hzt (i : Fin 8) : Z (T i (x i)) = 0 := by
      exact congrArg (fun f : Module.End K (Fin D → K) => f (x i)) (hZT i)
    simp only [hzt, Finset.sum_const_zero, zero_add] at hZ
    have hc0 : c = 0 := (smul_eq_zero.mp hZ).resolve_right hwa
    have hx0 : x = 0 := by
      funext j
      apply Subtype.ext
      have hp := congrArg (P j) hc
      have hpt' (i : Fin 8) : P j (T i (x i)) =
          if j = i then (x i : (Fin D → K)) else 0 := by
        have he := congrArg (fun f : Module.End K (Fin D → K) => f (x i)) (hPT j i)
        by_cases hji : j = i <;> simpa [hji, hEx] using he
      simp only [map_sum, map_zero, hc0, zero_smul, add_zero, hpt'] at hp
      simpa [eq_comm] using hp
    exact Prod.ext hx0 hc0
  have hdim := split_matrix_units_dimension_bound E Z P T wa hE hPT hZT hZwa hwa
  have hUcard : 512 ≤ 5 ^ Module.finrank K U := by
    let encode : (Fin 9 → Bool) → Function.End (Fin 9) :=
      fun f i => if f i then b else a
    have hencode : Function.Injective encode := by
      intro f g h
      funext i
      have hi := congrFun h i
      cases hf : f i <;> cases hg : g i <;> simp_all [encode]
    have heh (f : Fin 9 → Bool) : e * encode f = encode f := by
      funext i
      change e (encode f i) = encode f i
      cases hf : f i <;> simp [e, encode, hf, hab]
    let localOrbit : (Fin 9 → Bool) → U := fun f =>
      ⟨A (encode f) R.v₀ - wa, by
        refine ⟨A (encode f) R.v₀, ?_⟩
        change (A e - A z) (A (encode f) R.v₀) =
          A (encode f) R.v₀ - A z R.v₀
        simp only [LinearMap.sub_apply, ← Module.End.mul_apply, hmul, heh, hz]⟩
    have hlocal : Function.Injective localOrbit := by
      intro f g heq
      apply hencode
      apply R.cyclic
      have hv := congrArg Subtype.val heq
      exact sub_left_inj.mp hv
    have hcard := Fintype.card_le_of_injective localOrbit hlocal
    rw [Module.card_eq_pow_finrank (K := K) (V := U)] at hcard
    simpa [K, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ZMod.card] using hcard
  have hUle : Module.finrank K U ≤ 4 := by
    have hdim' : 8 * Module.finrank K U + 1 ≤ 33 := by
      simpa [Module.finrank_pi_fintype, hD] using hdim
    omega
  have hUge : 4 ≤ Module.finrank K U := by
    by_contra h
    have hU3 : Module.finrank K U ≤ 3 := by omega
    have hp : 5 ^ Module.finrank K U ≤ 5 ^ 3 :=
      Nat.pow_le_pow_right (by decide : 0 < 5) hU3
    norm_num at hUcard hp
    omega
  have hUdim : Module.finrank K U = 4 := by omega
  have hdom : Module.finrank K ((Fin 8 → U) × K) =
      Module.finrank K (Fin D → K) := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype, hUdim, hD,
      Nat.mul_comm]
  have hFsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdom).mp hF
  obtain ⟨⟨x, c⟩, hv⟩ := hFsurj R.v₀
  let wb := A (transformationConstant b) R.v₀
  have hcbT (i : Fin 8) :
      A (transformationConstant b) (T i (x i)) = 0 := by
    have h1 : transformationConstant b * t i = transformationConstant b := rfl
    have h2 : transformationConstant b * z = transformationConstant b := rfl
    dsimp [T]
    rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, hmul, hmul, h1, h2]
    simp
  have hcbwa : A (transformationConstant b) wa = wb := by
    change (A (transformationConstant b) * A z) R.v₀ = _
    rw [hmul]
    rfl
  have hc : c = 1 := by
    have hh := congrArg (A (transformationConstant b)) hv
    have hleft : A (transformationConstant b) (F (x, c)) = c • wb := by
      dsimp [F]
      simp only [map_add, map_sum, map_smul, hcbT, Finset.sum_const_zero,
        zero_add, hcbwa]
    rw [hleft] at hh
    have hh' : c • wb = wb := by simpa [wb] using hh
    have hzero : (c - 1) • wb = 0 := by
      rw [sub_smul, hh']
      simp
    have hwb : wb ≠ 0 := linear_cyclic_left_zero_orbit_ne_zero R
      (transformationConstant b) z rfl hne_b.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hwb)
  have hFv : F (x, (1 : K)) = R.v₀ := by simpa [hc] using hv
  let h : Function.End (Fin 9) := fun q => if q = b then a else b
  let cb : Function.End (Fin 9) := transformationConstant b
  have heh_twist : e * h = h := by
    funext q
    change e (h q) = h q
    by_cases hq : q = b <;> simp [e, h, hq, hab]
  have hecb_twist : e * cb = cb := by
    funext q
    change e b = b
    simp [e]
  have hhh_twist : h * h = e := by
    funext q
    change h (h q) = e q
    by_cases hq : q = b
    · simp [h, e, hq]
    · simp [h, e, hq]
  have hcb_twist : h * cb = z := by
    funext q
    change h b = a
    simp [h]
  have hcbh_twist : cb * h = cb := by
    funext q
    change cb (h q) = cb q
    change b = b
    rfl
  have hcbcb_twist : cb * cb = cb := by
    funext q
    change cb (cb q) = cb q
    change b = b
    rfl
  let H : Module.End K (Fin D → K) := A h - A cb
  have hEH_twist : E * H = H := by
    dsimp [E, Z, H]
    simp only [sub_mul, mul_sub, hmul, heh_twist, hecb_twist, hz]
    abel
  have hH2_twist : H * H = E := by
    dsimp [H, E, Z]
    simp only [sub_mul, mul_sub, hmul, hhh_twist, hcb_twist,
      hcbh_twist, hcbcb_twist]
    abel
  have hflip (f : Fin 9 → Bool) (hf : f a = true) :
      A (fun i => if f i then b else a) (F (x, (1 : K))) =
        wb + ∑ i : Fin 8,
          if f (tightPoint i) then 0 else H (x i) := by
    let s : Function.End (Fin 9) := fun i => if f i then b else a
    have hsz : s * z = cb := by
      funext q
      change s a = b
      simp [s, hf]
    have hswa : A s wa = wb := by
      change (A s * A z) R.v₀ = _
      rw [hmul, hsz]
    have hsi (i : Fin 8) : s * t i =
        if f (tightPoint i) then cb else h := by
      funext q
      change s (if q = b then tightPoint i else a) =
        (if f (tightPoint i) then cb else h) q
      by_cases hq : q = b <;>
        by_cases hi : f (tightPoint i) = true <;>
          simp [s, cb, transformationConstant, h, hq, hi, hf]
    have hst (i : Fin 8) : A s (T i (x i)) =
        if f (tightPoint i) then 0 else H (x i) := by
      dsimp [T]
      rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply,
        hmul, hmul, hsi i, hsz]
      by_cases hi : f (tightPoint i) = true <;>
        simp only [hi, ↓reduceIte]
      · simp
      · rfl
    change A s (F (x, (1 : K))) = _
    dsimp [F]
    simp only [map_add, map_sum, hswa, hst, one_smul]
    abel
  have hstable (f : Fin 9 → Bool) (hf : f a = false) :
      A (fun i => if f i then b else a) (F (x, (1 : K))) =
        wa + ∑ i : Fin 8, if f (tightPoint i) then (x i : (Fin D → K)) else 0 := by
    let s : Function.End (Fin 9) := fun i => if f i then b else a
    have hswa : A s wa = wa := by
      change (A s * A z) R.v₀ = _
      rw [hmul]
      have hsz : s * z = z := by
        funext q
        change s a = a
        simp [s, hf]
      rw [hsz]
    have hst (i : Fin 8) : A s (T i (x i)) =
        if f (tightPoint i) then (x i : (Fin D → K)) else 0 := by
      dsimp [T]
      rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, hmul, hmul]
      have hsz : s * z = z := by
        funext q
        change s a = a
        simp [s, hf]
      have hsi : s * t i = if f (tightPoint i) then e else z := by
        funext q
        change (if f (if q = b then tightPoint i else a) then b else a) =
          (if f (tightPoint i) then e else z) q
        by_cases hq : q = b <;> by_cases hi : f (tightPoint i) <;>
          simp [e, z, transformationConstant, hq, hi, hf]
      rw [hsi]
      by_cases hi : f (tightPoint i) <;>
        simp only [hi, ↓reduceIte]
      · rw [hsz]
        simpa [E] using hEx (x i)
      · rw [hsz]
        simp
    change A s (F (x, (1 : K))) = _
    dsimp [F]
    simp only [map_add, map_sum, hswa, hst, one_smul]
    abel
  have htailBool : Function.Injective (fun u : Fin 8 → Bool =>
      ∑ i, if u i then x i else 0) := by
    intro u v huv
    let fu : Fin 9 → Bool := Fin.cons false u
    let fv : Fin 9 → Bool := Fin.cons false v
    have hfu : fu a = false := by simp [fu, a]
    have hfv : fv a = false := by simp [fv, a]
    have hfu_point (i : Fin 8) : fu (tightPoint i) = u i := by
      have ht : tightPoint i = i.succ := by
        apply Fin.ext
        simp [tightPoint]
      simp [fu, ht]
    have hfv_point (i : Fin 8) : fv (tightPoint i) = v i := by
      have ht : tightPoint i = i.succ := by
        apply Fin.ext
        simp [tightPoint]
      simp [fv, ht]
    have hu := hstable fu hfu
    have hv' := hstable fv hfv
    rw [hFv] at hu hv'
    have hsum : (∑ i : Fin 8, if fu (tightPoint i) then
        (x i : (Fin D → K)) else 0) =
        ∑ i : Fin 8, if fv (tightPoint i) then
          (x i : (Fin D → K)) else 0 := by
      have hmap := congrArg (Submodule.subtype U) huv
      have hmap' :
          (∑ i : Fin 8, if u i then (x i : (Fin D → K)) else 0) =
            ∑ i : Fin 8, if v i then (x i : (Fin D → K)) else 0 := by
        calc
          (∑ i : Fin 8, if u i then (x i : (Fin D → K)) else 0) =
              ∑ i : Fin 8, Submodule.subtype U
                (if u i then x i else 0) := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases hu : u i <;> simp [hu]
          _ = ∑ i : Fin 8, Submodule.subtype U
                (if v i then x i else 0) := hmap
          _ = (∑ i : Fin 8, if v i then (x i : (Fin D → K)) else 0) := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases hv : v i <;> simp [hv]
      simpa only [hfu_point, hfv_point] using hmap'
    rw [hsum] at hu
    have horb : A (fun i => if fu i then b else a) R.v₀ =
        A (fun i => if fv i then b else a) R.v₀ := hu.trans hv'.symm
    have hmaps : (fun i => if fu i then b else a) =
        (fun i => if fv i then b else a) := by
      apply R.cyclic
      exact horb
    funext i
    have hi := congrFun hmaps i.succ
    change (if u i then b else a) = (if v i then b else a) at hi
    cases hui : u i <;> cases hvi : v i <;>
      simp [hui, hvi, hab, Ne.symm hab] at hi ⊢
  have htail : HasDistinctSubsetSums x := by
    intro s t hst
    let fs : Fin 8 → Bool := fun i => i ∈ s
    let ft : Fin 8 → Bool := fun i => i ∈ t
    have hsum : (fun q : Fin 8 → Bool =>
        ∑ i, if q i then x i else 0) fs =
        (fun q : Fin 8 → Bool =>
          ∑ i, if q i then x i else 0) ft := by
      simpa [fs, ft, Finset.sum_filter] using hst
    have hfg := htailBool hsum
    apply Finset.ext
    intro i
    have hi := congrFun hfg i
    simpa [fs, ft] using hi
  have htailV : HasDistinctSubsetSums (fun i => (x i : (Fin D → K))) := by
    intro s t hst
    apply htail
    apply Subtype.ext
    change (Submodule.subtype U) (∑ i ∈ s, x i) =
      (Submodule.subtype U) (∑ i ∈ t, x i)
    rw [map_sum, map_sum]
    exact hst
  have hsep (u v : Fin 8 → Bool) :
      (∑ i, if u i then (x i : (Fin D → K)) else 0) ≠
        (wb - wa) + ∑ i, if v i then H (x i) else 0 := by
    intro heq
    let fu : Fin 9 → Bool := Fin.cons false u
    let fv : Fin 9 → Bool := Fin.cons true (fun i => !(v i))
    have hfu : fu a = false := by simp [fu, a]
    have hfv : fv a = true := by simp [fv, a]
    have hfu_point (i : Fin 8) : fu (tightPoint i) = u i := by
      have ht : tightPoint i = i.succ := by
        apply Fin.ext
        simp [tightPoint]
      simp [fu, ht]
    have hfv_point (i : Fin 8) : fv (tightPoint i) = !(v i) := by
      have ht : tightPoint i = i.succ := by
        apply Fin.ext
        simp [tightPoint]
      simp [fv, ht]
    have hu := hstable fu hfu
    have hv' := hflip fv hfv
    rw [hFv] at hu hv'
    have husum :
        (∑ i : Fin 8, if fu (tightPoint i) then
          (x i : (Fin D → K)) else 0) =
          ∑ i : Fin 8, if u i then (x i : (Fin D → K)) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hfu_point]
    have hvsum :
        (∑ i : Fin 8, if fv (tightPoint i) then 0 else H (x i)) =
          ∑ i : Fin 8, if v i then H (x i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      cases hvi : v i <;> simp [hfv_point, hvi]
    have horb :
        A (fun i => if fu i then b else a) R.v₀ =
          A (fun i => if fv i then b else a) R.v₀ := by
      calc
        A (fun i => if fu i then b else a) R.v₀ =
            wa + ∑ i : Fin 8, if fu (tightPoint i) then
              (x i : (Fin D → K)) else 0 := hu
        _ = wa + ∑ i : Fin 8, if u i then
              (x i : (Fin D → K)) else 0 := by rw [husum]
        _ = wb + ∑ i : Fin 8, if v i then H (x i) else 0 := by
              rw [heq]
              abel
        _ = wb + ∑ i : Fin 8, if fv (tightPoint i) then
              0 else H (x i) := by rw [hvsum]
        _ = A (fun i => if fv i then b else a) R.v₀ := hv'.symm
    have hmaps :
        (fun i => if fu i then b else a) =
          (fun i => if fv i then b else a) := by
      apply R.cyclic
      exact horb
    have ha := congrFun hmaps a
    exact hab (by simpa [fu, fv, a] using ha)
  have hdelta : wb - wa ∈ U := by
    refine ⟨wb, ?_⟩
    change (A e - Z) wb = wb - wa
    change (A e * A (transformationConstant b) -
      A z * A (transformationConstant b)) R.v₀ = wb - wa
    rw [hmul, hmul, hecb_twist, hz]
    rfl
  have hHmem (y : (Fin D → K)) (hy : y ∈ U) : H y ∈ U := by
    refine ⟨H y, ?_⟩
    have hh := congrArg (fun q : Module.End K (Fin D → K) => q y) hEH_twist
    change E (H y) = H y at hh
    exact hh
  have hHinv (y : (Fin D → K)) (hy : y ∈ U) : H (H y) = y := by
    have hh := congrArg (fun q : Module.End K (Fin D → K) => q y) hH2_twist
    change H (H y) = E y at hh
    exact hh.trans (hEx ⟨y, hy⟩)
  have hHwb : H wb = wa - wb := by
    change (A h - A cb) (A (transformationConstant b) R.v₀) = wa - wb
    change (A h * A (transformationConstant b) -
      A cb * A (transformationConstant b)) R.v₀ = wa - wb
    rw [hmul, hmul, hcb_twist, hcbcb_twist]
    rfl
  have hhz_twist : h * z = transformationConstant b := by
    funext q
    change h a = b
    simp [h, a, b]
  have hcbz_twist : cb * z = cb := by
    rfl
  have hHwa : H wa = 0 := by
    change (A h - A cb) (A z R.v₀) = 0
    change (A h * A z - A cb * A z) R.v₀ = 0
    rw [hmul, hmul, hhz_twist, hcbz_twist]
    change wb - wb = 0
    simp
  have hHdelta : H (wb - wa) = -(wb - wa) := by
    rw [map_sub, hHwb, hHwa]
    abel
  let xu : Fin 8 → U := x
  have hxu : HasDistinctSubsetSums xu := by
    intro s t hst
    apply htailV
    simpa [xu] using congrArg Subtype.val hst
  let δU : U := ⟨wb - wa, hdelta⟩
  have hnoNeg : ¬ (∀ y, y ∈ U → H y = -y) := by
    intro hNeg
    apply five_dissociated_eight_negation_separation_impossible_of_finrank_four
      hUdim xu hxu δU
    intro u v heq
    apply hsep u v
    have heq' := congrArg (Submodule.subtype U) heq
    have hHv (i : Fin 8) : H (x i) = -x i := hNeg (x i) (x i).property
    change
      Submodule.subtype U (∑ i, if u i then x i else 0) =
        Submodule.subtype U (δU + ∑ i, if v i then -xu i else 0) at heq'
    simp only [map_add, map_sum] at heq'
    change
      (∑ i, ((↑(if u i then x i else 0) : U) : (Fin D → K))) =
        (↑δU : (Fin D → K)) +
          ∑ i, ((↑(if v i then -xu i else 0) : U) : (Fin D → K)) at heq'
    have hsum_u :
        (∑ i, ((↑(if u i then x i else 0) : U) : (Fin D → K))) =
          ∑ i, if u i then (x i : (Fin D → K)) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hui : u i <;> simp [hui]
    have hsum_v :
        (∑ i, ((↑(if v i then -xu i else 0) : U) : (Fin D → K))) =
          ∑ i, if v i then -(x i : (Fin D → K)) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hvi : v i <;> simp [hvi, xu]
    rw [hsum_u, hsum_v] at heq'
    simpa [xu, δU, hHv, sub_eq_add_neg] using heq'
  have hCU (q : Fin 9) (y : Fin D → K) (hy : y ∈ U) :
      A (transformationConstant q) y = 0 := by
    obtain ⟨v, hv⟩ := hy
    rw [← hv]
    change (A (transformationConstant q) * E) v = 0
    have heq : A (transformationConstant q) * E = 0 := by
      dsimp [E, Z]
      rw [mul_sub, hmul, hmul]
      have hce : transformationConstant q * e = transformationConstant q := rfl
      have hcz : transformationConstant q * z = transformationConstant q := rfl
      rw [hce, hcz, sub_self]
    rw [heq]
    rfl
  have hdetect (v : Fin D → K) (hzv : Z v = 0)
      (hpv : ∀ i, P i v = 0) : v = 0 := by
    obtain ⟨⟨ys, d⟩, hv'⟩ := hFsurj v
    have hz' := congrArg Z hv'
    have hzt' (i : Fin 8) : Z (T i (ys i)) = 0 :=
      congrArg (fun f : Module.End K (Fin D → K) => f (ys i)) (hZT i)
    change Z ((∑ i, T i (ys i)) + d • wa) = Z v at hz'
    simp only [map_add, map_sum, map_smul, hzt', Finset.sum_const_zero,
      hZwa, zero_add, hzv] at hz'
    have hd0 : d = 0 := (smul_eq_zero.mp hz').resolve_right hwa
    have hys0 : ys = 0 := by
      funext j
      apply Subtype.ext
      have hp' := congrArg (P j) hv'
      have hpty (i : Fin 8) : P j (T i (ys i)) =
          if j = i then (ys i : Fin D → K) else 0 := by
        have hh := congrArg (fun f : Module.End K (Fin D → K) => f (ys i))
          (hPT j i)
        by_cases hji : j = i <;> simpa [hji, hEx] using hh
      change P j ((∑ i, T i (ys i)) + d • wa) = P j v at hp'
      simp only [map_add, map_sum, map_smul, hd0, zero_smul, add_zero,
        hpty, hpv] at hp'
      simpa [eq_comm] using hp'
    simpa [F, hd0, hys0] using hv'.symm
  have hfixedZero (y : Fin D → K) (hy : y ∈ U) (hfix : H y = y) : y = 0 := by
    let i : Fin 8 := 0
    let j : Fin 8 := 1
    let c : Fin 9 := tightPoint i
    let d : Fin 9 := tightPoint j
    let g : Function.End (Fin 9) := fun q => if q = b then d else c
    let cut : Function.End (Fin 9) := fun q => if q = c ∨ q = d then b else a
    let Q := A cut - Z
    have hEy : E y = y := hEx ⟨y, hy⟩
    have hZy : Z y = 0 := hCU a y hy
    have hAZy : (A z) y = 0 := hZy
    have hAey : A e y = y := by
      have he := hEy
      change A e y - Z y = y at he
      simpa [hZy] using he
    have hAhy : A h y = y := by
      have he := hfix
      change A h y - A cb y = y at he
      simpa [cb, hCU b y hy] using he
    have hpg (k : Fin 8) : p k * g =
        if k = i then h else if k = j then e else z := by
      funext q
      change p k (g q) = (if k = i then h else if k = j then e else z) q
      fin_cases k <;> by_cases hqb : q = (1 : Fin 9) <;>
        simp [p, g, h, e, z, transformationConstant, i, j, c, d,
          tightPoint, a, b, hqb]
    have hPgy (k : Fin 8) : P k (A g y) =
        if k = i then y else if k = j then y else 0 := by
      change (A (p k) - Z) (A g y) = _
      rw [LinearMap.sub_apply, ← Module.End.mul_apply,
        ← Module.End.mul_apply, hmul, hmul, hpg, hz]
      by_cases hki : k = i
      · subst k
        simp [i, j, hAhy, hAZy]
      · by_cases hkj : k = j
        · subst k
          simp [i, j, hAey, hAZy]
        · simp [hki, hkj, hAZy]
    have hPTy (k l : Fin 8) : P k (T l y) = if k = l then y else 0 := by
      have hh := congrArg (fun f : Module.End K (Fin D → K) => f y) (hPT k l)
      by_cases hkl : k = l <;> simpa [hkl, hEy] using hh
    let v := A g y - T i y - T j y
    have hZv : Z v = 0 := by
      have hzi : Z (T i y) = 0 :=
        congrArg (fun f : Module.End K (Fin D → K) => f y) (hZT i)
      have hzj : Z (T j y) = 0 :=
        congrArg (fun f : Module.End K (Fin D → K) => f y) (hZT j)
      have hzg : Z (A g y) = 0 := by
        change (A z * A g) y = 0
        rw [hmul, hz]
        exact hZy
      simp [v, hzg, hzi, hzj]
    have hPv (k : Fin 8) : P k v = 0 := by
      simp only [v, map_sub, hPgy, hPTy]
      by_cases hki : k = i
      · subst k
        have hij : i ≠ j := by decide
        simp [hij]
      · by_cases hkj : k = j <;> simp [hki, hkj, i, j]
    have hv0 : v = 0 := hdetect v hZv hPv
    have hcg : cut * g = cb := by
      funext q
      change cut (g q) = b
      by_cases hqb : q = (1 : Fin 9) <;>
        simp [cut, g, cb, transformationConstant, c, d, i, j, tightPoint, b, hqb]
    have hcti : cut * t i = e := by
      funext q
      change cut (t i q) = e q
      by_cases hqb : q = (1 : Fin 9) <;>
        simp [cut, t, e, hqb, c, d, i, j, tightPoint, a, b]
    have hctj : cut * t j = e := by
      funext q
      change cut (t j q) = e q
      by_cases hqb : q = (1 : Fin 9) <;>
        simp [cut, t, e, hqb, c, d, i, j, tightPoint, a, b]
    have hcz : cut * z = z := by
      funext q
      change cut a = a
      simp [cut, z, transformationConstant, c, d, i, j, tightPoint, a, b]
    have hQg : Q (A g y) = 0 := by
      change (A cut - Z) (A g y) = 0
      rw [LinearMap.sub_apply, ← Module.End.mul_apply, ← Module.End.mul_apply,
        hmul, hmul, hcg, hz]
      simp [hAZy, cb, hCU b y hy]
    have hQT (l : Fin 8) (hl : cut * t l = e) : Q (T l y) = y := by
      have hQT' : Q * T l = E := by
        dsimp [Q, T, E, Z]
        rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul, hl, hcz, hz, hz]
        abel
      have hh := congrArg (fun f : Module.End K (Fin D → K) => f y) hQT'
      simpa [hEy] using hh
    have hQv := congrArg Q hv0
    have htwo : y + y = 0 := by
      simp only [v, map_sub, map_zero, hQg, hQT i hcti, hQT j hctj] at hQv
      linear_combination -hQv
    have hsmul : (2 : K) • y = 0 := by simpa [two_smul] using htwo
    exact (smul_eq_zero.mp hsmul).resolve_left (by decide : (2 : K) ≠ 0)
  have hnegative (y : Fin D → K) (hy : y ∈ U) : H y = -y := by
    have hmem : H y + y ∈ U := U.add_mem (hHmem y hy) hy
    have hfixed : H (H y + y) = H y + y := by
      rw [map_add, hHinv y hy]
      abel
    have hz' := hfixedZero (H y + y) hmem hfixed
    exact eq_neg_of_add_eq_zero_left hz'
  exact hnoNeg hnegative

/-- All cyclic linear representations at the five-field nine-point
checkpoint have at least 34 dimensions. -/
theorem full_transformation_five_nine_dimension_lower_bound
    {D : ℕ} (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) :
    34 ≤ D := by
  by_contra h
  have hD40 : D ≤ 40 := by omega
  obtain ⟨d, hd, _, hdim⟩ :=
    full_transformation_five_nine_low_dimension_rank_two_core R hD40
  have hD33 : D = 33 := by omega
  exact full_transformation_five_nine_tight_impossible R hD33

/-- The refined interval uses the global cut obstruction at its lower
endpoint and the existing five-coordinate construction at its upper endpoint. -/
theorem full_transformation_five_nine_dimension_bounds_refined :
    (34 : WithTop ℕ) ≤
        linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) ∧
      linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D hD
    obtain ⟨R⟩ := hD
    exact_mod_cast full_transformation_five_nine_dimension_lower_bound R
  · exact full_transformation_five_nine_dimension_bounds.2

/-- The left-zero affine/linear gap transports the refined interval to
affine capacities. -/
theorem full_transformation_five_nine_affine_dimension_bounds_refined :
    (33 : WithTop ℕ) ≤
        affineCyclicDimension (Function.End (Fin 9)) (ZMod 5) ∧
      affineCyclicDimension (Function.End (Fin 9)) (ZMod 5) ≤ (40 : WithTop ℕ) := by
  obtain ⟨hlo, hhi⟩ := full_transformation_five_nine_dimension_bounds_refined
  have hgap := full_transformation_affine_linear_dimension_gap
    (K := ZMod 5) (by decide : 2 ≤ 9)
  have hone : (1 : WithTop ℕ) ≠ ⊤ := by simp
  constructor
  · apply (WithTop.add_le_add_iff_right hone).mp
    calc
      (33 : WithTop ℕ) + 1 = 34 := by norm_num
      _ ≤ affineCyclicDimension (Function.End (Fin 9)) (ZMod 5) + 1 := by
        rw [← hgap]
        exact hlo
  · apply (WithTop.add_le_add_iff_right hone).mp
    calc
      affineCyclicDimension (Function.End (Fin 9)) (ZMod 5) + 1 =
          linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) := hgap.symm
      _ ≤ 41 := hhi
      _ = (40 : WithTop ℕ) + 1 := by norm_num

end Fugue


