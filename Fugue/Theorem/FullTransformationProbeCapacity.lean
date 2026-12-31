/-
# FullTransformationProbeCapacity: the number of initial vectors as a resource

A joint local orbit occupies k copies of the same rank-two image. Normalized
prime-field weights give a matching upper bound in all finite binary fields.
-/

import Fugue.Theorem.FullTransformationBinaryExact
import Fugue.Theorem.LinearProbeRep

namespace Fugue

open scoped BigOperators

private noncomputable def matrixModuleAction
    {M K : Type*} [Monoid M] [Field K] {D k : ℕ} (R : LinearProbeRep M K D k) :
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

private theorem full_transformation_probe_local_model
    {K : Type*} [Field K] {n D k : ℕ} (hn : 2 ≤ n)
    (R : LinearProbeRep (Function.End (Fin n)) K D k) :
    ∃ U : Submodule K (Fin D → K), 0 < Module.finrank K U ∧
      (n - 1) * Module.finrank K U + 1 ≤ D ∧
      Nonempty ((Fin n → Bool) ↪ (Fin k → U)) := by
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
  have hne : transformationConstant b ≠ z := by
    intro he
    exact hab (congrFun he a).symm
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin k, A z (R.probes j) ≠ 0 := by
    by_contra! hzall
    apply hne
    apply R.separates
    funext j
    have hc := congrArg (A (transformationConstant b)) (hzall j)
    rw [← Module.End.mul_apply, hmul] at hc
    change A (transformationConstant b) (R.probes j) =
      A (transformationConstant b) 0 at hc
    rw [map_zero] at hc
    exact hc.trans (hzall j).symm
  let w := A z (R.probes j₀)
  have hZw : Z w = w := by
    change (A z * A z) (R.probes j₀) = A z (R.probes j₀)
    rw [hmul, hz]
  have hdim := split_matrix_units_dimension_bound E Z P T w hE hPT hZT hZw hj₀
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
  let localOrbit : (Fin n → Bool) → (Fin k → U) := fun f j =>
    ⟨A (encode f) (R.probes j) - A z (R.probes j), by
      refine ⟨A (encode f) (R.probes j), ?_⟩
      change (A e - A z) (A (encode f) (R.probes j)) =
        A (encode f) (R.probes j) - A z (R.probes j)
      simp only [LinearMap.sub_apply, ← Module.End.mul_apply, hmul, heh, hz]⟩
  have hlocal : Function.Injective localOrbit := by
    intro f g he
    apply hencode
    apply R.separates
    funext j
    have hv := congrArg Subtype.val (congrFun he j)
    exact sub_left_inj.mp hv
  have hE0 : E ≠ 0 := by
    intro he0
    have hez : A e = A z := sub_eq_zero.mp he0
    have hsame : e = z := R.separates (funext (fun j =>
      congrArg (fun L : Module.End K (Fin D → K) => L (R.probes j)) hez))
    have hb := congrFun hsame b
    exact hab (by simpa [e, z, transformationConstant] using hb.symm)
  obtain ⟨x, hx⟩ : ∃ x, E x ≠ 0 := by
    by_contra! hh
    apply hE0
    apply LinearMap.ext
    intro x
    exact hh x
  have hpos : 0 < Module.finrank K U :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨E x, ⟨x, rfl⟩⟩, fun h => hx (congrArg Subtype.val h)⟩
  refine ⟨U, hpos, ?_, ⟨⟨localOrbit, hlocal⟩⟩⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using hdim

theorem full_transformation_probe_dimension_at_least_n
    {K : Type*} [Field K] {n D k : ℕ} (hn : 2 ≤ n)
    (R : LinearProbeRep (Function.End (Fin n)) K D k) : n ≤ D := by
  obtain ⟨U, hpos, hdim, _⟩ := full_transformation_probe_local_model hn R
  have hmul := Nat.mul_le_mul_left (n - 1) (by omega : 1 ≤ Module.finrank K U)
  simp only [Nat.mul_one] at hmul
  omega

theorem full_transformation_faithful_matrix_dimension_at_least_n
    {K : Type*} [Field K] {n D : ℕ} (hn : 2 ≤ n)
    (R : MatrixFaithfulRep (Function.End (Fin n)) K D) : n ≤ D :=
  full_transformation_probe_dimension_at_least_n hn R.toLinearProbeRep

theorem full_transformation_probe_rank_two_capacity_bound
    {K : Type*} [Field K] [Fintype K] {n D k : ℕ} (hn : 2 ≤ n)
    (R : LinearProbeRep (Function.End (Fin n)) K D k) :
    ∃ d : ℕ, 2 ^ n ≤ Fintype.card K ^ (k * d) ∧ (n - 1) * d + 1 ≤ D := by
  classical
  obtain ⟨U, _, hdim, ⟨e⟩⟩ := full_transformation_probe_local_model hn R
  have hc := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
  rw [Module.card_eq_pow_finrank (K := K) (V := U), ← pow_mul] at hc
  refine ⟨Module.finrank K U, ?_, hdim⟩
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm] using hc

theorem full_transformation_binary_probe_dimension_lower_bound
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n D k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (R : LinearProbeRep (Function.End (Fin n)) K D k) :
    (n - 1) * (n ⌈/⌉ (Module.finrank (ZMod 2) K * k)) + 1 ≤ D := by
  obtain ⟨d, hd, hdim⟩ := full_transformation_probe_rank_two_capacity_bound hn R
  have hr : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
  have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa only [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [hcard, ← pow_mul] at hd
  have hnr : n ≤ (Module.finrank (ZMod 2) K * k) * d := by
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
    simpa only [Nat.mul_assoc] using h
  have hceil : n ⌈/⌉ (Module.finrank (ZMod 2) K * k) ≤ d :=
    (ceilDiv_le_iff_le_mul (Nat.mul_pos hr hk)).mpr hnr
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left (n - 1) hceil) 1).trans hdim

/-- A prescribed nonzero total can be achieved without losing independence. -/
theorem independent_weights_with_prescribed_total
    {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    {n : ℕ} (hn : 0 < n) (hfit : n ≤ Module.finrank R V) (a : V) (ha : a ≠ 0) :
    ∃ w : Fin n → V, LinearIndependent R w ∧ ∑ i, w i = a := by
  classical
  let B := Module.finBasis R V
  let f : Fin n → Fin (Module.finrank R V) :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hfit⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact congrArg (fun x : Fin (Module.finrank R V) => x.val) he
  let w : Fin n → V := fun i => B (f i)
  have hw : LinearIndependent R w := B.linearIndependent.comp f hf
  let b := ∑ i, w i
  have hb : b ≠ 0 := by
    intro hb0
    have hc := (Fintype.linearIndependent_iff.mp hw) (fun _ => (1 : R))
      (by simpa [b] using hb0) (⟨0, hn⟩ : Fin n)
    exact one_ne_zero hc
  let eb := LinearEquiv.toSpanNonzeroSingleton R V b hb
  let ea := LinearEquiv.toSpanNonzeroSingleton R V a ha
  let e := eb.symm.trans ea
  obtain ⟨G, hG⟩ := Submodule.exists_linearEquiv_restrict_eq e
  have hGa : G b = a := by
    have he : e (eb 1) = ea 1 := by
      change ea (eb.symm (eb 1)) = ea 1
      rw [eb.symm_apply_apply]
    calc
      G b = G (eb 1 : V) := by simp [eb]
      _ = (e (eb 1) : V) := (hG _).symm
      _ = (ea 1 : V) := congrArg Subtype.val he
      _ = a := by simp [ea]
  refine ⟨fun i => G (w i), hw.map' G.toLinearMap (LinearMap.ker_eq_bot.mpr G.injective), ?_⟩
  rw [← map_sum]
  exact hGa

private noncomputable def probeTotalWeightMap (K : Type*) [Field K] (n m : ℕ) :
    (Fin n → (Fin m → K)) →ₗ[K] (Fin m → K) where
  toFun := fun z => ∑ i, z i
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro c z; simp [Finset.smul_sum]

theorem full_transformation_binary_probe_exists
    {K : Type*} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {n m k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hfit : n ≤ (Module.finrank (ZMod 2) K * k) * m) :
    Nonempty (LinearProbeRep (Function.End (Fin n)) K ((n - 1) * m + 1) k) := by
  classical
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hfit
    omega
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin k := ⟨0, hk⟩
  let a₀ : Fin m → K := finiteBasisVector i₀
  let a : Fin k → (Fin m → K) := Pi.single j₀ a₀
  have ha₀ : a₀ ≠ 0 := by
    intro h
    have hi := congrFun h i₀
    simp [a₀, finiteBasisVector] at hi
  have ha : a ≠ 0 := by
    intro h
    have hj := congrFun h j₀
    have he : a₀ = 0 := by simpa [a] using hj
    exact ha₀ he
  have hdim : n ≤ Module.finrank (ZMod 2) (Fin k → (Fin m → K)) := by
    simpa [Module.finrank_pi_fintype, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfit
  obtain ⟨w, hw, htotal⟩ := independent_weights_with_prescribed_total
    (R := ZMod 2) (by omega : 0 < n) hdim a ha
  have hdiss : HasDistinctSubsetSums w := distinct_subset_sums_of_linearIndependent w hw
  let L : Submodule K (Fin m → K) := K ∙ a₀
  let σ := probeTotalWeightMap K n m
  let C := L.comap σ
  let A := copiedNaturalAction K n m
  have hstable (f : Function.End (Fin n)) (x : C) : A f (x : Fin n → (Fin m → K)) ∈ C := by
    change (∑ i, A f (x : Fin n → (Fin m → K)) i) ∈ L
    rw [copiedNaturalAction_total]
    exact x.property
  let ρ : Function.End (Fin n) →* Module.End K C := {
    toFun := fun f => {
      toFun := fun x => ⟨A f x, hstable f x⟩
      map_add' := by intro x y; apply Subtype.ext; exact (A f).map_add x y
      map_smul' := by intro c x; apply Subtype.ext; exact (A f).map_smul c x }
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change A 1 (x : Fin n → (Fin m → K)) = x
      rw [A.map_one]
      rfl
    map_mul' := by
      intro f g
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun B : Module.End K (Fin n → (Fin m → K)) => B x) (A.map_mul f g) }
  have hv (j : Fin k) : (fun i => w i j) ∈ C := by
    change (∑ i, w i j) ∈ L
    have hj := congrFun htotal j
    rw [Finset.sum_apply] at hj
    rw [hj]
    by_cases hj0 : j = j₀
    · simp only [a, hj0, Pi.single_eq_same]
      exact Submodule.mem_span_singleton_self a₀
    · simp [a, hj0]
  let v : Fin k → C := fun j => ⟨fun i => w i j, hv j⟩
  have hseparates : Function.Injective (fun f => fun j => ρ f (v j)) := by
    intro f g he
    apply natural_orbit_injective_of_distinct_subset_sums w hdiss
    funext l j
    have hj := congrArg (fun x : C => (x : Fin n → (Fin m → K)) l) (congrFun he j)
    change Matrix.mulVec (finitePushforwardMatrix (K := Fin m → K) (fun i => f i))
      (fun i => w i j) l = Matrix.mulVec
      (finitePushforwardMatrix (K := Fin m → K) (fun i => g i)) (fun i => w i j) l at hj
    simpa [Matrix.mulVec, dotProduct, finitePushforwardMatrix, Finset.sum_apply,
      ite_apply] using hj
  have hσ : Function.Surjective σ := by
    intro y
    refine ⟨fun i => if i = (⟨0, by omega⟩ : Fin n) then y else 0, ?_⟩
    simp [σ, probeTotalWeightMap]
  let Q := L.mkQ.comp σ
  have hQ : Function.Surjective Q := L.mkQ_surjective.comp hσ
  have hker : LinearMap.ker Q = C := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hdimQ := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, hker] at hdimQ
  have hdimL := Submodule.finrank_quotient_add_finrank L
  rw [finrank_span_singleton ha₀] at hdimL
  have hdimU : Module.finrank K (Fin n → (Fin m → K)) = n * m := by
    simp [Module.finrank_pi_fintype]
  have hdimM : Module.finrank K (Fin m → K) = m := by simp
  rw [hdimU] at hdimQ
  rw [hdimM] at hdimL
  have hdimC : Module.finrank K C = (n - 1) * m + 1 := by
    have hmul : n * m = (n - 1) * m + m := by
      have h := congrArg (fun t : ℕ => t * m) (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      simpa [Nat.add_mul] using h
    omega
  have R := linearProbeRepOfModule ρ v hseparates
  rw [hdimC] at R
  exact ⟨R⟩

theorem full_transformation_binary_probe_dimension
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    linearProbeDimension (Function.End (Fin n)) K k =
      (((n - 1) * (n ⌈/⌉ (Module.finrank (ZMod 2) K * k)) + 1 : ℕ) : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · apply full_transformation_binary_probe_exists hn hk
    exact le_smul_ceilDiv (Nat.mul_pos Module.finrank_pos hk)
  · rintro D hD ⟨R⟩
    have hb := full_transformation_binary_probe_dimension_lower_bound hn hk R
    omega

theorem full_transformation_binary_galois_probe_dimension
    {n r k : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) (hk : 0 < k) :
    linearProbeDimension (Function.End (Fin n)) (GaloisField 2 r) k =
      (((n - 1) * (n ⌈/⌉ (r * k)) + 1 : ℕ) : WithTop ℕ) := by
  let : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  simpa only [GaloisField.finrank 2 hr] using
    full_transformation_binary_probe_dimension (K := GaloisField 2 r) hn hk

theorem full_transformation_binary_probe_dimension_eq_n_iff
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    linearProbeDimension (Function.End (Fin n)) K k = (n : WithTop ℕ) ↔
      n ≤ Module.finrank (ZMod 2) K * k := by
  rw [full_transformation_binary_probe_dimension hn hk]
  have hrk : 0 < Module.finrank (ZMod 2) K * k := Nat.mul_pos Module.finrank_pos hk
  constructor
  · intro he
    have heN : (n - 1) * (n ⌈/⌉ (Module.finrank (ZMod 2) K * k)) + 1 = n :=
      WithTop.coe_injective he
    have hc : n ⌈/⌉ (Module.finrank (ZMod 2) K * k) ≤ 1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (n - 1) (by omega :
        2 ≤ n ⌈/⌉ (Module.finrank (ZMod 2) K * k))
      omega
    simpa using (ceilDiv_le_iff_le_mul hrk).mp hc
  · intro h
    have hc : n ⌈/⌉ (Module.finrank (ZMod 2) K * k) ≤ 1 :=
      (ceilDiv_le_iff_le_mul hrk).mpr (by simpa using h)
    have hceil := le_smul_ceilDiv hrk (b := n)
    have hp : 0 < n ⌈/⌉ (Module.finrank (ZMod 2) K * k) := by
      by_contra h0
      have hz : n ⌈/⌉ (Module.finrank (ZMod 2) K * k) = 0 := by omega
      rw [hz] at hceil
      simp at hceil
      omega
    have he : n ⌈/⌉ (Module.finrank (ZMod 2) K * k) = 1 := by omega
    rw [he, Nat.mul_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-- Equality of optimal dimensions; no equivalence of representation categories is claimed. -/
theorem full_transformation_binary_probe_scalar_capacity_eq
    {n r k : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) (hk : 0 < k) :
    linearProbeDimension (Function.End (Fin n)) (GaloisField 2 r) k =
      linearCyclicDimension (Function.End (Fin n)) (GaloisField 2 (r * k)) := by
  rw [full_transformation_binary_galois_probe_dimension hn hr hk,
    full_transformation_binary_galois_linear_dimension hn
      (Nat.mul_ne_zero hr (by omega : k ≠ 0))]

theorem full_transformation_faithful_matrix_dimension
    {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    matrixFaithfulDimension (Function.End (Fin n)) K = (n : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · exact ⟨fullTransformationNaturalRep K n⟩
  · rintro D hD ⟨R⟩
    have h := full_transformation_faithful_matrix_dimension_at_least_n hn R
    omega

theorem binary_probe_coordinate_bit_cost_lower_bound {n r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) :
    (n - 1) * n + r * k ≤ (r * k) * ((n - 1) * (n ⌈/⌉ (r * k)) + 1) :=
  binary_extension_coordinate_bit_cost_lower_bound (Nat.mul_pos hr hk)

theorem full_transformation_eight_binary_probe_capacities :
    linearProbeDimension (Function.End (Fin 8)) (ZMod 2) 1 = 57 ∧
      linearProbeDimension (Function.End (Fin 8)) (ZMod 2) 2 = 29 ∧
      linearProbeDimension (Function.End (Fin 8)) (ZMod 2) 4 = 15 ∧
      linearProbeDimension (Function.End (Fin 8)) (ZMod 2) 8 = 8 := by
  rw [full_transformation_binary_probe_dimension (by decide : 2 ≤ 8) (by decide : 0 < 1),
    full_transformation_binary_probe_dimension (by decide : 2 ≤ 8) (by decide : 0 < 2),
    full_transformation_binary_probe_dimension (by decide : 2 ≤ 8) (by decide : 0 < 4),
    full_transformation_binary_probe_dimension (by decide : 2 ≤ 8) (by decide : 0 < 8)]
  norm_num [Nat.ceilDiv_eq_add_pred_div]

end Fugue
