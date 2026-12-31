/-
# MonomialTernaryCapacity: the cyclic-vector obstruction over F₃

Three constant orbit states are linearly independent. In dimension three they
form a basis, forcing the natural transformation module. Every vector in that
module identifies two different monomials. One extra unit-indicator coordinate
gives a free orbit and closes the exact spectrum (2, 3, 4, ∞).
-/

import Fugue.Theorem.MonomialFeatureCapacity
import Fugue.Theorem.LinearCyclicModule

namespace Fugue

open Polynomial

/-- The fixed seven-element monoid; its defining field and state field are distinct. -/
abbrev TernaryMonoid :=
  ↥(quotientMonoid (monomialFamily (K := ZMod 3)))

noncomputable def monomialGeneratorQuotient
    {K : Type*} [Field K] (c : K) (a : ℕ) :
    ↥(quotientMonoid (monomialFamily (K := K))) :=
  ⟨(monoFc a c : EvalQuotient K),
    Submonoid.mem_map.mpr ⟨monoFc a c,
      Submonoid.subset_closure ⟨(c, a), rfl⟩, rfl⟩⟩

@[simp] theorem monomialGeneratorQuotient_eval
    {K : Type*} [Field K] (c x : K) (a : ℕ) :
    evalClass (monomialGeneratorQuotient c a).1 x = c * x ^ a := by
  change Polynomial.eval x (monomial a c) = c * x ^ a
  exact eval_monomial

@[simp] theorem monomialConstantQuotient_eval {K : Type*} [Field K] (c x : K) :
    evalClass (monomialConstantQuotient c).1 x = c := by
  change Polynomial.eval x (monomial 0 c) = c
  simp only [eval_monomial, pow_zero, mul_one]

theorem evalClass_mul {K : Type*} [CommSemiring K]
    (g h : EvalQuotient K) (x : K) :
    evalClass (g * h) x = evalClass g (evalClass h x) := by
  induction g using Quotient.ind with
  | _ a =>
    induction h using Quotient.ind with
    | _ b => exact PolyComp.eval_mul a b x

@[simp] theorem evalClass_one {K : Type*} [CommSemiring K] (x : K) :
    evalClass (1 : EvalQuotient K) x = x := by
  change Polynomial.eval x X = x
  exact eval_X

noncomputable def ternaryElement : Fin 7 → TernaryMonoid :=
  ![1, monomialGeneratorQuotient 2 1,
    monomialGeneratorQuotient 1 2, monomialGeneratorQuotient 2 2,
    monomialConstantQuotient 0, monomialConstantQuotient 1,
    monomialConstantQuotient 2]

theorem ternary_eval (i : Fin 7) (x : ZMod 3) :
    evalClass (ternaryElement i).1 x =
      (![fun x => x, fun x => 2 * x, fun x => x ^ 2, fun x => 2 * x ^ 2,
        fun _ => 0, fun _ => 1, fun _ => 2] : Fin 7 → ZMod 3 → ZMod 3) i x := by
  fin_cases i <;>
    simp [ternaryElement, monomialConstantQuotient_eval]

theorem ternary_eval_zero (i : Fin 7) :
    evalClass (ternaryElement i).1 0 = (![0, 0, 0, 0, 0, 1, 2] : Fin 7 → ZMod 3) i := by
  rw [ternary_eval]
  fin_cases i <;> decide

theorem ternary_eval_one (i : Fin 7) :
    evalClass (ternaryElement i).1 1 = (![1, 2, 1, 2, 0, 1, 2] : Fin 7 → ZMod 3) i := by
  rw [ternary_eval]
  fin_cases i <;> decide

theorem ternary_eval_two (i : Fin 7) :
    evalClass (ternaryElement i).1 2 = (![2, 1, 1, 2, 0, 1, 2] : Fin 7 → ZMod 3) i := by
  rw [ternary_eval]
  fin_cases i <;> decide

theorem ternaryElement_injective : Function.Injective ternaryElement := by
  intro i j h
  have h0 := congrArg (fun g : TernaryMonoid => evalClass g.1 0) h
  have h1 := congrArg (fun g : TernaryMonoid => evalClass g.1 1) h
  have h2 := congrArg (fun g : TernaryMonoid => evalClass g.1 2) h
  rw [ternary_eval_zero, ternary_eval_zero] at h0
  rw [ternary_eval_one, ternary_eval_one] at h1
  rw [ternary_eval_two, ternary_eval_two] at h2
  have ht : Function.Injective (fun k : Fin 7 =>
      ((![0, 0, 0, 0, 0, 1, 2] : Fin 7 → ZMod 3) k,
       (![1, 2, 1, 2, 0, 1, 2] : Fin 7 → ZMod 3) k,
       (![2, 1, 1, 2, 0, 1, 2] : Fin 7 → ZMod 3) k)) := by decide
  exact ht (Prod.ext h0 (Prod.ext h1 h2))

theorem ternaryElement_surjective : Function.Surjective ternaryElement := by
  let : Finite (EvalQuotient (ZMod 3)) := evalQuotient_finite_of_finite
  let : Fintype TernaryMonoid := Fintype.ofFinite _
  apply ((Fintype.bijective_iff_injective_and_card ternaryElement).mpr
    ⟨ternaryElement_injective, ?_⟩).surjective
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ff_monomial_quotient_monoid_card]
  norm_num [ZMod.card]

private def orbit {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : LinearCyclicRep M K D) (g : M) : Fin D → K :=
  Matrix.mulVec (R.rep.toFun g) R.v₀

private lemma orbit_mul {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : LinearCyclicRep M K D) (g h : M) :
    Matrix.mulVec (R.rep.toFun g) (orbit R h) = orbit R (g * h) := by
  simp only [orbit, Matrix.mulVec_mulVec, R.rep.map_mul]

/-- In every free ternary monomial orbit, the three constant states form an
independent family. This is stronger than the cardinality packing bound. -/
theorem ternary_constant_orbit_independent {K : Type*} [Field K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) :
    LinearIndependent K
      (fun i : Fin 3 => Matrix.mulVec
        (R.rep.toFun (monomialConstantQuotient (i : ZMod 3))) R.v₀) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  rw [Fin.sum_univ_three] at h
  change a 0 • orbit R (monomialConstantQuotient 0) +
    a 1 • orbit R (monomialConstantQuotient 1) +
    a 2 • orbit R (monomialConstantQuotient 2) = 0 at h
  have hs := congrArg (fun v => Matrix.mulVec (R.rep.toFun (ternaryElement 2)) v) h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at hs
  change a 0 • Matrix.mulVec (R.rep.toFun (ternaryElement 2))
      (orbit R (monomialConstantQuotient 0)) +
    a 1 • Matrix.mulVec (R.rep.toFun (ternaryElement 2))
      (orbit R (monomialConstantQuotient 1)) +
    a 2 • Matrix.mulVec (R.rep.toFun (ternaryElement 2))
      (orbit R (monomialConstantQuotient 2)) = 0 at hs
  simp only [orbit_mul, monomial_mul_constant_quotient,
    ternary_eval_zero, ternary_eval_one, ternary_eval_two] at hs
  change a 0 • orbit R (monomialConstantQuotient 0) +
    a 1 • orbit R (monomialConstantQuotient 1) +
    a 2 • orbit R (monomialConstantQuotient 1) = 0 at hs
  have h01 := linear_cyclic_left_zero_pair_coefficients R
    (monomialConstantQuotient 0) (monomialConstantQuotient 1)
    (monomialConstantQuotient_left_zero 0 _) (monomialConstantQuotient_left_zero 1 _)
    (monomialConstantQuotient_left_zero 0 _)
    monomialConstantQuotient_one_ne_zero (a 0) (a 1 + a 2)
    (by simpa only [orbit, add_smul, add_assoc] using hs)
  have h21 : monomialConstantQuotient (2 : ZMod 3) ≠ monomialConstantQuotient 1 := by
    intro he
    have := monomialConstantQuotient_injective he
    exact (by decide : (2 : ZMod 3) ≠ 1) this
  have h12 := linear_cyclic_left_zero_pair_coefficients R
    (monomialConstantQuotient 1) (monomialConstantQuotient 2)
    (monomialConstantQuotient_left_zero 1 _) (monomialConstantQuotient_left_zero 2 _)
    (monomialConstantQuotient_left_zero 1 _) h21 (a 1) (a 2)
    (by
      change a 1 • orbit R (monomialConstantQuotient 1) +
        a 2 • orbit R (monomialConstantQuotient 2) = 0
      rw [h01.1, zero_smul, zero_add] at h
      exact h)
  intro i
  fin_cases i
  · exact h01.1
  · exact h12.1
  · exact h12.2

theorem monomial_f3_constant_orbit_independent {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid (ZMod 3) D) :
    LinearIndependent (ZMod 3)
      (fun i : Fin 3 => Matrix.mulVec
        (R.rep.toFun (monomialConstantQuotient (i : ZMod 3))) R.v₀) :=
  ternary_constant_orbit_independent R

/-- The natural three-dimensional transformation module has no free orbit
vector over F₃. Thus the three-dimensional constant span cannot be the whole
cyclic representation. -/
theorem monomial_f3_linear_cyclic_three_absent :
    ¬ Nonempty (LinearCyclicRep TernaryMonoid (ZMod 3) 3) := by
  rintro ⟨R⟩
  let w : Fin 3 → (Fin 3 → ZMod 3) := fun i =>
    orbit R (monomialConstantQuotient (i : ZMod 3))
  have hli : LinearIndependent (ZMod 3) w := monomial_f3_constant_orbit_independent R
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    (by simp : Fintype.card (Fin 3) =
      Module.finrank (ZMod 3) (Fin 3 → ZMod 3))
  have hB : ∀ i, B i = w i := by
    intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
  let a := B.repr R.v₀ 0
  let b := B.repr R.v₀ 1
  let c := B.repr R.v₀ 2
  have hv : R.v₀ = a • orbit R (monomialConstantQuotient 0) +
      b • orbit R (monomialConstantQuotient 1) +
      c • orbit R (monomialConstantQuotient 2) := by
    have ht := (B.sum_repr R.v₀).symm
    rw [Fin.sum_univ_three, hB, hB, hB] at ht
    exact ht
  have hact (g : TernaryMonoid) : orbit R g =
      a • orbit R (monomialConstantQuotient (evalClass g.1 0)) +
      b • orbit R (monomialConstantQuotient (evalClass g.1 1)) +
      c • orbit R (monomialConstantQuotient (evalClass g.1 2)) := by
    conv_lhs => unfold orbit
    rw [hv]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, orbit_mul,
      monomial_mul_constant_quotient]
  have hstates (i : Fin 7) := hact (ternaryElement i)
  simp only [ternary_eval_zero, ternary_eval_one, ternary_eval_two] at hstates
  have h0 : orbit R (ternaryElement 0) =
      a • orbit R (monomialConstantQuotient 0) +
      b • orbit R (monomialConstantQuotient 1) +
      c • orbit R (monomialConstantQuotient 2) := hstates 0
  have h1 : orbit R (ternaryElement 1) =
      a • orbit R (monomialConstantQuotient 0) +
      b • orbit R (monomialConstantQuotient 2) +
      c • orbit R (monomialConstantQuotient 1) := hstates 1
  have h2 : orbit R (ternaryElement 2) =
      a • orbit R (monomialConstantQuotient 0) +
      b • orbit R (monomialConstantQuotient 1) +
      c • orbit R (monomialConstantQuotient 1) := hstates 2
  have h3 : orbit R (ternaryElement 3) =
      a • orbit R (monomialConstantQuotient 0) +
      b • orbit R (monomialConstantQuotient 2) +
      c • orbit R (monomialConstantQuotient 2) := hstates 3
  have hneq (i j : Fin 7) (hij : i ≠ j) :
      orbit R (ternaryElement i) ≠ orbit R (ternaryElement j) := by
    intro he
    exact hij (ternaryElement_injective (R.cyclic he))
  have hbc : b ≠ c := by
    intro he
    apply hneq 0 1 (by decide)
    rw [h0, h1, he]
    ac_rfl
  have hsum : b + c ≠ 0 := by
    intro he
    apply hneq 2 3 (by decide)
    rw [h2, h3, add_assoc, add_assoc, ← add_smul, ← add_smul, he]
    simp only [zero_smul, add_zero]
  have hzero : b = 0 ∨ c = 0 := by
    have ht : ∀ b c : ZMod 3, b ≠ c → b + c ≠ 0 → b = 0 ∨ c = 0 := by decide
    exact ht b c hbc hsum
  rcases hzero with hb | hc
  · apply hneq 0 3 (by decide)
    rw [h0, h3, hb]
    simp only [zero_smul, add_zero]
  · apply hneq 0 2 (by decide)
    rw [h0, h2, hc]
    simp only [zero_smul, add_zero]

theorem monomial_f3_linear_cyclic_dimension_at_least_four {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid (ZMod 3) D) : 4 ≤ D := by
  have hthree := monomial_linear_cyclic_dimension_at_least_three R
  by_contra h
  have he : D = 3 := by omega
  subst D
  exact monomial_f3_linear_cyclic_three_absent ⟨R⟩

private instance : Finite (EvalQuotient (ZMod 3)) := evalQuotient_finite_of_finite

private lemma unit_eval_injective (g : TernaryMonoid) (hu : IsUnit g) :
    Function.Injective (evalClass g.1) := by
  obtain ⟨h, _, hleft⟩ := isUnit_iff_exists.mp hu
  have hcancel (x : ZMod 3) : evalClass h.1 (evalClass g.1 x) = x := by
    rw [← evalClass_mul]
    change evalClass (h * g).1 x = x
    rw [hleft]
    exact evalClass_one x
  intro x y he
  have ht := congrArg (evalClass h.1) he
  rwa [hcancel, hcancel] at ht

theorem ternary_unit_indicator {K : Type*} [Semiring K] (i : Fin 7) :
    finiteUnitIndicatorHom TernaryMonoid K (ternaryElement i) =
      (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → K) i := by
  have hsquare : ternaryElement 1 * ternaryElement 1 = 1 := by
    apply Subtype.ext
    apply evalClass_injective
    funext x
    change evalClass ((ternaryElement 1).1 * (ternaryElement 1).1) x =
      evalClass (1 : EvalQuotient (ZMod 3)) x
    rw [evalClass_mul, ternary_eval, ternary_eval, evalClass_one]
    change (2 : ZMod 3) * (2 * x) = x
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  have hu1 : IsUnit (ternaryElement 1) :=
    isUnit_iff_exists.mpr ⟨ternaryElement 1, hsquare, hsquare⟩
  have hn12 (j : Fin 7)
      (he : evalClass (ternaryElement j).1 1 = evalClass (ternaryElement j).1 2) :
      ¬ IsUnit (ternaryElement j) := by
    intro hu
    exact (by decide : (1 : ZMod 3) ≠ 2) (unit_eval_injective _ hu he)
  have hn01 (j : Fin 7)
      (he : evalClass (ternaryElement j).1 0 = evalClass (ternaryElement j).1 1) :
      ¬ IsUnit (ternaryElement j) := by
    intro hu
    exact (by decide : (0 : ZMod 3) ≠ 1) (unit_eval_injective _ hu he)
  have hn2 : ¬ IsUnit (ternaryElement 2) :=
    hn12 2 (by rw [ternary_eval_one, ternary_eval_two]; rfl)
  have hn3 : ¬ IsUnit (ternaryElement 3) :=
    hn12 3 (by rw [ternary_eval_one, ternary_eval_two]; rfl)
  have hn4 : ¬ IsUnit (ternaryElement 4) :=
    hn01 4 (by rw [ternary_eval_zero, ternary_eval_one]; rfl)
  have hn5 : ¬ IsUnit (ternaryElement 5) :=
    hn01 5 (by rw [ternary_eval_zero, ternary_eval_one]; rfl)
  have hn6 : ¬ IsUnit (ternaryElement 6) :=
    hn01 6 (by rw [ternary_eval_zero, ternary_eval_one]; rfl)
  fin_cases i
  · change finiteUnitIndicatorHom TernaryMonoid K 1 = 1
    exact map_one _
  · exact finiteUnitIndicatorHom_of_unit hu1
  · exact finiteUnitIndicatorHom_of_nonunit hn2
  · exact finiteUnitIndicatorHom_of_nonunit hn3
  · exact finiteUnitIndicatorHom_of_nonunit hn4
  · exact finiteUnitIndicatorHom_of_nonunit hn5
  · exact finiteUnitIndicatorHom_of_nonunit hn6

private abbrev TernaryState := (ZMod 3 → ZMod 3) × ZMod 3

private noncomputable def ternaryAction (g : TernaryMonoid) :
    Module.End (ZMod 3) TernaryState where
  toFun := fun v =>
    (Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) v.1,
      finiteUnitIndicatorHom TernaryMonoid (ZMod 3) g * v.2)
  map_add' := by
    intro x y
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) (x.1 + y.1) =
        Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) x.1 +
          Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) y.1
      exact Matrix.mulVec_add _ _ _
    · exact mul_add _ _ _
  map_smul' := by
    intro a x
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) (a • x.1) =
        a • Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) x.1
      exact Matrix.mulVec_smul _ _ _
    · change _ * (a * x.2) = a * (_ * x.2)
      ring

private noncomputable def ternaryActionHom :
    TernaryMonoid →* Module.End (ZMod 3) TernaryState where
  toFun := ternaryAction
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass (1 : EvalQuotient (ZMod 3))))
        x.1 = x.1
      have he : evalClass (1 : EvalQuotient (ZMod 3)) = id := by funext y; simp
      rw [he, finitePushforwardMatrix_id, Matrix.one_mulVec]
    · change finiteUnitIndicatorHom TernaryMonoid (ZMod 3) 1 * x.2 = x.2
      rw [map_one, one_mul]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass (g * h).1)) x.1 =
        Matrix.mulVec (finitePushforwardMatrix (evalClass g.1))
          (Matrix.mulVec (finitePushforwardMatrix (evalClass h.1)) x.1)
      have he : evalClass (g * h).1 = evalClass g.1 ∘ evalClass h.1 := by
        funext y
        exact evalClass_mul g.1 h.1 y
      rw [he, finitePushforwardMatrix_comp, Matrix.mulVec_mulVec]
    · change finiteUnitIndicatorHom TernaryMonoid (ZMod 3) (g * h) * x.2 =
        finiteUnitIndicatorHom TernaryMonoid (ZMod 3) g *
          (finiteUnitIndicatorHom TernaryMonoid (ZMod 3) h * x.2)
      rw [map_mul, mul_assoc]

private noncomputable def ternaryStart : TernaryState :=
  (finiteBasisVector 0 + finiteBasisVector 2, 1)

private def ternarySignature (v : TernaryState) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (v.1 0, v.1 1, v.1 2, v.2)

private lemma ternary_orbit_signature (i : Fin 7) :
    ternarySignature (ternaryActionHom (ternaryElement i) ternaryStart) =
      (![ (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 0, 0), (1, 0, 1, 0),
          (2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0)] :
        Fin 7 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) i := by
  have h0 : (0 : ZMod 3) ≠ 1 := by decide
  have h1 : (0 : ZMod 3) ≠ 2 := by decide
  have h2 : (1 : ZMod 3) ≠ 2 := by decide
  have hadd : (1 : ZMod 3) + 1 = 2 := by decide
  change ternarySignature
    (Matrix.mulVec (finitePushforwardMatrix (evalClass (ternaryElement i).1))
      (finiteBasisVector 0 + finiteBasisVector 2),
      finiteUnitIndicatorHom TernaryMonoid (ZMod 3) (ternaryElement i) * 1) = _
  rw [Matrix.mulVec_add, finitePushforwardMatrix_basis, finitePushforwardMatrix_basis,
    ternary_eval_zero, ternary_eval_two, ternary_unit_indicator, mul_one]
  fin_cases i <;>
    simp [ternarySignature, finiteBasisVector, h0, h1, h2, Ne.symm h0, Ne.symm h1,
      Ne.symm h2, hadd]

private lemma ternary_action_cyclic :
    Function.Injective (fun g => ternaryActionHom g ternaryStart) := by
  intro g h he
  obtain ⟨i, rfl⟩ := ternaryElement_surjective g
  obtain ⟨j, rfl⟩ := ternaryElement_surjective h
  have hs := congrArg ternarySignature he
  change ternarySignature (ternaryActionHom (ternaryElement i) ternaryStart) =
    ternarySignature (ternaryActionHom (ternaryElement j) ternaryStart) at hs
  rw [ternary_orbit_signature, ternary_orbit_signature] at hs
  have ht : Function.Injective
      (![ (1, 0, 1, 1), (1, 1, 0, 1), (1, 1, 0, 0), (1, 0, 1, 0),
          (2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0)] :
        Fin 7 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) := by decide
  exact congrArg ternaryElement (ht hs)

/-- The natural three-point module plus the unit indicator has a free orbit. -/
theorem monomial_f3_linear_cyclic_four_exists :
    Nonempty (LinearCyclicRep TernaryMonoid (ZMod 3) 4) := by
  have hd : Module.finrank (ZMod 3) TernaryState = 4 := by
    simp [TernaryState, Module.finrank_prod, ZMod.card]
  rw [← hd]
  exact ⟨linearCyclicRepOfModule ternaryActionHom ternaryStart ternary_action_cyclic⟩

theorem monomial_f3_linear_dimension_four :
    linearCyclicDimension TernaryMonoid (ZMod 3) = 4 := by
  apply le_antisymm
  · exact minimumDimension_le_of_feasible monomial_f3_linear_cyclic_four_exists
  · apply le_minimumDimension_of_feasible_bound
    rintro d ⟨R⟩
    exact monomial_f3_linear_cyclic_dimension_at_least_four R

theorem monomial_f3_affine_dimension_three :
    affineCyclicDimension TernaryMonoid (ZMod 3) = 3 := by
  have hgap := monomial_affine_linear_dimension_gap (K := ZMod 3)
  rw [monomial_f3_linear_dimension_four] at hgap
  have hfinite : affineCyclicDimension TernaryMonoid (ZMod 3) ≠ ⊤ := by
    intro ht
    simp [ht] at hgap
  lift affineCyclicDimension TernaryMonoid (ZMod 3) to ℕ using hfinite with n hn
  have he : 4 = n + 1 := by
    apply WithTop.coe_injective
    simpa only [WithTop.coe_add, WithTop.coe_one, WithTop.coe_ofNat] using hgap
  have hn3 : n = 3 := by omega
  simp [hn3]

theorem monomial_f3_numeric_capacity_spectrum :
    setCyclicDimension TernaryMonoid (ZMod 3) = 2 ∧
    affineCyclicDimension TernaryMonoid (ZMod 3) = 3 ∧
    linearCyclicDimension TernaryMonoid (ZMod 3) = 4 ∧
    diagonalMergeDimension TernaryMonoid (ZMod 3) = ⊤ := by
  exact ⟨monomial_set_cyclic_dimension_two, monomial_f3_affine_dimension_three,
    monomial_f3_linear_dimension_four,
    monomial_diagonal_merge_dimension_top_of_card_gt_two (by norm_num [ZMod.card])⟩

end Fugue
