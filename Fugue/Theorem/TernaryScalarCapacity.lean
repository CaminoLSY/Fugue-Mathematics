/-
# TernaryScalarCapacity: coefficient fields for a fixed seven-element monoid

The monoid is defined over F₃; the state coefficients below are F₂.
Its three constant states are independent, but four dimensions still cannot
give a free orbit. Two one-dimensional flags supply the sharp fifth dimension.
-/

import Fugue.Theorem.MonomialTernaryCapacity

namespace Fugue

open scoped BigOperators

/-- Composition table, in the order `1, u, p₁, p₂, k₀, k₁, k₂`. -/
def ternaryProductIndex : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 3, 4, 5, 6], ![1, 0, 3, 2, 4, 6, 5],
    ![2, 2, 2, 2, 4, 5, 5], ![3, 3, 3, 3, 4, 6, 6],
    ![4, 4, 4, 4, 4, 4, 4], ![5, 5, 5, 5, 5, 5, 5],
    ![6, 6, 6, 6, 6, 6, 6]]

theorem ternaryElement_mul (i j : Fin 7) :
    ternaryElement i * ternaryElement j = ternaryElement (ternaryProductIndex i j) := by
  apply Subtype.ext
  apply evalClass_injective
  funext x
  change evalClass ((ternaryElement i).1 * (ternaryElement j).1) x = _
  rw [evalClass_mul, ternary_eval, ternary_eval, ternary_eval]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> decide

private noncomputable def orbit {K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) (i : Fin 7) : Fin D → K :=
  Matrix.mulVec (R.rep.toFun (ternaryElement i)) R.v₀

private lemma act_orbit {K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) (i j : Fin 7) :
    Matrix.mulVec (R.rep.toFun (ternaryElement i)) (orbit R j) =
      orbit R (ternaryProductIndex i j) := by
  simp only [orbit, Matrix.mulVec_mulVec, ← R.rep.map_mul, ternaryElement_mul]

private lemma orbit_zero {K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) : orbit R 0 = R.v₀ := by
  change Matrix.mulVec (R.rep.toFun 1) R.v₀ = R.v₀
  rw [R.rep.map_one, Matrix.one_mulVec]

private lemma orbit_injective {K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) : Function.Injective (orbit R) := by
  intro i j h
  exact ternaryElement_injective (R.cyclic h)

private noncomputable def constants {K : Type*} [Semiring K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) : Fin 3 → (Fin D → K) :=
  ![orbit R 4, orbit R 5, orbit R 6]

private lemma constants_independent {K : Type*} [Field K] {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid K D) : LinearIndependent K (constants R) := by
  convert ternary_constant_orbit_independent R using 1
  funext i
  fin_cases i <;> rfl

private lemma binary_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

private lemma binary_neg (a : ZMod 2) : -a = a := by
  have h : ∀ a : ZMod 2, -a = a := by decide
  exact h a

private lemma binary_sum_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have hb : b = -a := by linear_combination h
  exact (hb.trans (binary_neg a)).symm

/-- Over F₂ the starting vector lies outside the natural constant-state submodule. -/
theorem ternary_binary_start_not_mem_constant_span {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid (ZMod 2) D) :
    R.v₀ ∉ Submodule.span (ZMod 2) (Set.range (constants R)) := by
  intro hv
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  rw [Fin.sum_univ_three] at ha
  change a 0 • orbit R 4 + a 1 • orbit R 5 + a 2 • orbit R 6 = R.v₀ at ha
  have hact (i : Fin 7) : orbit R i =
      a 0 • orbit R (ternaryProductIndex i 4) +
      a 1 • orbit R (ternaryProductIndex i 5) +
      a 2 • orbit R (ternaryProductIndex i 6) := by
    rw [orbit, ← ha]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, act_orbit]
  rcases binary_cases (a 1) with hb | hb
  · apply (by decide : (0 : Fin 7) ≠ 3) (orbit_injective R ?_)
    rw [hact 0, hact 3]
    change a 0 • orbit R 4 + a 1 • orbit R 5 + a 2 • orbit R 6 =
      a 0 • orbit R 4 + a 1 • orbit R 6 + a 2 • orbit R 6
    simp [hb]
  · rcases binary_cases (a 2) with hc | hc
    · apply (by decide : (0 : Fin 7) ≠ 2) (orbit_injective R ?_)
      rw [hact 0, hact 2]
      change a 0 • orbit R 4 + a 1 • orbit R 5 + a 2 • orbit R 6 =
        a 0 • orbit R 4 + a 1 • orbit R 5 + a 2 • orbit R 5
      simp [hc]
    · apply (by decide : (0 : Fin 7) ≠ 1) (orbit_injective R ?_)
      rw [hact 0, hact 1, hb, hc]
      change a 0 • orbit R 4 + 1 • orbit R 5 + 1 • orbit R 6 =
        a 0 • orbit R 4 + 1 • orbit R 6 + 1 • orbit R 5
      ac_rfl

theorem ternary_binary_dimension_at_least_four {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid (ZMod 2) D) : 4 ≤ D := by
  have hli := (constants_independent R).finCons (ternary_binary_start_not_mem_constant_span R)
  simpa using hli.fintype_card_le_finrank

/-- The obstruction in dimension four is algebraic, rather than a count of states. -/
theorem ternary_binary_linear_cyclic_four_absent :
    ¬ Nonempty (LinearCyclicRep TernaryMonoid (ZMod 2) 4) := by
  classical
  rintro ⟨R⟩
  let w : Fin 3 → (Fin 4 → ZMod 2) := constants R
  have hli : LinearIndependent (ZMod 2) (Fin.cons R.v₀ w) :=
    (constants_independent R).finCons (ternary_binary_start_not_mem_constant_span R)
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    (by simp : Fintype.card (Fin 4) = Module.finrank (ZMod 2) (Fin 4 → ZMod 2))
  have hB (i : Fin 4) : B i = (Fin.cons R.v₀ w : Fin 4 → (Fin 4 → ZMod 2)) i := by
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
  have hB0 : B 0 = R.v₀ := hB 0
  have hB1 : B 1 = orbit R 4 := hB 1
  have hB2 : B 2 = orbit R 5 := hB 2
  have hB3 : B 3 = orbit R 6 := hB 3
  have hv0 : B.repr R.v₀ = Finsupp.single 0 1 := by rw [← hB0]; simp
  have hw0 : B.repr (orbit R 4) = Finsupp.single 1 1 := by rw [← hB1]; simp
  have hw1 : B.repr (orbit R 5) = Finsupp.single 2 1 := by rw [← hB2]; simp
  have hw2 : B.repr (orbit R 6) = Finsupp.single 3 1 := by rw [← hB3]; simp
  have hrepr (x : Fin 4 → ZMod 2) : x = B.repr x 0 • R.v₀ +
      (B.repr x 1 • orbit R 4 + B.repr x 2 • orbit R 5 + B.repr x 3 • orbit R 6) := by
    have ht := (B.sum_repr x).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_three] at ht
    change x = B.repr x 0 • B 0 +
      (B.repr x 1 • B 1 + B.repr x 2 • B 2 + B.repr x 3 • B 3) at ht
    rwa [hB0, hB1, hB2, hB3] at ht
  let a := B.repr (orbit R 1) 0
  let b := B.repr (orbit R 1) 1
  let c := B.repr (orbit R 1) 2
  let d := B.repr (orbit R 1) 3
  have hu : orbit R 1 = a • R.v₀ +
      (b • orbit R 4 + c • orbit R 5 + d • orbit R 6) := hrepr _
  have ha : a = 1 := by
    have ht := congrArg (fun x => Matrix.mulVec (R.rep.toFun (ternaryElement 1)) x) hu
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, act_orbit] at ht
    change orbit R 0 = a • orbit R 1 +
      (b • orbit R 4 + c • orbit R 6 + d • orbit R 5) at ht
    rw [orbit_zero, hu] at ht
    have hs : (1 : ZMod 2) = a * a := by
      simpa [hv0, hw0, hw1, hw2] using congrArg (fun x => B.repr x 0) ht
    rcases binary_cases a with ha | ha
    · rw [ha, zero_mul] at hs
      exact False.elim (one_ne_zero hs)
    · exact ha
  have hpu := congrArg (fun x => Matrix.mulVec (R.rep.toFun (ternaryElement 2)) x) hu
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, act_orbit] at hpu
  change orbit R 2 = a • orbit R 2 +
    (b • orbit R 4 + c • orbit R 5 + d • orbit R 5) at hpu
  rw [ha, one_smul] at hpu
  have hcancel : b • orbit R 4 + c • orbit R 5 + d • orbit R 5 = 0 := by
    apply add_left_cancel (a := orbit R 2)
    simpa using hpu.symm
  have hb : b = 0 := by
    simpa [hw0, hw1] using congrArg (fun x => B.repr x 1) hcancel
  have hcd : c = d := by
    apply binary_sum_zero
    simpa [hw0, hw1] using congrArg (fun x => B.repr x 2) hcancel
  have hc : c = 1 := by
    rcases binary_cases c with hc | hc
    · have he : orbit R 1 = orbit R 0 := by
        rw [hu, ha, hb, ← hcd, hc, orbit_zero]
        simp
      exact False.elim ((by decide : (1 : Fin 7) ≠ 0) (orbit_injective R he))
    · exact hc
  have hu' : orbit R 1 = R.v₀ + orbit R 5 + orbit R 6 := by
    rw [hu, ha, hb, ← hcd, hc]
    simp [add_assoc]
  let e := B.repr (orbit R 2) 0
  let f := B.repr (orbit R 2) 1
  let h := B.repr (orbit R 2) 2
  let j := B.repr (orbit R 2) 3
  have hp : orbit R 2 = e • R.v₀ +
      (f • orbit R 4 + h • orbit R 5 + j • orbit R 6) := hrepr _
  have hpp := congrArg (fun x => Matrix.mulVec (R.rep.toFun (ternaryElement 2)) x) hp
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, act_orbit] at hpp
  change orbit R 2 = e • orbit R 2 +
    (f • orbit R 4 + h • orbit R 5 + j • orbit R 5) at hpp
  rcases binary_cases e with he | he
  · have hp' : orbit R 2 = f • orbit R 4 + (h + j) • orbit R 5 := by
      simpa [he, add_smul, add_assoc] using hpp
    have hk := congrArg (fun x => Matrix.mulVec (R.rep.toFun (ternaryElement 4)) x) hp'
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, act_orbit] at hk
    change orbit R 4 = f • orbit R 4 + (h + j) • orbit R 4 at hk
    have hs : (1 : ZMod 2) = f + (h + j) := by
      simpa [hw0] using congrArg (fun x => B.repr x 1) hk
    rcases binary_cases f with hf | hf
    · have hj : h + j = 1 := by simpa [hf] using hs.symm
      have hc : orbit R 2 = orbit R 5 := by rw [hp', hf, hj]; simp
      exact (by decide : (2 : Fin 7) ≠ 5) (orbit_injective R hc)
    · have hj : h + j = 0 := by
        rw [hf] at hs
        apply add_left_cancel (a := (1 : ZMod 2))
        simpa using hs.symm
      have hc : orbit R 2 = orbit R 4 := by rw [hp', hf, hj]; simp
      exact (by decide : (2 : Fin 7) ≠ 4) (orbit_injective R hc)
  · rw [he, one_smul] at hpp
    have hcancel : f • orbit R 4 + h • orbit R 5 + j • orbit R 5 = 0 := by
      apply add_left_cancel (a := orbit R 2)
      simpa using hpp.symm
    have hf : f = 0 := by
      simpa [hw0, hw1] using congrArg (fun x => B.repr x 1) hcancel
    have hj : h = j := by
      apply binary_sum_zero
      simpa [hw0, hw1] using congrArg (fun x => B.repr x 2) hcancel
    rcases binary_cases h with hh | hh
    · have hc : orbit R 2 = orbit R 0 := by
        rw [hp, he, hf, ← hj, hh, orbit_zero]
        simp
      exact (by decide : (2 : Fin 7) ≠ 0) (orbit_injective R hc)
    · have hc : orbit R 2 = orbit R 1 := by
        rw [hp, he, hf, ← hj, hh, hu']
        simp [add_assoc]
      exact (by decide : (2 : Fin 7) ≠ 1) (orbit_injective R hc)

theorem ternary_binary_linear_cyclic_dimension_at_least_five {D : ℕ}
    (R : LinearCyclicRep TernaryMonoid (ZMod 2) D) : 5 ≤ D := by
  have hfour := ternary_binary_dimension_at_least_four R
  by_contra h
  have he : D = 4 := by omega
  subst D
  exact ternary_binary_linear_cyclic_four_absent ⟨R⟩

/-- The complement of the constant ideal is multiplicatively closed in this monoid. -/
noncomputable def ternaryNonconstantFlag {K : Type*} [Zero K] [One K]
    (g : TernaryMonoid) : K :=
  if ((Equiv.ofBijective ternaryElement
    ⟨ternaryElement_injective, ternaryElement_surjective⟩).symm g).val < 4 then 1 else 0

theorem ternaryNonconstantFlag_element {K : Type*} [Zero K] [One K] (i : Fin 7) :
    ternaryNonconstantFlag (K := K) (ternaryElement i) =
      (![1, 1, 1, 1, 0, 0, 0] : Fin 7 → K) i := by
  let e := Equiv.ofBijective ternaryElement
    ⟨ternaryElement_injective, ternaryElement_surjective⟩
  change (if (e.symm (e i)).val < 4 then 1 else 0) = _
  rw [e.symm_apply_apply]
  fin_cases i <;> rfl

noncomputable def ternaryNonconstantFlagHom (K : Type*) [Semiring K] :
    TernaryMonoid →* K where
  toFun := ternaryNonconstantFlag
  map_one' := by
    change ternaryNonconstantFlag (K := K) (ternaryElement 0) = 1
    rw [ternaryNonconstantFlag_element]
    rfl
  map_mul' := by
    intro g h
    obtain ⟨i, rfl⟩ := ternaryElement_surjective g
    obtain ⟨j, rfl⟩ := ternaryElement_surjective h
    rw [ternaryElement_mul, ternaryNonconstantFlag_element,
      ternaryNonconstantFlag_element, ternaryNonconstantFlag_element]
    fin_cases i <;> fin_cases j <;> simp [ternaryProductIndex]

private instance : Finite (EvalQuotient (ZMod 3)) :=
  evalQuotient_finite_of_finite

private abbrev FlagState (K : Type*) := (ZMod 3 → K) × K × K

private noncomputable def flagAction {K : Type*} [Field K] (g : TernaryMonoid) :
    Module.End K (FlagState K) where
  toFun := fun v =>
    (Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) v.1,
      finiteUnitIndicatorHom TernaryMonoid K g * v.2.1,
      ternaryNonconstantFlagHom K g * v.2.2)
  map_add' := by
    intro x y
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) (x.1 + y.1) =
        Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) x.1 +
          Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) y.1
      exact Matrix.mulVec_add _ _ _
    · apply Prod.ext <;> exact mul_add _ _ _
  map_smul' := by
    intro a x
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) (a • x.1) =
        a • Matrix.mulVec (finitePushforwardMatrix (evalClass g.1)) x.1
      exact Matrix.mulVec_smul _ _ _
    · apply Prod.ext
      · change _ * (a * x.2.1) = a * (_ * x.2.1)
        ring
      · change _ * (a * x.2.2) = a * (_ * x.2.2)
        ring

private noncomputable def flagActionHom (K : Type*) [Field K] :
    TernaryMonoid →* Module.End K (FlagState K) where
  toFun := flagAction
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change Matrix.mulVec (finitePushforwardMatrix (evalClass (1 : EvalQuotient
        (ZMod 3)))) x.1 = x.1
      have he : evalClass (1 : EvalQuotient (ZMod 3)) = id := by funext y; simp
      rw [he, finitePushforwardMatrix_id, Matrix.one_mulVec]
    · apply Prod.ext
      · change finiteUnitIndicatorHom TernaryMonoid K 1 * x.2.1 = x.2.1
        rw [map_one, one_mul]
      · change ternaryNonconstantFlagHom K 1 * x.2.2 = x.2.2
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
    · apply Prod.ext
      · change finiteUnitIndicatorHom TernaryMonoid K (g * h) * x.2.1 =
          finiteUnitIndicatorHom TernaryMonoid K g *
            (finiteUnitIndicatorHom TernaryMonoid K h * x.2.1)
        rw [map_mul, mul_assoc]
      · change ternaryNonconstantFlagHom K (g * h) * x.2.2 =
          ternaryNonconstantFlagHom K g * (ternaryNonconstantFlagHom K h * x.2.2)
        rw [map_mul, mul_assoc]

private noncomputable def flagStart (K : Type*) [Field K] : FlagState K :=
  (finiteBasisVector 1, 1, 1)

private def flagSignature {K : Type*} (v : FlagState K) : K × K × K × K × K :=
  (v.1 0, v.1 1, v.1 2, v.2.1, v.2.2)

private lemma flag_orbit_signature (K : Type*) [Field K] (i : Fin 7) :
    flagSignature (flagActionHom K (ternaryElement i) (flagStart K)) =
      (![ (0, 1, 0, 1, 1), (0, 0, 1, 1, 1), (0, 1, 0, 0, 1), (0, 0, 1, 0, 1),
          (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0)] :
        Fin 7 → K × K × K × K × K) i := by
  have h0 : (0 : ZMod 3) ≠ 1 := by decide
  have h1 : (0 : ZMod 3) ≠ 2 := by decide
  have h2 : (1 : ZMod 3) ≠ 2 := by decide
  change flagSignature
    (Matrix.mulVec (finitePushforwardMatrix (evalClass (ternaryElement i).1))
      (finiteBasisVector 1), finiteUnitIndicatorHom TernaryMonoid K (ternaryElement i) * 1,
      ternaryNonconstantFlag (K := K) (ternaryElement i) * 1) = _
  rw [finitePushforwardMatrix_basis, ternary_eval_one, ternary_unit_indicator,
    ternaryNonconstantFlag_element, mul_one, mul_one]
  fin_cases i <;>
    simp [flagSignature, finiteBasisVector, h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]

private lemma flag_action_cyclic (K : Type*) [Field K] :
    Function.Injective (fun g => flagActionHom K g (flagStart K)) := by
  intro g h he
  obtain ⟨i, rfl⟩ := ternaryElement_surjective g
  obtain ⟨j, rfl⟩ := ternaryElement_surjective h
  have hs := congrArg flagSignature he
  change flagSignature (flagActionHom K (ternaryElement i) (flagStart K)) =
    flagSignature (flagActionHom K (ternaryElement j) (flagStart K)) at hs
  rw [flag_orbit_signature, flag_orbit_signature] at hs
  have ht : Function.Injective
      (![ (0, 1, 0, 1, 1), (0, 0, 1, 1, 1), (0, 1, 0, 0, 1), (0, 0, 1, 0, 1),
          (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0)] :
        Fin 7 → K × K × K × K × K) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact congrArg ternaryElement (ht hs)

/-- The natural module and two scalar flags give a free orbit over every field. -/
theorem ternary_linear_cyclic_five_exists (K : Type*) [Field K] :
    Nonempty (LinearCyclicRep TernaryMonoid K 5) := by
  have hd : Module.finrank K (FlagState K) = 5 := by
    simp [FlagState, Module.finrank_prod, ZMod.card]
  rw [← hd]
  exact ⟨linearCyclicRepOfModule (flagActionHom K) (flagStart K) (flag_action_cyclic K)⟩

theorem ternary_binary_linear_dimension_five :
    linearCyclicDimension TernaryMonoid (ZMod 2) = 5 := by
  apply le_antisymm
  · exact minimumDimension_le_of_feasible (ternary_linear_cyclic_five_exists (ZMod 2))
  · apply le_minimumDimension_of_feasible_bound
    rintro d ⟨R⟩
    exact ternary_binary_linear_cyclic_dimension_at_least_five R

theorem ternary_binary_affine_dimension_four :
    affineCyclicDimension TernaryMonoid (ZMod 2) = 4 := by
  have hgap := left_zero_pair_affine_linear_dimension_gap (K := ZMod 2)
    (monomialConstantQuotient (0 : ZMod 3)) (monomialConstantQuotient 1)
    (monomialConstantQuotient_left_zero 0) (monomialConstantQuotient_left_zero 1 _)
    monomialConstantQuotient_one_ne_zero
  rw [ternary_binary_linear_dimension_five] at hgap
  have hfinite : affineCyclicDimension TernaryMonoid (ZMod 2) ≠ ⊤ := by
    intro ht
    simp [ht] at hgap
  lift affineCyclicDimension TernaryMonoid (ZMod 2) to ℕ using hfinite with n hn
  have he : 5 = n + 1 := by
    apply WithTop.coe_injective
    simpa only [WithTop.coe_add, WithTop.coe_one, WithTop.coe_ofNat] using hgap
  have hn4 : n = 4 := by omega
  simp [hn4]

end Fugue
