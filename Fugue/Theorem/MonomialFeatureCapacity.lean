/-
# MonomialFeatureCapacity: constant-feature bridge and boundary cases

The arithmetic character classification is a separate written proof. This file
formally transfers any proved invariant-feature lower bound to the full monomial
quotient, proves finite linear realizability, closes the F₂ linear minimum,
and proves the diagonal-merge obstruction over every larger finite field.
-/

import Fugue.Theorem.ConstantKernelCapacity
import Fugue.Theorem.ConstantOrbitFeatures
import Fugue.Theorem.RegularLinearCapacity
import Fugue.Theorem.LeftZeroAffineGap

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
theorem monomialConstantQuotient_injective :
    Function.Injective (monomialConstantQuotient (K := K)) := by
  intro c d h
  have he := congrArg
    (fun q : ↥(quotientMonoid (monomialFamily (K := K))) => evalClass q.1 0) h
  change Polynomial.eval (0 : K) (monomial 0 c) =
    Polynomial.eval (0 : K) (monomial 0 d) at he
  simpa only [eval_monomial, pow_zero, mul_one] using he

omit [Fintype K] in
theorem monomial_mul_constant_quotient
    (q : ↥(quotientMonoid (monomialFamily (K := K)))) (c : K) :
    q * monomialConstantQuotient c = monomialConstantQuotient (evalClass q.1 c) := by
  apply Subtype.ext
  exact monomial_mul_const_eval q.1 c

omit [Fintype K] in
/-- Formal transfer from a separating monomial-invariant function space to D. -/
theorem monomial_dimension_lower_bound_of_invariant_features {D n : ℕ}
    (R : LinearCyclicRep ↥(quotientMonoid (monomialFamily (K := K))) K D)
    (hlower : ∀ W : Submodule K (K → K),
      IsPullbackInvariant
        (fun q : ↥(quotientMonoid (monomialFamily (K := K))) => evalClass q.1) W →
      SeparatesPoints W → (fun _ : K => (1 : K)) ∈ W → n ≤ Module.finrank K W) :
    n ≤ D := by
  exact cyclic_dimension_lower_bound_of_invariant_features R
    monomialConstantQuotient monomialConstantQuotient_injective
    (fun q => evalClass q.1) monomial_mul_constant_quotient
    (monomialConstantQuotient 0) (monomialConstantQuotient 1)
    (monomialConstantQuotient_left_zero 0)
    (monomialConstantQuotient_left_zero 1 _)
    monomialConstantQuotient_one_ne_zero hlower

theorem monomial_linear_dimension_upper_bound :
    linearCyclicDimension ↥(quotientMonoid (monomialFamily (K := K))) K ≤
      (((Fintype.card K - 1) * Fintype.card K + 1 : ℕ) : WithTop ℕ) := by
  let : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  let : Fintype ↥(quotientMonoid (monomialFamily (K := K))) := Fintype.ofFinite _
  have h := linear_dimension_le_card ↥(quotientMonoid (monomialFamily (K := K))) K
  rwa [← Nat.card_eq_fintype_card, ff_monomial_quotient_monoid_card] at h

theorem monomial_linear_dimension_ne_top :
    linearCyclicDimension ↥(quotientMonoid (monomialFamily (K := K))) K ≠ ⊤ := by
  let : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  let : Fintype ↥(quotientMonoid (monomialFamily (K := K))) := Fintype.ofFinite _
  exact finite_monoid_linear_dimension_ne_top _ _

theorem monomial_f2_linear_dimension_three :
    linearCyclicDimension ↥(quotientMonoid (monomialFamily (K := ZMod 2))) (ZMod 2) = 3 := by
  apply le_antisymm
  · simpa [ZMod.card] using monomial_linear_dimension_upper_bound (K := ZMod 2)
  · exact monomial_linear_dimension_lower_bound_three

omit [Fintype K] in
/-- All monomial quotients have exactly one more linear than affine coordinate. -/
theorem monomial_affine_linear_dimension_gap :
    linearCyclicDimension ↥(quotientMonoid (monomialFamily (K := K))) K =
      affineCyclicDimension ↥(quotientMonoid (monomialFamily (K := K))) K + 1 :=
  left_zero_pair_affine_linear_dimension_gap
    (monomialConstantQuotient 0) (monomialConstantQuotient 1)
    (monomialConstantQuotient_left_zero 0)
    (monomialConstantQuotient_left_zero 1 _)
    monomialConstantQuotient_one_ne_zero

theorem monomial_f2_affine_dimension_two :
    affineCyclicDimension ↥(quotientMonoid (monomialFamily (K := ZMod 2))) (ZMod 2) = 2 := by
  have hgap := monomial_affine_linear_dimension_gap (K := ZMod 2)
  rw [monomial_f2_linear_dimension_three] at hgap
  rcases eq_or_ne
      (affineCyclicDimension ↥(quotientMonoid (monomialFamily (K := ZMod 2))) (ZMod 2)) ⊤
      with htop | hfinite
  · rw [htop] at hgap
    simp at hgap
  · lift affineCyclicDimension ↥(quotientMonoid (monomialFamily (K := ZMod 2))) (ZMod 2)
        to ℕ using hfinite with n hn
    have he : 3 = n + 1 := by
      apply WithTop.coe_injective
      simpa only [WithTop.coe_add, WithTop.coe_one, WithTop.coe_ofNat] using hgap
    have htwo : n = 2 := by omega
    simp [htwo]

omit [Fintype K] in
/-- Every field with a scalar different from 0 and 1 has a nonidempotent monomial. -/
theorem monomial_nonidempotent_of_scalar
    (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ q : ↥(quotientMonoid (monomialFamily (K := K))), q * q ≠ q := by
  let q : ↥(quotientMonoid (monomialFamily (K := K))) :=
    ⟨(monoFc 1 c : EvalQuotient K),
      Submonoid.mem_map.mpr ⟨monoFc 1 c,
        Submonoid.subset_closure ⟨(c, 1), rfl⟩, rfl⟩⟩
  refine ⟨q, ?_⟩
  intro h
  have he := congrArg
    (fun z : ↥(quotientMonoid (monomialFamily (K := K))) => evalClass z.1 1) h
  change Polynomial.eval (1 : K) ((monomial 1 c).comp (monomial 1 c)) =
    Polynomial.eval (1 : K) (monomial 1 c) at he
  have hcc : c * c = c := by
    simpa only [eval_comp, eval_monomial, pow_one, mul_one] using he
  have hmul : c * (c - 1) = 0 := by
    calc
      c * (c - 1) = c * c - c := by ring
      _ = 0 := by rw [hcc, sub_self]
  exact hc1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0))

theorem monomial_diagonal_merge_dimension_top_of_card_gt_two
    (hq : 2 < Fintype.card K) :
    diagonalMergeDimension ↥(quotientMonoid (monomialFamily (K := K))) K = ⊤ := by
  classical
  have hsmall : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
    simpa only [Finset.card_pair zero_ne_one, Finset.card_univ] using hq
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hc0 : c ≠ 0 := by
    intro h
    apply hc
    simp [h]
  have hc1 : c ≠ 1 := by
    intro h
    apply hc
    simp [h]
  apply minimumDimension_eq_top_iff.mpr
  rintro ⟨D, hD⟩
  exact cyclic_merge_absent_of_nonidempotent
    (monomial_nonidempotent_of_scalar c hc0 hc1) hD

end Fugue
