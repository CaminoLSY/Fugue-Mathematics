/-
# ConstantKernelCapacity：常数 kernel 的严格线性容量代价

对任意有限域 K，单项式可观测商的集合容量为 2，而线性循环容量
至少为 3。下界来自两个不同常数左零元的非零纤维 packing，
不依赖可逆子群。这里不给出整个单项式商的线性上界或精确值。
-/

import Fugue.Theorem.LeftZeroPacking
import Fugue.Theorem.CyclicCapacity
import Fugue.Theorem.FFMonomialKernel
import Fugue.Theorem.FFMonomialCard
import Fugue.Theorem.QuotientUnitization

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- 常数类直接来自生成元，因而位于单项式商幺半群内。 -/
noncomputable def monomialConstantQuotient (c : K) :
    ↥(quotientMonoid (monomialFamily (K := K))) :=
  ⟨(monoFc 0 c : EvalQuotient K),
    Submonoid.mem_map.mpr ⟨monoFc 0 c, Submonoid.subset_closure ⟨(c, 0), rfl⟩, rfl⟩⟩

omit [Fintype K] in
theorem monomialConstantQuotient_left_zero (c : K)
    (q : ↥(quotientMonoid (monomialFamily (K := K)))) :
    monomialConstantQuotient c * q = monomialConstantQuotient c := by
  apply Subtype.ext
  exact monomial_const_left_zero c q.1

omit [Fintype K] in
theorem monomialConstantQuotient_one_ne_zero :
    monomialConstantQuotient (1 : K) ≠ monomialConstantQuotient (0 : K) := by
  intro h
  have he := congrArg
    (fun q : ↥(quotientMonoid (monomialFamily (K := K))) => evalClass q.1 0) h
  change evalClass (monoFc 0 (1 : K) : EvalQuotient K) 0 =
    evalClass (monoFc 0 (0 : K) : EvalQuotient K) 0 at he
  change Polynomial.eval (0 : K) (monomial 0 (1 : K)) =
    Polynomial.eval (0 : K) (monomial 0 (0 : K)) at he
  simp only [eval_monomial, pow_zero, mul_one] at he
  exact one_ne_zero he

omit [Fintype K] in
/-- 单项式族含 `X`；含单位商与半群商同体的全有限域版本。 -/
theorem ff_monomial_quotient_monoid_eq_semigroup :
    (quotientMonoid (monomialFamily (K := K))).toSubsemigroup =
      quotientSemigroup (monomialFamily (K := K)) := by
  apply quotientMonoid_eq_semigroup_of_one_mem
  refine Subsemigroup.mem_map.mpr ⟨monoFc 1 (1 : K),
    Subsemigroup.subset_closure ⟨(1, 1), rfl⟩, ?_⟩
  apply (Con.eq (evalCon K)).mpr
  intro x
  show Polynomial.eval x (monomial 1 (1 : K)) = Polynomial.eval x X
  rw [eval_monomial, one_mul, pow_one, eval_X]

theorem ff_monomial_quotient_monoid_card :
    Nat.card ↥(quotientMonoid (monomialFamily (K := K))) =
      (Fintype.card K - 1) * Fintype.card K + 1 := by
  have hc : (quotientMonoid (monomialFamily (K := K)) : Set (EvalQuotient K)) =
      (quotientSemigroup (monomialFamily (K := K)) : Set (EvalQuotient K)) :=
    congrArg (fun S : Subsemigroup (EvalQuotient K) => (S : Set (EvalQuotient K)))
      (ff_monomial_quotient_monoid_eq_semigroup (K := K))
  exact (Nat.card_congr (Equiv.cast (congrArg (fun s : Set (EvalQuotient K) => ↥s) hc))).trans
    ff_monomial_quotient_card

theorem monomial_set_cyclic_dimension_two :
    setCyclicDimension ↥(quotientMonoid (monomialFamily (K := K))) K = 2 := by
  let : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  let : Fintype ↥(quotientMonoid (monomialFamily (K := K))) := Fintype.ofFinite _
  have hN : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hsub : Fintype.card K - 1 + 1 = Fintype.card K := Nat.sub_add_cancel (by omega)
  have hcard : Fintype.card ↥(quotientMonoid (monomialFamily (K := K))) =
      (Fintype.card K - 1) * Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, ff_monomial_quotient_monoid_card]
  have hmul : Fintype.card K ≤ (Fintype.card K - 1) * Fintype.card K := by
    have h := Nat.mul_le_mul_right (Fintype.card K)
      (show 1 ≤ Fintype.card K - 1 by omega)
    simpa only [one_mul] using h
  apply (minimumDimension_eq_coe_iff (d := 2)).mpr
  constructor
  · apply (finite_cyclic_rep_iff_card_le 2).mpr
    rw [hcard, pow_two]
    nlinarith
  · intro d hd h
    have hc := (finite_cyclic_rep_iff_card_le d).mp h
    have hp : Fintype.card K ^ d ≤ Fintype.card K := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (show 0 < Fintype.card K by omega) (show d ≤ 1 by omega)
    rw [hcard] at hc
    have hbad := hc.trans hp
    omega

/-- 常数 kernel 在计数基线之外额外强迫至少一维线性成本。 -/
theorem monomial_linear_cyclic_dimension_at_least_three {D : ℕ}
    (R : LinearCyclicRep ↥(quotientMonoid (monomialFamily (K := K))) K D) :
    3 ≤ D := by
  let : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  let : Fintype ↥(quotientMonoid (monomialFamily (K := K))) := Fintype.ofFinite _
  have hN : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcard : Fintype.card ↥(quotientMonoid (monomialFamily (K := K))) =
      (Fintype.card K - 1) * Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, ff_monomial_quotient_monoid_card]
  have hmul : Fintype.card K ≤ (Fintype.card K - 1) * Fintype.card K := by
    have h := Nat.mul_le_mul_right (Fintype.card K)
      (show 1 ≤ Fintype.card K - 1 by omega)
    simpa only [one_mul] using h
  have hpack := linear_cyclic_left_zero_pair_bound R
    (monomialConstantQuotient 0) (monomialConstantQuotient 1)
    (monomialConstantQuotient_left_zero 0)
    (monomialConstantQuotient_left_zero 1 _)
    monomialConstantQuotient_one_ne_zero
  have hsmall : (Fintype.card K + 1) * Fintype.card K ≤ Fintype.card K ^ D :=
    (Nat.mul_le_mul_right (Fintype.card K) (by omega :
      Fintype.card K + 1 ≤ Fintype.card ↥(quotientMonoid (monomialFamily (K := K))))).trans
        hpack
  by_contra hD
  have hp := Nat.pow_le_pow_right (show 0 < Fintype.card K by omega)
    (show D ≤ 2 by omega)
  have hbad := hsmall.trans hp
  rw [Nat.add_mul, one_mul, pow_two] at hbad
  omega

theorem monomial_linear_dimension_lower_bound_three :
    (3 : WithTop ℕ) ≤ linearCyclicDimension
      ↥(quotientMonoid (monomialFamily (K := K))) K := by
  apply le_minimumDimension_of_feasible_bound
  intro d hd
  obtain ⟨R⟩ := hd
  exact monomial_linear_cyclic_dimension_at_least_three R

end Fugue
