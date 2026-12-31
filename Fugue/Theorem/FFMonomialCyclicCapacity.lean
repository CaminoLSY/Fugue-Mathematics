/-
# FFMonomialCyclicCapacity：单项式 Green H-类到容量下界

把仓内已分类的正则 H-类群，仅保乘法地单射到单项式商幺半群。
其局部幂等单位元无需等于全局单位元；`restrictMulHom` 在同一维数
补单位，故 H-类的循环线性容量是整个单项式商的容量下界。
-/

import Fugue.Theorem.LocalCyclicCapacity
import Fugue.Theorem.FFMonomialGroupHClass

namespace Fugue

variable {K : Type*} [Field K] [Fintype K]

/-- 正则 H-类到商幺半群的包含映射，只声明保乘法。 -/
noncomputable def hClassToMonomialQuotient {a : ℕ} {c : K}
    (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    letI := hClassGroup ha hc hHall
    ↥(hClassCarrier (K := K) a c) →ₙ* ↥(quotientMonoid (monomialFamily (K := K))) := by
  letI := hClassGroup ha hc hHall
  refine {
    toFun := fun x => ⟨x.1.1, ?_⟩
    map_mul' := ?_ }
  · obtain ⟨f, hf, hfx⟩ := Subsemigroup.mem_map.mp x.1.2
    have hsub : compSemigroup (monomialFamily (K := K)) ≤
        (compMonoid (monomialFamily (K := K))).toSubsemigroup :=
      Subsemigroup.closure_le.mpr (fun _ hgen => Submonoid.subset_closure hgen)
    exact Submonoid.mem_map.mpr ⟨f, hsub hf, hfx⟩
  · intro x y
    apply Subtype.ext
    rfl

theorem hClassToMonomialQuotient_injective {a : ℕ} {c : K}
    (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    letI := hClassGroup ha hc hHall
    Function.Injective (hClassToMonomialQuotient ha hc hHall) := by
  let := hClassGroup ha hc hHall
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  have hv := congrArg
    (fun q : ↥(quotientMonoid (monomialFamily (K := K))) => q.1) hxy
  exact hv

/-- 任意环上的整个单项式商容量，至少容纳每个已构造的正则 H-类群容量。 -/
theorem hClass_linear_dimension_le_monomial_quotient
    (R : Type*) [Ring R] {a : ℕ} {c : K}
    (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    letI := hClassGroup ha hc hHall
    linearCyclicDimension ↥(hClassCarrier (K := K) a c) R ≤
      linearCyclicDimension ↥(quotientMonoid (monomialFamily (K := K))) R := by
  let := hClassGroup ha hc hHall
  exact linear_dimension_le_of_injective_mulHom
    (hClassToMonomialQuotient ha hc hHall) (hClassToMonomialQuotient_injective ha hc hHall)

end Fugue
