/-
# FrobeniusMergeObstruction：把通用 merge 阻断落到具体 Frobenius 商

`MergeObstruction` 只需要一个含非幂等元的幺半群。Frobenius 商已经
通过 `frobeniusQuotientMulEquiv` 与 `Multiplicative (ZMod p)` 同构；因此
`ofAdd 1` 的平方对应 `ofAdd (1 + 1)`，而素域中 `1 + 1 ≠ 1`。这给出
一个与维数无关的具体 no-go：任何维度都不存在满足当前轨道语义与全局
等变性的 `CyclicMergeRep`。
-/

import Fugue.Theorem.MergeObstruction
import Fugue.Theorem.FrobeniusLinearCapacity

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem zmod_one_ne_zero : (1 : ZMod p) ≠ 0 := by
  intro h
  rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_zero (R := ZMod p),
    ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff_dvd] at h
  exact (Fact.out (p := p.Prime)).one_lt.ne (Nat.dvd_one.mp h).symm

private theorem zmod_one_add_one_ne_one : (1 : ZMod p) + 1 ≠ 1 := by
  intro h
  refine zmod_one_ne_zero (p := p) ?_
  have h2 : (1 : ZMod p) + 1 - 1 = 0 := by rw [h]; ring
  have h3 : (1 : ZMod p) + 1 - 1 = (1 : ZMod p) := by ring
  rw [h2] at h3
  exact h3.symm

/-- Frobenius 商中一个显式的非幂等元。 -/
theorem frobenius_ofAdd_one_not_idempotent :
    frobeniusQuotientMulEquiv (p := p) (Multiplicative.ofAdd 1) *
        frobeniusQuotientMulEquiv (p := p) (Multiplicative.ofAdd 1) ≠
      frobeniusQuotientMulEquiv (p := p) (Multiplicative.ofAdd 1) := by
  intro h
  apply zmod_one_add_one_ne_one (p := p)
  let e := frobeniusQuotientMulEquiv (p := p)
  have h2 : (Multiplicative.ofAdd (1 : ZMod p)) *
      (Multiplicative.ofAdd (1 : ZMod p)) =
      Multiplicative.ofAdd (1 : ZMod p) :=
    e.injective ((e.map_mul _ _).trans h)
  have h3 := congrArg Multiplicative.toAdd h2
  change (1 : ZMod p) + 1 = 1 at h3
  exact h3

/--
Frobenius 商上当前 merge 接口在**所有维度**都为空。

这是 `MergeObstruction` 的具体化：结论不依赖线性维数，也不依赖选择的
域坐标；它只使用 Frobenius 商中 `ofAdd 1` 的非幂等性。
-/
theorem frobenius_cyclic_merge_absent (D : ℕ) :
    ¬ Nonempty (CyclicMergeRep (FrobeniusQuotient p) (ZMod p) D) :=
  cyclic_merge_absent_of_nonidempotent
    (hbad := ⟨
      frobeniusQuotientMulEquiv (p := p) (Multiplicative.ofAdd 1),
      frobenius_ofAdd_one_not_idempotent (p := p)⟩)

end Fugue
