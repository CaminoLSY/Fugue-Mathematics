import Fugue.Theorem.ResidualCapacity
import Fugue.Theorem.FrobeniusLinearCapacity
import Mathlib

/-!
# ResidualFrobeniusCapacity：Frobenius 残差商的集合层实例

`ResidualCapacity` 给出任意有限域族的残差商基数定律。
本文件使用 Frobenius 商与 `Multiplicative (ZMod p)` 的幺半群等价，
把该定律化成一个可直接读取的容量判据，并闭合集合层的 `D=0/1` 边界。
-/

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_residual_quotient_card :
    Nat.card (quotientMonoid
      (frobeniusP : ZMod p → Polynomial (ZMod p))) = p := by
  calc
    Nat.card (quotientMonoid
        (frobeniusP : ZMod p → Polynomial (ZMod p))) =
        Nat.card (Multiplicative (ZMod p)) :=
      Nat.card_congr (frobeniusQuotientMulEquiv (p := p)).symm
    _ = p := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_congr Multiplicative.toAdd, ZMod.card]

theorem frobenius_residual_summary_capacity_iff {D : ℕ} :
    Nonempty (FaithfulSummaryWitness
      (frobeniusP : ZMod p → Polynomial (ZMod p)) D) ↔
      p ≤ p ^ D := by
  rw [faithful_summary_iff_residual_card_le
    (frobeniusP : ZMod p → Polynomial (ZMod p))]
  rw [frobenius_residual_quotient_card]

theorem frobenius_residual_summary_capacity_ladder :
    (¬ Nonempty (FaithfulSummaryWitness
      (frobeniusP : ZMod p → Polynomial (ZMod p)) 0)) ∧
      Nonempty (FaithfulSummaryWitness
        (frobeniusP : ZMod p → Polynomial (ZMod p)) 1) := by
  constructor
  · intro h
    have hcard := (frobenius_residual_summary_capacity_iff (p := p)).mp h
    have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hle : p ≤ 1 := by simpa using hcard
    exact (Nat.not_le_of_lt hp) hle
  · apply (frobenius_residual_summary_capacity_iff (p := p)).mpr
    simp

end Fugue
