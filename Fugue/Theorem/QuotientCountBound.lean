/-
QuotientCountBound：**商版计数下界**——任意精确摘要
`S : FiniteSegmentSummary P D` 满足
`Nat.card ↥(quotientSemigroup P) ≤ p^D`，即
`D ≥ log_p |quotientSemigroup P|`。

两条线的汇合：`finite_counting_bound`（`|U|^m ≤ p^D`，
段计数）的商语言强化——按 **eval-类**计数而非按段计数，
且覆盖全部段长（整个商半群，非仅 ≤m 段）。

**精度点：只需 `exact` 不需 `EvalFaithful`**——
`quotientState q := σ(segRep q)` 经选择公理取代表段，
单射性链为 `σ x₁ = σ x₂` ⟹ `eval(finψ x₁) = eval(finψ x₂)`
（exact 两次）⟹ evalCon ⟹ 商类相等（`segRep_spec` 归位）
⟹ `q₁ = q₂`。`EvalFaithful` 是 map_mul/表示方向的
条件，计数方向白捡。

紧性检验：frobenius `|quotientSemigroup| = p` ⟹ `D ≥ 1`，
与 D=1 摘要 `frobeniusSummary` 精确吻合——界可达。
-/

import Fugue.Theorem.QuotientRepForward
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- **`quotientState` 单射**：σ 态相等 ⟹ eval 相等
（exact 两次）⟹ 商类相等。计数界的单射核。
（`quotientState` 定义已上移至 `QuotientRepForward`——
`evalFaithfulRep` 的 `toFun` 亦经它表述。） -/
theorem quotientState_injective {D : ℕ} (S : FiniteSegmentSummary P D) :
    Function.Injective (quotientState (P := P) S) := by
  intro q₁ q₂ h
  have h1 := (segRep_spec P q₁).2
  have h2 := (segRep_spec P q₂).2
  have hev : evalCon (ZMod p)
      (finψC P (segRep P q₁).2) (finψC P (segRep P q₂).2) := by
    intro t
    show Polynomial.eval t (finψ P (segRep P q₁).2) =
      Polynomial.eval t (finψ P (segRep P q₂).2)
    have h' : S.σ (segRep P q₁).1 (segRep P q₁).2 =
      S.σ (segRep P q₂).1 (segRep P q₂).2 := h
    rw [← S.exact, ← S.exact, h']
  have hcls : ((finψC P (segRep P q₁).2 : (evalCon (ZMod p)).Quotient)) =
      ((finψC P (segRep P q₂).2 : (evalCon (ZMod p)).Quotient)) :=
    (Con.eq (evalCon (ZMod p))).mpr hev
  have hq1 : q₁.1 = q₂.1 := h1.symm.trans (hcls.trans h2)
  exact Subtype.ext hq1

/-- **商版计数下界**：`Nat.card ↥(quotientSemigroup P) ≤ p^D`——
摘要维数 `D ≥ log_p |商|`。段计数界 `|U|^m ≤ p^D` 的
类计数强化（无需 `EvalFaithful`）。 -/
theorem quotient_count_bound {D : ℕ} (S : FiniteSegmentSummary P D) :
    Nat.card ↥(quotientSemigroup P) ≤ p ^ D := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  calc Nat.card ↥(quotientSemigroup P)
      ≤ Nat.card (Fin D → ZMod p) :=
        Nat.card_le_card_of_injective _ (quotientState_injective P S)
    _ = Nat.card (ZMod p) ^ Nat.card (Fin D) := Nat.card_fun
    _ = p ^ D := by rw [Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

end Fugue
