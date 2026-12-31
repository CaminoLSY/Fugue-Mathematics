/-
FFUnitalDegeneracy：一般有限域的 **Frobenius 商幺退化**——
`⟦X^N⟧ = ⟦X⟧` 且整个 Frobenius 塔 `⟦X^{N^k}⟧ = ⟦X⟧`
（`N = Fintype.card K`）。

`frobenius_one_mem_quotient_semigroup` 的全有限域推广：
`t^N = t`（`FiniteField.pow_card`）对**每个**有限域恒真——
`X^N` 恒为恒等 eval 函数，商幺半群退化不是 ZMod p
特例而是有限域普适现象。

塔退化更深：`N ≡ 1 [MOD N−1]` ⟹ `N^k ≡ 1`（`ModEq.pow`），
分类定理 `ff_monomial_quotient_iff` 给出无穷多不同次数的
多项式 `X^{N^k}` **全部**塌缩进单位商类——商把 Frobenius
深度完全抹平（eval 只看见函数，不看见次数）。
-/

import Fugue.Theorem.FFMonomialSpectrum
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **`⟦X^N⟧ = ⟦X⟧`**：`t^N = t`（`pow_card`）对全部
`t ∈ K` 成立 ⟹ `X^N` 与 `X` evalCon——单位商类被
`X^N` 代表（商幺半群退化的普适版）。 -/
theorem ff_frobenius_unital :
    ((monoFc (K := K) (Fintype.card K) 1 : (evalCon K).Quotient)) =
      ((1 : PolyComp K) : (evalCon K).Quotient) := by
  apply (Con.eq (evalCon K)).mpr
  intro t
  show Polynomial.eval t (monomial (Fintype.card K) 1) =
    PolyComp.eval (1 : PolyComp K) t
  rw [eval_monomial, one_mul, FiniteField.pow_card]
  show t = Polynomial.eval t X
  rw [eval_X]

/-- **Frobenius 塔退化**：`⟦X^{N^k}⟧ = ⟦X⟧` 对全部 `k`——
`N ≡ 1 [MOD N−1]` ⟹ `N^k ≡ 1`（`ModEq.pow`），分类定理
直接给出。无穷多不同次数代表同一单位类。 -/
theorem ff_frobenius_tower (k : ℕ) :
    ((monoFc (K := K) (Fintype.card K ^ k) 1 : (evalCon K).Quotient)) =
      ((1 : PolyComp K) : (evalCon K).Quotient) := by
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  have hk : 1 ≤ Fintype.card K ^ k := Nat.one_le_pow _ _ (by omega)
  have hmod : Fintype.card K ^ k ≡ 1 [MOD Fintype.card K - 1] := by
    have h1 : Fintype.card K ≡ 1 [MOD Fintype.card K - 1] :=
      ((Nat.modEq_iff_dvd' hN.le).mpr (dvd_refl _)).symm
    simpa using h1.pow k
  exact (ff_monomial_quotient_iff (K := K) hk le_rfl).mpr
    ⟨rfl, fun _ => hmod⟩

end Fugue
