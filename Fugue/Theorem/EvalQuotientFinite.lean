/-
EvalQuotientFinite：有限域上 eval-商**恒为有限半群**——
`evalClass` 单射进函数空间 `K → K`（evalCon 的定义即
逐点相等），`K` 有限时 `|Fun(K,K)|` 有限。

与族无关的普适事实：`PolyComp K` 的 eval-商大小
≤ `|K|^|K|`——任何多项式复合过程在有限域上的
"信息内容"有绝对上界 `p^p`。这直接接上计数线：
精确摘要 `Fin D → ZMod p` 要编码商元 ⟹ `p^D ≥ |商|`
——摘要维数下界的商语言来源（`finite_counting_bound`
的对偶表述）。

`𝔽_p` 特例：`Nat.card (EvalQuotient (ZMod p)) ≤ p^p`。
-/

import Fugue.Def.EvalQuotient
import Mathlib

namespace Fugue

variable {K : Type*} [CommSemiring K]
variable {p : ℕ} [Fact p.Prime]

/-- **`evalClass` 单射**：商类由 eval 函数完全决定——
evalCon 定义的直接翻译。商线全部定理的坐标化根基。 -/
theorem evalClass_injective :
    Function.Injective (evalClass (K := K)) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind with
  | _ a =>
  induction q₂ using Quotient.ind with
  | _ b =>
  apply (Con.eq (evalCon K)).mpr
  intro t
  have ht := congrFun h t
  exact ht

/-- **eval-商有限性**（任意有限半环）：`evalClass` 把
`EvalQuotient K` 单射进 `K → K`，后者有限。 -/
theorem evalQuotient_finite_of_finite [Finite K] :
    Finite (EvalQuotient K) :=
  Finite.of_injective evalClass evalClass_injective

/-- **𝔽_p 基数上界**：`Nat.card (EvalQuotient (ZMod p)) ≤ p^p`——
商半群的普适有限化，计数下界 `p^D ≥ |商|` 的商侧来源。 -/
theorem evalQuotient_card_le :
    Nat.card (EvalQuotient (ZMod p)) ≤ p ^ p := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  calc Nat.card (EvalQuotient (ZMod p))
      ≤ Nat.card (ZMod p → ZMod p) :=
        Nat.card_le_card_of_injective evalClass evalClass_injective
    _ = Nat.card (ZMod p) ^ Nat.card (ZMod p) := Nat.card_fun
    _ = p ^ p := by rw [Nat.card_eq_fintype_card, ZMod.card]

end Fugue
