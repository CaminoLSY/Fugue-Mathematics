/-
MonomialMul：单项式商类的**乘法闭式**——
`⟦c·X^a⟧·⟦d·X^b⟧ = ⟦c·d^a·X^{ab}⟧`（半直积律的具体形）。

PolyComp 乘法是 comp：`(c·x^a)∘(d·x^b) = c·d^a·x^{ab}`——
指数相乘、系数被左指数的幂扭曲（半直积）。配合
`monomial_pair_quotient_iff`（双坐标分类），商半群
结构完全显式：非零系数坐标 `(ZMod p)ˣ` 上的乘法
`d ↦ d^a` 是幂自同构（Frobenius 幂映射的正规形）。

两个结构事实：
- `⟦0⟧`（`monomial a 0` 的类，全部同类）是商半群的
  **双侧零元**（系数坐标吸收一切）；
- `⟦X^{p−1}⟧`（指示函数 `t ↦ [t≠0]`）**左吸收**非零
  系数类：`⟦X^{p-1}⟧·⟦d·X^b⟧ = ⟦X^{p-1}⟧`（`d^{p-1} = 1`），
  右乘则退化系数坐标（`⟦d·X^{p-1}⟧`）——商的
  非交换吸收结构。
-/

import Fugue.Theorem.MonomialParam
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **商类乘法律**：`⟦c·X^a⟧·⟦d·X^b⟧ = ⟦c·d^a·X^{ab}⟧`。
`monomial_comp` 正规形 + `Con.coe_mul`（商乘法 rfl）。 -/
theorem monomial_quotient_mul {a b : ℕ} {c d : ZMod p} :
    ((monoPc (p := p) a c : (evalCon (ZMod p)).Quotient)) *
      ((monoPc (p := p) b d : (evalCon (ZMod p)).Quotient)) =
      ((monoPc (p := p) (a * b) (c * d ^ a) :
        (evalCon (ZMod p)).Quotient)) := by
  rw [← Con.coe_mul]
  congr 1
  show (monomial a c).comp (monomial b d) = monomial (a * b) (c * d ^ a)
  rw [monomial_comp, monomial_pow, mul_comm b a, C_mul_monomial]

/-- **零类双侧吸收**（次数 ≥1 单项式子半群内）：
`⟦0·X^a⟧`（零函数类——所有 `monomial _ 0` 同类）对商类
乘法双侧吸收。右吸收要求 `b ≥ 1`——`f∘0 = f(0)` 一般
是常数（`b=0` 的 `C c` 不在本子半群内）。 -/
theorem monomial_zero_quotient {a b : ℕ} {c : ZMod p}
    (hb : 1 ≤ b) :
    ((monoPc (p := p) a 0 : (evalCon (ZMod p)).Quotient)) *
      ((monoPc (p := p) b c : (evalCon (ZMod p)).Quotient)) =
      ((monoPc (p := p) a 0 : (evalCon (ZMod p)).Quotient)) ∧
    ((monoPc (p := p) b c : (evalCon (ZMod p)).Quotient)) *
      ((monoPc (p := p) a 0 : (evalCon (ZMod p)).Quotient)) =
      ((monoPc (p := p) a 0 : (evalCon (ZMod p)).Quotient)) := by
  constructor
  · rw [monomial_quotient_mul, zero_mul]
    apply (Con.eq (evalCon (ZMod p))).mpr
    intro t
    show Polynomial.eval t (monomial (a * b) 0) =
      Polynomial.eval t (monomial a 0)
    rw [eval_monomial, eval_monomial, zero_mul, zero_mul]
  · rw [monomial_quotient_mul]
    have hcb : c * 0 ^ b = 0 := by rw [zero_pow (by omega : b ≠ 0), mul_zero]
    rw [hcb]
    apply (Con.eq (evalCon (ZMod p))).mpr
    intro t
    show Polynomial.eval t (monomial (b * a) 0) =
      Polynomial.eval t (monomial a 0)
    rw [eval_monomial, eval_monomial, zero_mul, zero_mul]

/-- **指示元左吸收**：`⟦X^{p−1}⟧`（`t ↦ [t≠0]`）左乘
非零系数单项式类回到自身——`d^{p−1} = 1`（Fermat），
指数 `(p−1)·b ≡ p−1 ≡ 0 [MOD p−1]`。
右乘退化系数（`⟦d·X^{p−1}⟧`）——非交换吸收。 -/
theorem monomial_indicator_left_absorb {b : ℕ} {d : ZMod p}
    (hd : d ≠ 0) (hb : 1 ≤ b) :
    ((monoPc (p := p) (p - 1) 1 : (evalCon (ZMod p)).Quotient)) *
      ((monoPc (p := p) b d : (evalCon (ZMod p)).Quotient)) =
      ((monoPc (p := p) (p - 1) 1 : (evalCon (ZMod p)).Quotient)) := by
  rw [monomial_quotient_mul]
  have hf : (1 : ZMod p) * d ^ (p - 1) = 1 := by
    rw [one_mul, ZMod.pow_card_sub_one_eq_one hd]
  rw [hf]
  apply (Con.eq (evalCon (ZMod p))).mpr
  intro t
  show Polynomial.eval t (monomial ((p - 1) * b) 1) =
    Polynomial.eval t (monomial (p - 1) 1)
  rw [eval_monomial, eval_monomial, one_mul, one_mul]
  have hp : 1 ≤ p - 1 := by
    have := (Fact.out : Nat.Prime p).two_le; omega
  have hmod : (p - 1) * b ≡ (p - 1) [MOD p - 1] := by
    show ((p - 1) * b) % (p - 1) = (p - 1) % (p - 1)
    rw [Nat.mul_mod_right, Nat.mod_self]
  have hpb : 1 ≤ (p - 1) * b := Nat.mul_le_mul hp hb
  have hsub : ((p - 1) * b - 1) ≡ ((p - 1) - 1) [MOD p - 1] :=
    hmod.sub' (iff_of_true hpb hp) (Nat.ModEq.refl _)
  have hm : ((p - 1) * b - 1) % (p - 1) = ((p - 1) - 1) % (p - 1) := hsub
  rw [zmod_pow_period t ((p - 1) * b) hpb,
    zmod_pow_period t (p - 1) hp, hm]

end Fugue
