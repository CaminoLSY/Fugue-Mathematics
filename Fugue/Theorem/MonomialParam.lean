/-
MonomialParam：单项式 eval-商类的**双坐标分类**——
`⟦c·X^a⟧ = ⟦d·X^b⟧ ⟺ c = d ∧ (c ≠ 0 → a ≡ b (mod p−1))`。

`MonomialClassify` 的系数推广：商坐标是
`(系数, 指数 mod (p−1))`——但有一个形式化逼出的精度点：
**`c = 0` 时指数信息被吸收**（`0·X^a` 全是零函数，
`⟦0·X^a⟧` 对所有 `a ≥ 1` 同类）。`monomial_eq_monomial_iff`
的第二支 `a = 0 ∧ b = 0` 正是此退化。

意义：单项式族 `monomialP q`（任意系数）的商半群
参数化为 `ZMod p × ⟨q⟩ ⊆ ZMod p × Z/(p−1)` 轨道——
乘法 `monomial_comp` 的 `(c·d^a, a·b)` 半直积律在商类上
良定义（`d^a` 只依赖 `a mod (p−1)` 且 `a ≥ 1` 兜住 `d=0`）。
本文件钉死双射坐标；半直积结构定理是下一步。
-/

import Fugue.Theorem.MonomialClassify
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- `monomial a c` 的 `PolyComp` 包装。 -/
noncomputable def monoPc (a : ℕ) (c : ZMod p) : PolyComp (ZMod p) :=
  monomial a c

private lemma monoPc_eval (a : ℕ) (c t : ZMod p) (ha : 1 ≤ a) :
    PolyComp.eval (monoPc a c) t = c * t ^ ((a - 1) % (p - 1) + 1) := by
  show Polynomial.eval t (monomial a c) = _
  rw [eval_monomial, zmod_pow_period t a ha]

/-- **双坐标 eval-分类**：`c·X^a ~ d·X^b` ⟺
`c = d ∧ (c ≠ 0 → a ≡ b)`。归一多项式
`monomial (r_a) c`（次数 `r_a < p`）由全点取值唯一决定；
`monomial_eq_monomial_iff` 的零支给出 `c=0` 吸收。 -/
theorem monomial_pair_evalCon_iff {a b : ℕ} {c d : ZMod p}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalCon (ZMod p) (monoPc a c) (monoPc b d) ↔
      c = d ∧ (c ≠ 0 → a ≡ b [MOD p - 1]) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hr_pos : ∀ e : ℕ, 1 ≤ e → (e - 1) % (p - 1) + 1 < p := by
    intro e _he
    have hlt : (e - 1) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    omega
  constructor
  · intro hab
    have hpoly : monomial ((a - 1) % (p - 1) + 1) c =
        monomial ((b - 1) % (p - 1) + 1) d := by
      apply eq_of_forall_eval_eq
      · exact lt_of_le_of_lt (natDegree_monomial_le c) (hr_pos a ha)
      · exact lt_of_le_of_lt (natDegree_monomial_le d) (hr_pos b hb)
      · intro t
        rw [eval_monomial, eval_monomial, ← monoPc_eval a c t ha,
          ← monoPc_eval b d t hb]
        exact hab t
    rcases monomial_eq_monomial_iff.mp hpoly with h | h
    · refine ⟨h.2, fun _ => ?_⟩
      have hsub : (a - 1) ≡ (b - 1) [MOD p - 1] := by
        show (a - 1) % (p - 1) = (b - 1) % (p - 1); omega
      have := hsub.add_right 1
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
    · exact ⟨h.1.trans h.2.symm, fun hc => absurd h.1 hc⟩
  · rintro ⟨hcd, hmod⟩ t
    rw [monoPc_eval a c t ha, monoPc_eval b d t hb, hcd]
    by_cases hc : c = 0
    · have hd0 : d = 0 := hcd ▸ hc
      rw [hd0, zero_mul, zero_mul]
    · have hab : a ≡ b [MOD p - 1] := hmod hc
      have hsub : (a - 1) ≡ (b - 1) [MOD p - 1] :=
        hab.sub' (iff_of_true ha hb) (Nat.ModEq.refl _)
      have hm : (a - 1) % (p - 1) = (b - 1) % (p - 1) := hsub
      rw [hm]

/-- **双坐标商类分类**（参数化基座）：
`⟦c·X^a⟧ = ⟦d·X^b⟧ ⟺ c = d ∧ (c ≠ 0 → a ≡ b)`。
非零系数时商坐标恰为 `(c, a mod (p−1))` 双射；
`c = 0` 给出唯一的吸收类 `⟦0⟧`。 -/
theorem monomial_pair_quotient_iff {a b : ℕ} {c d : ZMod p}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((monoPc (p := p) a c : (evalCon (ZMod p)).Quotient) =
      (monoPc (p := p) b d : (evalCon (ZMod p)).Quotient)) ↔
      c = d ∧ (c ≠ 0 → a ≡ b [MOD p - 1]) := by
  rw [Con.eq (evalCon (ZMod p))]
  exact monomial_pair_evalCon_iff ha hb

end Fugue
