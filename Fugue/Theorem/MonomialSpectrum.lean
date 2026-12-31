/-
MonomialSpectrum：𝔽_p 单项式族的 eval 谱——真正的塌缩边界是
`q ≡ 1 (mod p−1)`，不是 `p ∤ q`。

此前 `FinitePeeling`/`FiniteCollapse` 给出的 `p ∤ q` 存活 /
`q = p` 塌缩二分在 eval-商视角下是**不精确的**：

- `x^{p·s} = (x^s)^p = x^s`——`p ∣ q` 不蕴含塌缩：`q = 2p` 的
  eval 与 `q = 2` 相同（只要 `2 ≢ 1 mod (p−1)` 即 `p > 3`）；
- `q = p^k`：`p ≡ 1 mod (p−1)` ⟹ `p^k ≡ 1`——全部塌缩到恒等；
- 真实判据：`t^a = t^{(a−1) mod (p−1) + 1}`（Fermat 周期 +
  `t=0` 侧由指数 ≥1 兜住）——单项式 `X^q` 的 eval-轨道由
  `q` 在 `mod (p−1)` 指数半群的像决定，`q ≡ 1` 即 eval-恒等。

`finψ_monomial_form`：`finψ` 闭式 `monomial (q^m) c`；
`monomial_eval_spectrum`：eval 谱 `c·t^{r_m}`，
`r_m = (q^m−1) mod (p−1) + 1 ∈ {1,…,p−1}`；
`monomial_eval_collapse`：`q ≡ 1` ⟹ 一切段 eval 塌缩为
`c·t`（frobenius 是 `q = p`、`c` 无系数的特例）。
-/

import Fugue.Def.FiniteFamily
import Fugue.Def.EvalQuotient
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **Fermat 周期归一**：`t^a = t^{(a−1) mod (p−1) + 1}`——
非零元周期 `p−1`（`pow_card_sub_one_eq_one`）；`t = 0` 侧由
指数 `≥ 1` 兜住（`0^{≥1} = 0`）。指数被压入 `{1,…,p−1}`，
绝不取 0——这是模 `(p−1)` 与直接 `mod` 的本质差别。 -/
theorem zmod_pow_period (t : ZMod p) (a : ℕ) (ha : 1 ≤ a) :
    t ^ a = t ^ ((a - 1) % (p - 1) + 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_pow (by omega : a ≠ 0),
      zero_pow (by omega : (a - 1) % (p - 1) + 1 ≠ 0)]
  · have hf : t ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht
    have hsplit : a = (a - 1) + 1 := by omega
    have hdiv : a - 1 = (p - 1) * ((a - 1) / (p - 1)) + (a - 1) % (p - 1) :=
      (Nat.div_add_mod (a - 1) (p - 1)).symm
    conv_lhs => rw [hsplit, pow_add, pow_one, hdiv, pow_add, pow_mul, hf,
      one_pow, one_mul]
    rw [pow_succ]

/-- 单项式生成元族：`P_s = monomial q s`（`C s · X^q` 的
monomial 写法让 `monomial_comp` 一行走完）。 -/
noncomputable def monomialP (q : ℕ) (s : ZMod p) : Polynomial (ZMod p) :=
  monomial q s

/-- **`finψ` 单项式闭式**：段长 m 的 `finψ` 恰为
`monomial (q^m) c`——系数按 `c ↦ c_last·c_inner^q` 递推
（`monomial_comp`：`monomial q a ∘ r = C a·r^q`）。 -/
theorem finψ_monomial_form (q : ℕ) :
    ∀ (m : ℕ) (x : Fin m → ZMod p),
      ∃ c : ZMod p, finψ (monomialP q) x = monomial (q ^ m) c := by
  intro m
  induction m with
  | zero =>
    intro x
    refine ⟨1, ?_⟩
    show (List.ofFn fun i : Fin 0 => monomialP q (x i)).foldl
      (fun acc r => r.comp acc) X = monomial (q ^ 0) 1
    rw [List.ofFn_zero, List.foldl_nil, pow_zero]
    exact monomial_one_one_eq_X.symm
  | succ m ih =>
    intro x
    obtain ⟨c, hc⟩ := ih fun i => x (Fin.castSucc i)
    refine ⟨x (Fin.last m) * c ^ q, ?_⟩
    show (List.ofFn fun i : Fin (m + 1) => monomialP q (x i)).foldl
      (fun acc r => r.comp acc) X = monomial (q ^ (m + 1)) _
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    show (monomialP q (x (Fin.last m))).comp
        (finψ (monomialP q) fun i => x (Fin.castSucc i)) = _
    rw [hc]
    show (monomial q (x (Fin.last m))).comp (monomial (q ^ m) c) = _
    rw [monomial_comp, monomial_pow, C_mul_monomial, ← pow_succ]

/-- **eval 谱**：`finψ` 段的 eval 闭式为 `c·t^{r_m}`，
`r_m = (q^m−1) mod (p−1) + 1`——唯一可见信息是系数 `c` 与
`q^m mod (p−1)` 的归一指数。 -/
theorem monomial_eval_spectrum {q : ℕ} (hq : 1 ≤ q) {m : ℕ}
    (x : Fin m → ZMod p) :
    ∃ c : ZMod p, ∀ t : ZMod p,
      (finψ (monomialP q) x).eval t = c * t ^ ((q ^ m - 1) % (p - 1) + 1) := by
  obtain ⟨c, hc⟩ := finψ_monomial_form q m x
  refine ⟨c, fun t => ?_⟩
  rw [hc, eval_monomial, zmod_pow_period t (q ^ m) (Nat.one_le_pow m q hq)]

/-- **塌缩判据 `q ≡ 1 (mod p−1)`**：此时 `q^m ≡ 1`，归一指数
恒为 1——一切 `finψ` 段 eval 塌缩为一次单项式 `c·t`。
覆盖 `q = p^k` 全谱（`p ≡ 1 ⟹ p^k ≡ 1`）；`p ∤ q` 不再是
必要条件——`q = p·s` 在 `s ≡ 1` 时同样塌缩。 -/
theorem monomial_eval_collapse {q : ℕ} (hq : 1 ≤ q)
    (hmod : q ≡ 1 [MOD p - 1]) {m : ℕ} (x : Fin m → ZMod p) :
    ∃ c : ZMod p, ∀ t : ZMod p, (finψ (monomialP q) x).eval t = c * t := by
  obtain ⟨c, hc⟩ := monomial_eval_spectrum hq x
  have hqm : q ^ m ≡ 1 [MOD p - 1] := by
    have := hmod.pow m
    rwa [one_pow] at this
  have hdvd : (p - 1) ∣ q ^ m - 1 := by
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    exact (Nat.modEq_iff_dvd' h1).mp hqm.symm
  refine ⟨c, fun t => ?_⟩
  rw [hc t, Nat.mod_eq_zero_of_dvd hdvd]
  simp

end Fugue
