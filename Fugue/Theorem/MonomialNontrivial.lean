/-
MonomialNontrivial：单项式谱的非塌缩边——`q ≢ 1 (mod p−1)` 时
生成元的商类 ≠ 单位元类。

`MonomialSpectrum` 的对偶：`q ≡ 1` 时 `monomialP q` 的一切段
eval 塌缩为 `c·t`（含 `⟦X^p⟧ = ⟦X⟧` 的 frobenius 退化）；
本文件证另一边：`q ≢ 1` 时 `monomialP q 1` **不** evalCon
等价于 `X`——其商类 `⟦X^q⟧ ≠ ⟦X⟧`，商半群真正非平凡。

机制：归一指数 `r_1 = (q−1)%(p−1)+1 ≠ 1`，而 `X^{r_1} − X`
次数 `r_1 < p` 不能在全部 `p` 点取 0（`eq_of_forall_eval_eq`
的逆用：全点等值 ⟹ 多项式相等 ⟹ `X^{r_1} = X` ⟹ `r_1 = 1`
矛盾）。`p = 2` 除外——`p−1 = 1` 时 `q ≡ 1` 恒成立（𝔽₂ 恒
塌缩，与谱定理一致）。
-/

import Fugue.Theorem.MonomialSpectrum
import Fugue.Theorem.FinitePeeling
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **`X^r` 在 `1 < r < p` 时非恒等函数**：`X^r − X` 次数
`r < p`，若在全部 `p` 点取 0 则多项式相等——系数比较
`coeff_r = 1` vs `coeff_r X = 0` 矛盾。 -/
theorem zmod_pow_nontrivial {r : ℕ} (hr : 1 < r) (hrp : r < p) :
    ∃ t : ZMod p, t ^ r ≠ t := by
  by_contra hne
  have hne' : ∀ t : ZMod p, t ^ r = t :=
    fun t => not_not.mp (not_exists.mp hne t)
  have heq : (X : Polynomial (ZMod p)) ^ r = X := by
    apply eq_of_forall_eval_eq
    · rw [natDegree_X_pow]; exact hrp
    · rw [natDegree_X]; exact lt_trans hr hrp
    · intro t
      rw [eval_pow, eval_X]; exact hne' t
  have hdeg : r = 1 := by
    have := congrArg natDegree heq
    rwa [natDegree_X_pow, natDegree_X] at this
  omega

/-- **生成元非平凡**：`q ≢ 1 (mod p−1)` 且 `p ≥ 3` 时，
`(monomialP q 1).eval t = t^{r_1}` 在某点 `t` 不等于 `t`——
归一指数 `r_1 = (q−1)%(p−1)+1 ∈ {2,…,p−1}`。 -/
theorem monomial_generator_nontrivial {q : ℕ} (hq : 1 ≤ q)
    (hqmod : ¬ q ≡ 1 [MOD p - 1]) (hp3 : 3 ≤ p) :
    ∃ t : ZMod p, (monomialP q (1 : ZMod p)).eval t ≠ t := by
  have hpmod : 1 < p - 1 := by
    have := (Fact.out : Nat.Prime p).two_le; omega
  have hr1_ne : (q - 1) % (p - 1) ≠ 0 := by
    intro hzero
    apply hqmod
    have hdvd : (p - 1) ∣ q - 1 := Nat.dvd_of_mod_eq_zero hzero
    exact ((Nat.modEq_iff_dvd' hq).mpr hdvd).symm
  have hr1 : 1 < (q - 1) % (p - 1) + 1 := by omega
  have hr1p : (q - 1) % (p - 1) + 1 < p := by
    have hlt : (q - 1) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    omega
  obtain ⟨t, ht⟩ := zmod_pow_nontrivial hr1 hr1p
  refine ⟨t, ?_⟩
  intro hev
  apply ht
  have hspec : (monomialP q (1 : ZMod p)).eval t = t ^ ((q - 1) % (p - 1) + 1) := by
    show Polynomial.eval t (monomial q (1 : ZMod p)) = _
    rw [eval_monomial, one_mul, zmod_pow_period t q hq]
  rw [hspec] at hev
  exact hev

/-- `monomialP` 的 `PolyComp` 包装（同 `genComp`/`φC` 模式）。 -/
private noncomputable def monoC (q : ℕ) (s : ZMod p) : PolyComp (ZMod p) :=
  monomialP q s

/-- **商类非平凡**（边界陈述的商语言版）：`q ≢ 1` 且 `p ≥ 3` 时，
`⟦monomialP q 1⟧ ≠ ⟦X⟧`——生成元的 eval-商类非单位元。
frobenius（`q = p ≡ 1`）的 `⟦X^p⟧ = ⟦X⟧` 退化在此排他：
塌缩边界的两侧都已钉死。 -/

theorem monomial_quotient_nontrivial {q : ℕ} (hq : 1 ≤ q)
    (hqmod : ¬ q ≡ 1 [MOD p - 1]) (hp3 : 3 ≤ p) :
    ((monoC q (1 : ZMod p)) : (evalCon (ZMod p)).Quotient) ≠
      ((1 : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) := by
  obtain ⟨t, ht⟩ := monomial_generator_nontrivial hq hqmod hp3
  intro heq
  apply ht
  have hab : evalCon (ZMod p) (monoC q 1) (1 : PolyComp (ZMod p)) :=
    (Con.eq (evalCon (ZMod p))).mp heq
  have h1 : PolyComp.eval (1 : PolyComp (ZMod p)) t = t := by
    show Polynomial.eval t X = t
    rw [eval_X]
  show PolyComp.eval (monoC q 1) t = t
  exact (hab t).trans h1

end Fugue
