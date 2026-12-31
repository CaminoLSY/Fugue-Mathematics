/-
MonomialCardBound：单项式族 eval-商基数的**显式下界**——
`|quotientSemigroup| ≥ (N−1)² + 1`（`N = Fintype.card K`），
接上 `quotient_count_bound` 得 `N^D ≥ (N−1)²+1`，
对 `p ≥ 3` 的 `ZMod p` 推出 **`D ≥ 2`**——
商线计数界的第一个具体数值回报。

数学内容：单项式族 `P (c,a) = c·X^a`（`c ∈ K, a ∈ ℕ`）
的生成元在 comp 下封闭（`cX^a ∘ dX^b = cd^a X^{ab}`），
故商半群像**包含**全部单项式类。双坐标分类
`ff_monomial_quotient_iff` 给出 `(N−1)·(N−1)` 个两两
不同的非零类（系数 `c ∈ Kˣ` × 指数模 `N−1`）+ 零类
——单射 `Option (Kˣ × Fin (N−1)) ↪ quotientSemigroup`。

实际商基数更大（常数类 `⟦C c⟧`、`a=0` 生成元未计入），
下界已够：`p ≥ 3` 时 `(p−1)²+1 > p` ⟹ `D ≥ 2`。
-/

import Fugue.Theorem.FFMonomialSpectrum
import Fugue.Theorem.EvalQuotientFinite
import Fugue.Theorem.QuotientCountBound
import Fugue.Def.QuotientRep
import Mathlib

namespace Fugue

open Polynomial

section

variable {K : Type*} [Field K] [Fintype K]

/-- **单项式族**：`P (c,a) = c·X^a`——全体单项式为生成元
（含 `a = 0` 常数生成元；下界只需 `a ≥ 1` 部分）。 -/
noncomputable def monomialFamily : K × ℕ → Polynomial K :=
  fun u => monomial u.2 u.1

omit [Fintype K] in
/-- 每个单项式类都在族生成半群的商像中。 -/
lemma monoClass_mem {a : ℕ} {c : K} :
    ((monoFc a c : (evalCon K).Quotient)) ∈
      quotientSemigroup (monomialFamily (K := K)) := by
  refine Subsemigroup.mem_map.mpr ⟨monoFc a c, ?_, ?_⟩
  · exact Subsemigroup.subset_closure ⟨(c, a), rfl⟩
  · rfl

/-- **商类的参数化注入**：`none ↦ 零类`，
`some (c, r) ↦ ⟦c·X^{r+1}⟧`（`r ∈ Fin (N−1)` 是指数模
`N−1` 的全部剩余，经 `+1` 平移到 `{1,…,N−1}`）。 -/
private noncomputable def monoClassOf :
    Option (Kˣ × Fin (Fintype.card K - 1)) →
      quotientSemigroup (monomialFamily (K := K))
  | none => ⟨(monoFc 1 (0 : K) : (evalCon K).Quotient), monoClass_mem⟩
  | some (c, r) =>
      ⟨(monoFc (r.val + 1) (c : K) : (evalCon K).Quotient), monoClass_mem⟩

/-- `monoClassOf` 的取值展开（匹配归约桥接）。 -/
private lemma monoClassOf_val_none :
    (monoClassOf (K := K) none).val =
      ((monoFc 1 (0 : K)) : (evalCon K).Quotient) := rfl

private lemma monoClassOf_val_some (c : Kˣ)
    (r : Fin (Fintype.card K - 1)) :
    (monoClassOf (K := K) (some (c, r))).val =
      ((monoFc (r.val + 1) (c : K)) : (evalCon K).Quotient) := rfl

/-- `monoClassOf` 单射：双坐标分类逐情形排除
（零类 vs 非零类系数矛盾；非零类间 `c=d ∧ r=s`）。 -/
private lemma monoClassOf_injective :
    Function.Injective (monoClassOf (K := K)) := by
  intro x y h
  rcases x with _ | ⟨c, r⟩ <;> rcases y with _ | ⟨d, s⟩
  · rfl
  · exfalso
    have hc := congrArg Subtype.val h
    rw [monoClassOf_val_none, monoClassOf_val_some] at hc
    have hiff := (ff_monomial_quotient_iff (K := K) le_rfl
      (Nat.le_add_left _ _)).mp hc
    exact d.ne_zero hiff.1.symm
  · exfalso
    have hc := congrArg Subtype.val h
    rw [monoClassOf_val_some, monoClassOf_val_none] at hc
    have hiff := (ff_monomial_quotient_iff (K := K)
      (Nat.le_add_left _ _) le_rfl).mp hc
    exact c.ne_zero hiff.1
  · have hc := congrArg Subtype.val h
    rw [monoClassOf_val_some, monoClassOf_val_some] at hc
    have hiff := (ff_monomial_quotient_iff (K := K)
      (Nat.le_add_left _ _) (Nat.le_add_left _ _)).mp hc
    have hcd : c = d := Units.ext hiff.1
    have hmod : r.val + 1 ≡ s.val + 1 [MOD Fintype.card K - 1] :=
      hiff.2 c.ne_zero
    have hsub : r.val ≡ s.val [MOD Fintype.card K - 1] := by
      have h' := hmod.sub' (iff_of_true (Nat.le_add_left 1 r.val)
        (Nat.le_add_left 1 s.val)) (Nat.ModEq.refl 1)
      simpa using h'
    have hval : r.val % (Fintype.card K - 1) =
        s.val % (Fintype.card K - 1) := hsub
    rw [Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt s.2] at hval
    subst hcd
    have hrs : r = s := Fin.ext hval
    subst hrs
    rfl

/-- **单项式商基数下界**：`(N−1)·(N−1) + 1` 个两两不同
的商类（`Kˣ` 系数 × `Fin (N−1)` 指数剩余 + 零类）
全在 `quotientSemigroup monomialFamily` 中。 -/
theorem monomial_quotient_card_lower :
    (Fintype.card K - 1) * (Fintype.card K - 1) + 1 ≤
      Nat.card ↥(quotientSemigroup (monomialFamily (K := K))) := by
  classical
  have : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  have h := Nat.card_le_card_of_injective (monoClassOf (K := K))
    monoClassOf_injective
  have hdom : Nat.card (Option (Kˣ × Fin (Fintype.card K - 1))) =
      (Fintype.card K - 1) * (Fintype.card K - 1) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_prod, Fintype.card_units, Fintype.card_fin]
  rwa [hdom] at h

end

/-- **单项式摘要维数下界 `D ≥ 2`**（`p ≥ 3`）：
`(p−1)²+1 ≤ p^D`（下界 × `quotient_count_bound`）
排除 `D ≤ 1`——`p ≥ 3` 时 `(p−1)²+1 > p`。
𝔽_p 上单项式族的任何精确摘要至少要二维状态。 -/
theorem monomial_summary_dim_ge_two {p : ℕ} [Fact p.Prime] {D : ℕ}
    (S : FiniteSegmentSummary (monomialFamily (K := ZMod p)) D)
    (hp : 3 ≤ p) : 2 ≤ D := by
  have hbound := quotient_count_bound (P := monomialFamily) S
  have hlower := monomial_quotient_card_lower (K := ZMod p)
  rw [ZMod.card p] at hlower
  have hpd : (p - 1) * (p - 1) + 1 ≤ p ^ D := hlower.trans hbound
  by_contra hD
  have hD' : D ≤ 1 := by omega
  have hpow : p ^ D ≤ p ^ 1 := Nat.pow_le_pow_right (by omega) hD'
  rw [pow_one] at hpow
  have hsq : 2 * (p - 1) ≤ (p - 1) * (p - 1) :=
    Nat.mul_le_mul (by omega) le_rfl
  omega

end Fugue
