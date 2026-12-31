/-
FFMonomialIdealOrder：单项式商主理想的**包含序 =
整除序**（Green J-预序的指数坐标化）。

`posPrincipalIdeal a ⊆ posPrincipalIdeal b ⟺
∃ b₀ ≥ 1, a ≡ b·b₀ (mod N−1)`——主理想包含关系
恰好是 `(Z/(N−1),·)` 中的整除关系（`b | a` 于剩余
幺半群）。两个方向：⟹ 由生成元自身在左端解出
整除见证（`posPrincipalIdeal_mem` + 双坐标分类；
`a ≡ 0` 的指示类情形以 `b₀ = N−1` 兜底）；
⟸ 由 `r ≡ a·k = b·(b₀·k)` 传递倍数性。

推论：主理想相等 ⟺ 指数类**互相整除**（J-等价），
`gcd_eq_of_modEq_dvd` 给出判别方向：互相整除 ⟹
`a.gcd (N−1) = b.gcd (N−1)`——J-类由
`gcd(·, N−1)` 分类（反向需模逆元，留作后续）。
-/

import Fugue.Theorem.FFMonomialIdeals
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **主理想包含序 = 指数整除序**：
`posPrincipalIdeal a ⊆ posPrincipalIdeal b` ⟺
`a ≡ b·b₀ (mod N−1)` 对某个 `b₀ ≥ 1`（即剩余幺半群
中 `b ∣ a`）。 -/
theorem posPrincipalIdeal_le_iff {a b : ℕ} (ha : 1 ≤ a) :
    posPrincipalIdeal (K := K) a ⊆ posPrincipalIdeal (K := K) b ↔
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧ a ≡ b * b₀ [MOD Fintype.card K - 1] := by
  constructor
  · intro hsub
    have hmem := hsub (posPrincipalIdeal_mem (K := K) ha (c := 1) one_ne_zero)
    rcases hmem with ⟨d, hd⟩ | ⟨e, he, r, hr, ⟨b₀, hb₀, hrb⟩, hre⟩
    · exfalso
      have h0 : (⟨(monoFc a (1 : K) : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K)))).1 =
          (monoFc 0 d : EvalQuotient K) := congrArg Subtype.val hd
      have hcon := (Con.eq (evalCon K)).mp h0
      have ha' : a ≠ 0 := Nat.ne_of_gt ha
      have hd0 : (0 : K) = d := by
        simpa [monoFc, PolyComp.eval, eval_monomial, ha'] using hcon 0
      have hd1 : (1 : K) = d := by
        simpa [monoFc, PolyComp.eval, eval_monomial] using hcon 1
      exact one_ne_zero (hd1.trans hd0.symm)
    · have h1 : (⟨(monoFc r e : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K)))).1 =
          (monoFc a (1 : K) : EvalQuotient K) :=
        congrArg Subtype.val hre.symm
      obtain ⟨_, h1r⟩ := (ff_monomial_quotient_iff (K := K) hr ha).mp h1
      exact ⟨b₀, hb₀, (h1r he).symm.trans hrb⟩
  · rintro ⟨b₀, hb₀, hab⟩ x (⟨d, rfl⟩ | ⟨e, he, r, hr, ⟨k, hk, hrk⟩, rfl⟩)
    · exact Or.inl ⟨d, rfl⟩
    · refine Or.inr ⟨e, he, r, hr, ⟨b₀ * k, Nat.mul_le_mul hb₀ hk, ?_⟩, rfl⟩
      have h1 := hrk.trans (hab.mul_right k)
      rwa [mul_assoc] at h1

/-- **主理想相等 ⟺ 指数类互相整除**（Green J-等价）。 -/
theorem posPrincipalIdeal_eq_iff {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    posPrincipalIdeal (K := K) a = posPrincipalIdeal (K := K) b ↔
      (∃ b₀ : ℕ, 1 ≤ b₀ ∧ a ≡ b * b₀ [MOD Fintype.card K - 1]) ∧
      (∃ a₀ : ℕ, 1 ≤ a₀ ∧ b ≡ a * a₀ [MOD Fintype.card K - 1]) := by
  constructor
  · intro h
    exact ⟨(posPrincipalIdeal_le_iff ha).mp (h ▸ Set.Subset.rfl),
      (posPrincipalIdeal_le_iff hb).mp (h ▸ Set.Subset.rfl)⟩
  · rintro ⟨hab, hba⟩
    exact Set.Subset.antisymm
      ((posPrincipalIdeal_le_iff ha).mpr hab)
      ((posPrincipalIdeal_le_iff hb).mpr hba)

/-- **互相整除 ⟹ gcd 相等**：`x ≡ y·c (mod m)` 给出
`gcd(y,m) ∣ gcd(x,m)`（`x = x%m + m·(x/m)` 两项都被
`gcd(y,m)` 整除）；互相整除合取即得 gcd 相等。 -/
theorem gcd_eq_of_modEq_dvd {a b m : ℕ}
    (hab : ∃ b₀ : ℕ, a ≡ b * b₀ [MOD m])
    (hba : ∃ a₀ : ℕ, b ≡ a * a₀ [MOD m]) :
    a.gcd m = b.gcd m := by
  have key : ∀ x y : ℕ, (∃ c : ℕ, x ≡ y * c [MOD m]) →
      y.gcd m ∣ x.gcd m := by
    intro x y ⟨c, h⟩
    have hgm : y.gcd m ∣ m := Nat.gcd_dvd_right y m
    have hgy : y.gcd m ∣ y := Nat.gcd_dvd_left y m
    have hdm : y.gcd m ∣ x % m := by
      have h1 : y * c ≡ 0 [MOD y.gcd m] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hgy c)
      have h2 : (y * c) % m ≡ 0 [MOD y.gcd m] :=
        ((Nat.mod_modEq (y * c) m).of_dvd hgm).trans h1
      have h3 : x % m ≡ 0 [MOD y.gcd m] := by
        rwa [← h] at h2
      exact Nat.modEq_zero_iff_dvd.mp h3
    have hx : y.gcd m ∣ x := by
      have hxd : x = x % m + m * (x / m) := (Nat.mod_add_div x m).symm
      rw [hxd]
      exact dvd_add hdm (dvd_mul_of_dvd_left hgm (x / m))
    exact Nat.dvd_gcd hx hgm
  exact Nat.dvd_antisymm (key b a hba) (key a b hab)

/-- **主理想相等 ⟹ 指数 gcd 相等**（J-类的 gcd 判别）。 -/
theorem gcd_eq_of_posPrincipalIdeal_eq {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (h : posPrincipalIdeal (K := K) a = posPrincipalIdeal (K := K) b) :
    a.gcd (Fintype.card K - 1) = b.gcd (Fintype.card K - 1) := by
  obtain ⟨⟨b₀, _, hab⟩, ⟨a₀, _, hba⟩⟩ :=
    (posPrincipalIdeal_eq_iff ha hb).mp h
  exact gcd_eq_of_modEq_dvd ⟨b₀, hab⟩ ⟨a₀, hba⟩

end Fugue
