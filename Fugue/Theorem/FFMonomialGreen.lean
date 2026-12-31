/-
FFMonomialGreen：Green **L/R/H 关系**——单项式商
左右理想结构不对称的完整刻画。

- **L = J**：左理想 `Sx` 系数全覆盖
  （`⟦dX^b⟧⟦cX^a⟧ = ⟦d·c^b X^{ba}⟧`，`d` 自由），
  故 `Sx = posPrincipalIdeal a`
  （`leftIdeal_eq_posPrincipalIdeal`），
  `x L y ⟺ gcd` 等（`leftIdeal_eq_iff_gcd_eq`）。
- **R 严格细**：右理想 `xS` 系数锁在
  `c·H_a`（`a` 次幂陪集）；`x R y ⟺ gcd 等 ∧
  ∃ t≠0, d = c·t^a`（`rightIdeal_eq_iff`）。
  幂次像引理 `exists_pow_eq_pow_gcd`
  （`x^{gcd(b,m)} ∈ H_b`，zpow-Bezout + Fermat
  `pow_card_sub_one_eq_one`）支撑 `H_a = H_b`
  的陪集传递。
- **H = R**：`R ⟹ L`（coset 条件蕴含 gcd 等），
  故 `H = R`；每 J-类（gcd = g）含 g 个 H-类，
  每个大小 `(N−1)/g`——H-类是 `Kˣ` 的幂次子群陪集。
-/

import Fugue.Theorem.FFMonomialRegular
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **幂次像引理**：`x^{gcd(b, N−1)}` 恒为 `b` 次幂
（`x ≠ 0`）。Bezout `g = b·gcdA + m·gcdB` 取
`s = x^{gcdA}`（zpow），`s^b = x^{b·gcdA} =
x^{g − m·gcdB} = x^g`（`x^m = 1` Fermat）。 -/
theorem exists_pow_eq_pow_gcd {b : ℕ} {x : K} (hx : x ≠ 0) :
    ∃ s : K, s ≠ 0 ∧
      s ^ b = x ^ b.gcd (Fintype.card K - 1) := by
  set m := Fintype.card K - 1 with hm
  set z := (Int.gcdA b m : ℤ) with hz
  have hfermat : x ^ m = 1 := FiniteField.pow_card_sub_one_eq_one x hx
  refine ⟨x ^ z, zpow_ne_zero z hx, ?_⟩
  have hbz : (b.gcd m : ℤ) = (b : ℤ) * z + m * Int.gcdB b m :=
    Int.gcd_eq_gcd_ab b m
  have key : (x ^ z) ^ b = x ^ (z * (b : ℤ)) := by
    rw [← zpow_natCast (x ^ z) b, zpow_mul]
  rw [key]
  conv_rhs => rw [← zpow_natCast x (b.gcd m), hbz, zpow_add₀ hx,
    zpow_mul x _ z, zpow_mul x _ (Int.gcdB b m), zpow_natCast x m,
    hfermat, one_zpow, mul_one, ← zpow_mul]
  rw [mul_comm z (b : ℤ)]

/-- **左理想 = 主理想**：`S·x`（`x = ⟦cX^a⟧`，`c≠0`）
= `posPrincipalIdeal a`。`⟦Ce⟧·x = ⟦Ce⟧` 铺满 kernel；
`⟦dX^b⟧·x` 指数 `ba` 取倍数、系数 `d·c^b` 经
`d = e·(c^b)⁻¹` 自由配平——与主理想载体逐项对应。 -/
theorem leftIdeal_eq_posPrincipalIdeal {a : ℕ} {c : K} (ha : 1 ≤ a)
    (hc : c ≠ 0) :
    {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          s * (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) = q} =
      posPrincipalIdeal (K := K) a := by
  ext q
  constructor
  · rintro ⟨s, hsq⟩
    have hs : s.1 * (monoFc a c : EvalQuotient K) = q.1 :=
      congrArg Subtype.val hsq
    rcases (mem_monomial_quotient_iff.mp s.2) with ⟨d, hsv⟩ |
      ⟨b, d, hb, hd, hsv⟩
    · left
      refine ⟨d, ?_⟩
      apply Subtype.ext
      rw [← hs, hsv]
      exact monomial_const_left_zero d _
    · right
      refine ⟨d * c ^ b, mul_ne_zero hd (pow_ne_zero b hc), b * a,
        Nat.mul_le_mul hb ha, ⟨b, hb, ?_⟩, ?_⟩
      · show b * a ≡ a * b [MOD Fintype.card K - 1]
        rw [mul_comm b a]
      · apply Subtype.ext
        rw [← hs, hsv, ff_monomial_quotient_mul]
  · rintro (⟨d, hd⟩ | ⟨e, he, r, hr, ⟨b, hb, hrb⟩, hq⟩)
    · refine ⟨⟨(monoFc 0 d : EvalQuotient K), monoClass_mem⟩, ?_⟩
      apply Subtype.ext
      show (monoFc 0 d : EvalQuotient K) * (monoFc a c : EvalQuotient K) =
        q.1
      rw [monomial_const_left_zero, hd]
    · refine ⟨⟨(monoFc b (e * (c ^ b)⁻¹) : EvalQuotient K),
        monoClass_mem⟩, ?_⟩
      apply Subtype.ext
      show (monoFc b (e * (c ^ b)⁻¹) : EvalQuotient K) *
          (monoFc a c : EvalQuotient K) = q.1
      rw [ff_monomial_quotient_mul, hq]
      apply (ff_monomial_quotient_iff (K := K)
        (Nat.mul_le_mul hb ha) hr).mpr
      refine ⟨?_, fun _ => ?_⟩
      · rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hc), mul_one]
      · show b * a ≡ r [MOD Fintype.card K - 1]
        rw [mul_comm b a]
        exact hrb.symm

                                                      
                           
theorem leftIdeal_eq_iff_gcd_eq {a b : ℕ} {c d : K} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c ≠ 0) (hd : d ≠ 0) :
    {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          s * (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) = q} =
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          s * (⟨(monoFc b d : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) = q} ↔
      a.gcd (Fintype.card K - 1) = b.gcd (Fintype.card K - 1) := by
  rw [leftIdeal_eq_posPrincipalIdeal ha hc,
    leftIdeal_eq_posPrincipalIdeal hb hd]
  exact posPrincipalIdeal_eq_iff_gcd_eq ha hb

/-- **右理想成员刻画**（正指数分支）：`⟦uX^r⟧ ∈ x·S` ⟺
`a | r`（剩余幺半群整除）∧ `u ∈ c·H_a`（`a` 次幂陪集）。 -/
theorem rightIdeal_pos_mem_iff {a r : ℕ} {c u : K} (ha : 1 ≤ a)
    (hc : c ≠ 0) (hr : 1 ≤ r) (hu : u ≠ 0) :
    (∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
        (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K)))) * s =
        (⟨(monoFc r u : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K))))) ↔
      (∃ k : ℕ, 1 ≤ k ∧ r ≡ a * k [MOD Fintype.card K - 1]) ∧
        ∃ t : K, t ≠ 0 ∧ u = c * t ^ a := by
  constructor
  · rintro ⟨s, hs⟩
    have hs1 : (monoFc a c : EvalQuotient K) * s.1 =
        (monoFc r u : EvalQuotient K) := congrArg Subtype.val hs
    rcases (mem_monomial_quotient_iff.mp s.2) with ⟨e, he⟩ |
      ⟨b, d, hb, hd, hsv⟩
    · -- s 常数：x·⟦Ce⟧ = ⟦C(c·e^a)⟧ 落常数，与正指数矛盾
      exfalso
      rw [he, monomial_mul_const_eval] at hs1
      have hcon := (Con.eq (evalCon K)).mp hs1
      have hev : evalClass (↑(monoFc a c) : EvalQuotient K) e =
          c * e ^ a := by
        rw [evalClass_coe]
        simp [monoFc, PolyComp.eval, eval_monomial]
      rw [hev] at hcon
      have hr' : r ≠ 0 := Nat.ne_of_gt hr
      have e0 : c * e ^ a = (0 : K) := by
        simpa [monoFc, PolyComp.eval, eval_monomial, zero_pow hr']
          using hcon 0
      have e1 : c * e ^ a = u := by
        simpa [monoFc, PolyComp.eval, eval_monomial] using hcon 1
      exact hu (e1.symm.trans e0)
    · rw [hsv, ff_monomial_quotient_mul] at hs1
      obtain ⟨hcoef, hexp⟩ := (ff_monomial_quotient_iff (K := K)
        (Nat.mul_le_mul ha hb) hr).mp hs1
      exact ⟨⟨b, hb, (hexp
          (mul_ne_zero hc (pow_ne_zero a hd))).symm⟩, ⟨d, hd, hcoef.symm⟩⟩
  · rintro ⟨⟨k, hk, hkr⟩, ⟨t, ht, hut⟩⟩
    refine ⟨⟨(monoFc k t : EvalQuotient K), monoClass_mem⟩, ?_⟩
    apply Subtype.ext
    show (monoFc a c : EvalQuotient K) * (monoFc k t : EvalQuotient K) =
      (monoFc r u : EvalQuotient K)
    rw [ff_monomial_quotient_mul]
    apply (ff_monomial_quotient_iff (K := K)
      (Nat.mul_le_mul ha hk) hr).mpr
    exact ⟨hut.symm, fun _ => hkr.symm⟩

/-- **R-等价刻画**：`xS = yS` ⟺ `gcd(a,m) = gcd(b,m)` ∧
`∃ t≠0, d = c·t^a`（coset `c·H_a = d·H_b`）。
⟹：`⟦dX^b⟧ ∈ xS`（`y·⟦X⟧ = y`）给 coset 与整除方向。
⟸：`x ∈ yS`（`c/d = (t⁻¹)^a ∈ H_b`，`H_a = H_b` 由
`exists_pow_eq_pow_gcd` 双向）与 `y ∈ xS`（`u = t`
直接）；理想闭包 `z ∈ yS ⟹ zS ⊆ yS` 升级成员为集合。 -/
theorem rightIdeal_eq_iff {a b : ℕ} {c d : K} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c ≠ 0) (hd : d ≠ 0) :
    {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} =
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc b d : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} ↔
      a.gcd (Fintype.card K - 1) = b.gcd (Fintype.card K - 1) ∧
        ∃ t : K, t ≠ 0 ∧ d = c * t ^ a := by
  set x : ↥(quotientSemigroup (monomialFamily (K := K))) :=
    ⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩
  set y : ↥(quotientSemigroup (monomialFamily (K := K))) :=
    ⟨(monoFc b d : EvalQuotient K), monoClass_mem⟩
  set one : ↥(quotientSemigroup (monomialFamily (K := K))) :=
    ⟨(monoFc 1 (1 : K) : EvalQuotient K), monoClass_mem⟩
  have hy_one : y * one = y := Subtype.ext (by
    show (monoFc b d : EvalQuotient K) * (monoFc 1 (1 : K) : EvalQuotient K) =
      (monoFc b d : EvalQuotient K)
    rw [ff_monomial_quotient_mul, one_pow, mul_one, mul_one])
  have hx_one : x * one = x := Subtype.ext (by
    show (monoFc a c : EvalQuotient K) * (monoFc 1 (1 : K) : EvalQuotient K) =
      (monoFc a c : EvalQuotient K)
    rw [ff_monomial_quotient_mul, one_pow, mul_one, mul_one])
  constructor
  · intro heq
    have hy_in : y ∈ {q | ∃ s : ↥(quotientSemigroup
        (monomialFamily (K := K))), y * s = q} := ⟨one, hy_one⟩
    rw [← heq] at hy_in
    obtain ⟨⟨k, hk, hkr⟩, ⟨t, ht, hdt⟩⟩ :=
      (rightIdeal_pos_mem_iff ha hc hb hd).mp hy_in
    have hx_in : x ∈ {q | ∃ s : ↥(quotientSemigroup
        (monomialFamily (K := K))), x * s = q} := ⟨one, hx_one⟩
    rw [heq] at hx_in
    obtain ⟨⟨k', hk', hkr'⟩, ⟨t', ht', hct⟩⟩ :=
      (rightIdeal_pos_mem_iff hb hd ha hc).mp hx_in
    have hdvd_ab : a.gcd (Fintype.card K - 1) ∣
        b.gcd (Fintype.card K - 1) :=
      Nat.dvd_gcd (gcd_dvd_of_modEq_mul hkr) (Nat.gcd_dvd_right _ _)
    have hdvd_ba : b.gcd (Fintype.card K - 1) ∣
        a.gcd (Fintype.card K - 1) :=
      Nat.dvd_gcd (gcd_dvd_of_modEq_mul hkr') (Nat.gcd_dvd_right _ _)
    exact ⟨Nat.dvd_antisymm hdvd_ab hdvd_ba, t, ht, hdt⟩
  · rintro ⟨hgcd, ⟨t, ht, hdt⟩⟩
    -- x ∈ yS：`b·j ≡ a` 可解（gcd(b,m)|a）+
    -- `s^b = (t⁻¹)^a`（`x^g ∈ H_b` 经 gcd 等）
    have hxmem : ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
        y * s = x := by
      have hdvd : b.gcd (Fintype.card K - 1) ∣ a :=
        hgcd ▸ Nat.gcd_dvd_left a _
      obtain ⟨j, hj, hja⟩ := modEq_mul_solvable_of_gcd_dvd
        (Nat.le_sub_one_of_lt Fintype.one_lt_card) hdvd
      have hag : a.gcd (Fintype.card K - 1) ∣ a := Nat.gcd_dvd_left a _
      obtain ⟨s, hs, hsb⟩ := exists_pow_eq_pow_gcd (b := b)
        (x := (t⁻¹) ^ (a / a.gcd (Fintype.card K - 1)))
        (pow_ne_zero _ (inv_ne_zero ht))
      have hga : a / a.gcd (Fintype.card K - 1) *
          a.gcd (Fintype.card K - 1) = a := Nat.div_mul_cancel hag
      have hpow : ((t⁻¹) ^ (a / a.gcd (Fintype.card K - 1))) ^
          a.gcd (Fintype.card K - 1) = (t⁻¹) ^ a := by
        rw [← pow_mul, hga]
      have hsb' : s ^ b = (t⁻¹) ^ a := by
        rw [hsb, ← hgcd]
        exact hpow
      refine ⟨⟨(monoFc j s : EvalQuotient K), monoClass_mem⟩, ?_⟩
      apply Subtype.ext
      show (monoFc b d : EvalQuotient K) * (monoFc j s : EvalQuotient K) =
        (monoFc a c : EvalQuotient K)
      rw [ff_monomial_quotient_mul]
      apply (ff_monomial_quotient_iff (K := K)
        (Nat.mul_le_mul hb hj) ha).mpr
      refine ⟨?_, fun _ => ?_⟩
      · rw [hsb', inv_pow, hdt, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero a ht), mul_one]
      · show b * j ≡ a [MOD Fintype.card K - 1]
        exact hja.symm
    -- y ∈ xS：`a·j ≡ b` 可解 + `u = t` 直接
    have hymem : ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
        x * s = y := by
      have hdvd : a.gcd (Fintype.card K - 1) ∣ b :=
        hgcd.symm ▸ Nat.gcd_dvd_left b _
      obtain ⟨j, hj, hjb⟩ := modEq_mul_solvable_of_gcd_dvd
        (Nat.le_sub_one_of_lt Fintype.one_lt_card) hdvd
      refine ⟨⟨(monoFc j t : EvalQuotient K), monoClass_mem⟩, ?_⟩
      apply Subtype.ext
      show (monoFc a c : EvalQuotient K) * (monoFc j t : EvalQuotient K) =
        (monoFc b d : EvalQuotient K)
      rw [ff_monomial_quotient_mul]
      apply (ff_monomial_quotient_iff (K := K)
        (Nat.mul_le_mul ha hj) hb).mpr
      exact ⟨hdt.symm, fun _ => hjb.symm⟩
    -- 成员 ⟹ 集合包含：`z ∈ yS ⟹ zS ⊆ yS`（右理想闭包）
    apply Set.Subset.antisymm
    · rintro q ⟨s, hsq⟩
      obtain ⟨s₀, hs₀⟩ := hxmem
      exact ⟨s₀ * s, by rw [← mul_assoc, hs₀]; exact hsq⟩
    · rintro q ⟨s, hsq⟩
      obtain ⟨s₀, hs₀⟩ := hymem
      exact ⟨s₀ * s, by rw [← mul_assoc, hs₀]; exact hsq⟩

end Fugue
