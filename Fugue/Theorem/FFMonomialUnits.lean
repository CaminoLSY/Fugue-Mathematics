/-
FFMonomialUnits：单项式商类的**可逆元刻画**——
`⟦c·X^a⟧`（`c ≠ 0, a ≥ 1`）是 `EvalQuotient K` 幺半群
单位 ⟺ `a.Coprime (N−1)`（`N = Fintype.card K`）。

数学内容：
- （⟹）`⟦cX^a⟧` 有逆 `⟦g⟧` ⟹ `∀t, c·(g t)^a = t`——
  `t ↦ t^a` 在 `Kˣ` 上满射；取循环生成元 `ζ`，
  `u = g(ζ)·g(1)⁻¹` 满足 `u^a = ζ`——`orderOf` 论证：
  `N−1 = orderOf(u^a) = orderOf u / gcd(orderOf u, a)`
  且 `orderOf u ∣ N−1` ⟹ `gcd(N−1, a) = 1`。
- （⟸）`gcd(a, N−1) = 1` ⟹ Bezout：`a·b ≡ 1`（经
  `ZMod.unitOfCoprime`）；`d = c^{-b}` 使
  `c·d^a = c^{1-ab} = 1`（`orderOf | N−1` +
  `pow_eq_pow_iff_modEq`）——`⟦dX^b⟧` 是双侧逆。

商半群群核的第一块：非零单项式类中恰以与 `N−1`
互素指数者构成单位群（≅ `Kˣ ⋊ (Z/(N−1))ˣ` 的
半直积群——`MulEquiv` 打包待续）。
-/

import Fugue.Theorem.FFMonomialSpectrum
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **单项式商类可逆 ⟺ 指数与 `N−1` 互素**。 -/
theorem ff_monomial_isUnit_iff {a : ℕ} {c : K} (hc : c ≠ 0) (ha : 1 ≤ a) :
    IsUnit ((monoFc a c : (evalCon K).Quotient)) ↔
      a.Coprime (Fintype.card K - 1) := by
  classical
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  constructor
  · -- （⟹）逆存在 ⟹ t ↦ t^a 在 Kˣ 上满射 ⟹ orderOf 论证
    intro hu
    rcases isUnit_iff_exists.mp hu with ⟨q, h1, _h2⟩
    induction q using Quotient.ind with
    | _ g =>
      change ((monoFc a c : (evalCon K).Quotient)) *
        ((g : (evalCon K).Quotient)) = 1 at h1
      rw [← Con.coe_mul] at h1
      have hev := (Con.eq (evalCon K)).mp h1
      -- 逐点：c·(g t)^a = t
      have hpt : ∀ t : K, c * (PolyComp.eval g t) ^ a = t := by
        intro t
        have ht := hev t
        rw [PolyComp.eval_mul] at ht
        have e1 : PolyComp.eval (monoFc a c) (PolyComp.eval g t) =
            c * (PolyComp.eval g t) ^ a := by
          show Polynomial.eval (PolyComp.eval g t) (monomial a c) = _
          rw [eval_monomial]
        rw [e1] at ht
        have h1t : PolyComp.eval (1 : PolyComp K) t = t := Polynomial.eval_X
        rwa [h1t] at ht
      -- t ≠ 0 ⟹ g t ≠ 0
      have hgne : ∀ t : K, t ≠ 0 → PolyComp.eval g t ≠ 0 := by
        intro t ht hge
        have h := hpt t
        rw [hge, zero_pow (by omega : a ≠ 0), mul_zero] at h
        exact ht h.symm
      -- 循环生成元 ζ：u = g(ζ)·g(1)⁻¹，u^a = ζ
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
      have horder : orderOf ζ = Fintype.card K - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units,
          Nat.card_eq_fintype_card]
      set u : Kˣ := Units.mk0 (PolyComp.eval g ↑ζ) (hgne _ ζ.ne_zero) /
        Units.mk0 (PolyComp.eval g 1) (hgne _ one_ne_zero) with hu_def
      have hu_pow : u ^ a = ζ := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, hu_def, Units.val_div_eq_div_val]
        have e1 := hpt ↑ζ
        have e2 := hpt 1
        show (PolyComp.eval g ↑ζ / PolyComp.eval g 1) ^ a = ↑ζ
        rw [div_pow]
        rw [div_eq_iff (pow_ne_zero a (hgne _ one_ne_zero))]
        have h2 : c * (↑ζ * (PolyComp.eval g 1) ^ a) = ↑ζ := by
          rw [← mul_assoc, mul_comm c ↑ζ, mul_assoc, e2, mul_one]
        exact mul_left_cancel₀ hc (by rw [h2, e1])
      -- orderOf 论证：(N−1)·gcd = orderOf u ≤ N−1 ⟹ gcd = 1
      have h1o : orderOf u ∣ Fintype.card K - 1 := by
        have := orderOf_dvd_card (x := u)
        rwa [Fintype.card_units] at this
      have hle : orderOf u ≤ Fintype.card K - 1 :=
        Nat.le_of_dvd (by omega) h1o
      have h2o : orderOf (u ^ a) = Fintype.card K - 1 := by
        rw [hu_pow]; exact horder
      rw [orderOf_pow] at h2o
      have hdvd : Nat.gcd (orderOf u) a ∣ orderOf u := Nat.gcd_dvd_left _ _
      have hmul := Nat.div_mul_cancel hdvd
      rw [h2o] at hmul
      have hpos : 0 < Nat.gcd (orderOf u) a :=
        Nat.gcd_pos_iff.mpr (Or.inr (by omega : 0 < a))
      have hg1 : Nat.gcd (orderOf u) a = 1 := by
        by_contra hg2
        have hg2' : 2 ≤ Nat.gcd (orderOf u) a := by omega
        have hge : (Fintype.card K - 1) * 2 ≤
            (Fintype.card K - 1) * Nat.gcd (orderOf u) a :=
          Nat.mul_le_mul le_rfl hg2'
        rw [← hmul] at hle
        omega
      have hod : orderOf u = Fintype.card K - 1 := by
        rw [hg1, mul_one] at hmul
        exact hmul.symm
      rw [hod] at hg1
      show Nat.gcd a (Fintype.card K - 1) = 1
      rw [Nat.gcd_comm]; exact hg1
  · -- （⟸）Bezout 逆构造：b = u⁻¹.val（0 时取 N−1），d = c⁻ᵇ
    intro hco
    have hN' : NeZero (Fintype.card K - 1) := ⟨by omega⟩
    set u := ZMod.unitOfCoprime a hco with hu
    set b₀ := ((u⁻¹ : (ZMod (Fintype.card K - 1))ˣ) :
      ZMod (Fintype.card K - 1)).val
    have hz : ((a * b₀ : ℕ) : ZMod (Fintype.card K - 1)) = 1 := by
      rw [Nat.cast_mul]
      have ha' : (a : ZMod (Fintype.card K - 1)) =
          ((u : (ZMod (Fintype.card K - 1))ˣ) :
            ZMod (Fintype.card K - 1)) :=
        (ZMod.coe_unitOfCoprime a hco).symm
      have hb' : (b₀ : ZMod (Fintype.card K - 1)) =
          ((u⁻¹ : (ZMod (Fintype.card K - 1))ˣ) :
            ZMod (Fintype.card K - 1)) :=
        ZMod.natCast_zmod_val _
      rw [ha', hb']
      exact u.mul_inv
    have hab0 : a * b₀ ≡ 1 [MOD Fintype.card K - 1] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast hz)
    -- b ≥ 1 修正（b₀ = 0 ⟺ N = 2 时取 N−1）
    set b := if b₀ = 0 then Fintype.card K - 1 else b₀ with hb
    have hb_ge : 1 ≤ b := by
      rw [hb]; split <;> omega
    have hb0lt : b₀ < Fintype.card K - 1 := ZMod.val_lt _
    have hbb : b ≡ b₀ [MOD Fintype.card K - 1] := by
      rw [hb]
      by_cases h0 : b₀ = 0
      · rw [ite_eq_left h0]
        show (Fintype.card K - 1) % (Fintype.card K - 1) =
          b₀ % (Fintype.card K - 1)
        rw [Nat.mod_self, Nat.mod_eq_of_lt hb0lt]
        exact h0.symm
      · rw [ite_eq_right h0]
    have hab : a * b ≡ 1 [MOD Fintype.card K - 1] :=
      ((Nat.ModEq.refl a).mul hbb).trans hab0
    -- d = c⁻ᵇ 的双侧逆
    set cK : Kˣ := Units.mk0 c hc with hcK
    set d : K := ((cK⁻¹ ^ b : Kˣ) : K) with hd
    have hdne : d ≠ 0 := by
      rw [hd]
      exact Units.ne_zero _
    refine isUnit_iff_exists.mpr
      ⟨(monoFc b d : (evalCon K).Quotient), ?_, ?_⟩
    · -- ⟦cX^a⟧·⟦dX^b⟧ = ⟦X⟧：系数 c·d^a = 1，指数 ab ≡ 1
      rw [ff_monomial_quotient_mul]
      have hcd : c * d ^ a = 1 := by
        have hpow : ((cK⁻¹ ^ b : Kˣ) ^ a : Kˣ) = cK⁻¹ := by
          have h1 : (cK⁻¹ ^ b : Kˣ) ^ a = cK⁻¹ ^ (b * a) := by
            rw [← pow_mul]
          rw [h1]
          have hmod' : b * a ≡ 1 [MOD orderOf (cK⁻¹ : Kˣ)] := by
            have hdvd : orderOf (cK⁻¹ : Kˣ) ∣ Fintype.card K - 1 := by
              have ho := orderOf_dvd_card (x := (cK⁻¹ : Kˣ))
              rwa [Fintype.card_units] at ho
            have hba : b * a ≡ 1 [MOD Fintype.card K - 1] := by
              rw [Nat.mul_comm]; exact hab
            exact hba.of_dvd hdvd
          have := (pow_eq_pow_iff_modEq (x := (cK⁻¹ : Kˣ))
            (n := b * a) (m := 1)).mpr hmod'
          rwa [pow_one] at this
        have h2 : (cK * (cK⁻¹ ^ b : Kˣ) ^ a : Kˣ) = 1 := by
          rw [hpow, mul_inv_cancel]
        have h3 : ((cK * (cK⁻¹ ^ b : Kˣ) ^ a : Kˣ) : K) = 1 := by
          rw [h2, Units.val_one]
        have h4 : ((cK * (cK⁻¹ ^ b : Kˣ) ^ a : Kˣ) : K) =
            c * d ^ a := by
          rw [Units.val_mul, Units.val_pow_eq_pow_val]
          show (↑cK) * (↑(cK⁻¹ ^ b)) ^ a = c * d ^ a
          rw [Units.val_pow_eq_pow_val]
          show (↑cK) * ((↑(cK⁻¹ : Kˣ)) ^ b) ^ a = c * d ^ a
          rw [Units.val_inv_eq_inv_val]
          rfl
        rw [← h4]; exact h3
      show ((monoFc (a * b) (c * d ^ a) : (evalCon K).Quotient)) =
        (1 : (evalCon K).Quotient)
      rw [hcd]
      have hcl : ((monoFc (K := K) (a * b) 1 : (evalCon K).Quotient)) =
          ((monoFc (K := K) 1 1 : (evalCon K).Quotient)) :=
        (ff_monomial_quotient_iff (K := K)
          (Nat.mul_le_mul ha hb_ge) le_rfl).mpr ⟨rfl, fun _ => hab⟩
      show ((monoFc (K := K) (a * b) 1 : (evalCon K).Quotient)) = 1
      have h11 : (1 : (evalCon K).Quotient) =
          ((monoFc (K := K) 1 1 : (evalCon K).Quotient)) := rfl
      rw [h11]; exact hcl
    · -- ⟦dX^b⟧·⟦cX^a⟧ = ⟦X⟧：系数 d·c^b = 1，指数 ba ≡ 1
      rw [ff_monomial_quotient_mul]
      have hdc : d * c ^ b = 1 := by
        have h2 : ((cK⁻¹ ^ b : Kˣ) * cK ^ b : Kˣ) = 1 := by
          rw [← mul_pow, inv_mul_cancel, one_pow]
        have h3 : (((cK⁻¹ ^ b : Kˣ) * cK ^ b : Kˣ) : K) = 1 := by
          rw [h2, Units.val_one]
        have h4 : (((cK⁻¹ ^ b : Kˣ) * cK ^ b : Kˣ) : K) =
            d * c ^ b := by
          rw [Units.val_mul, Units.val_pow_eq_pow_val,
            Units.val_pow_eq_pow_val]
          rfl
        rw [← h4]; exact h3
      show ((monoFc (b * a) (d * c ^ b) : (evalCon K).Quotient)) =
        (1 : (evalCon K).Quotient)
      rw [hdc]
      have hba : b * a ≡ 1 [MOD Fintype.card K - 1] := by
        rw [Nat.mul_comm]; exact hab
      have hcl : ((monoFc (K := K) (b * a) 1 : (evalCon K).Quotient)) =
          ((monoFc (K := K) 1 1 : (evalCon K).Quotient)) :=
        (ff_monomial_quotient_iff (K := K)
          (Nat.mul_le_mul hb_ge ha) le_rfl).mpr ⟨rfl, fun _ => hba⟩
      show ((monoFc (K := K) (b * a) 1 : (evalCon K).Quotient)) = 1
      have h11 : (1 : (evalCon K).Quotient) =
          ((monoFc (K := K) 1 1 : (evalCon K).Quotient)) := rfl
      rw [h11]; exact hcl

end Fugue
