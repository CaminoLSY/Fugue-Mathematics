  
                                        
                                      

                                  
                                          
                                        
                                          
                        
                                           
                               
                                    
                       
  

import Fugue.Theorem.FFMonomialIdealOrder
import Mathlib

namespace Fugue

open Polynomial

/-- **线性同余可解性**：`gcd(a,m) ∣ b` ⟹
`∃ c ≥ 1, b ≡ a·c (mod m)`。Bezout
`Int.gcd_eq_gcd_ab` 在 `ZMod m` 中取像得
`a·gcdA ≡ gcd`；乘 `b/gcd` 得 `a·(gcdA·b/gcd) ≡ b`；
ZMod 见证取 `.val` 落回 ℕ，若为零（即 `m ∣ b`）
改取 `c = m`。 -/
theorem modEq_mul_solvable_of_gcd_dvd {a b m : ℕ} (hm : 1 ≤ m)
    (h : a.gcd m ∣ b) :
    ∃ c : ℕ, 1 ≤ c ∧ b ≡ a * c [MOD m] := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  set k := b / a.gcd m with hk
  have hbk : a.gcd m * k = b := Nat.mul_div_cancel' h
  -- ZMod m 中：gcd = a·gcdA（m·gcdB 项消失）
  have egcd : (a.gcd m : ZMod m) =
      (a : ZMod m) * ((Int.gcdA a m : ℤ) : ZMod m) := by
    have hb := Int.gcd_eq_gcd_ab a m
    have hc := congrArg (Int.cast (R := ZMod m)) hb
    push_cast at hc
    rw [ZMod.natCast_self, zero_mul, add_zero] at hc
    exact hc
  -- 故 b = gcd·k = a·(gcdA·k)
  have eb : (b : ZMod m) =
      (a : ZMod m) * (((Int.gcdA a m : ℤ) : ZMod m) * (k : ZMod m)) := by
    have hc : ((a.gcd m * k : ℕ) : ZMod m) = (b : ZMod m) :=
      congrArg (Nat.cast (R := ZMod m)) hbk
    push_cast at hc
    rw [egcd, mul_assoc] at hc
    exact hc.symm
  set c₀ := (((Int.gcdA a m : ℤ) : ZMod m) * (k : ZMod m)).val with hc₀
  have hc₀cast : ((c₀ : ℕ) : ZMod m) =
      ((Int.gcdA a m : ℤ) : ZMod m) * (k : ZMod m) :=
    ZMod.natCast_rightInverse _
  have hmod : ((a * c₀ : ℕ) : ZMod m) = (b : ZMod m) := by
    rw [Nat.cast_mul, hc₀cast]
    exact eb.symm
  rcases eq_or_ne c₀ 0 with hz | hz
  · -- c₀ = 0：则 b ≡ 0，取 c = m
    refine ⟨m, hm, ?_⟩
    have hbm : m ∣ b := by
      have hb0 : (b : ZMod m) = 0 := by
        rw [← hmod, hz, mul_zero, Nat.cast_zero]
      have : b ≡ 0 [MOD m] :=
        (ZMod.natCast_eq_natCast_iff b 0 m).mp (by simpa using hb0)
      exact Nat.modEq_zero_iff_dvd.mp this
    exact (Nat.modEq_zero_iff_dvd.mpr hbm).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m a)).symm
  · exact ⟨c₀, Nat.one_le_iff_ne_zero.mpr hz,
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod |>.symm⟩

variable {K : Type*} [Field K] [Fintype K]

/-- **gcd 相等 ⟹ 主理想相等**（J-等价反向）：
`gcd(a,m) = gcd(b,m)` 时两边互相整除——`g ∣ a` 且
`g ∣ b`，可解性引理各给见证。 -/
theorem posPrincipalIdeal_eq_of_gcd_eq {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (h : a.gcd (Fintype.card K - 1) = b.gcd (Fintype.card K - 1)) :
    posPrincipalIdeal (K := K) a = posPrincipalIdeal (K := K) b := by
  have hm : 1 ≤ Fintype.card K - 1 :=
    Nat.le_sub_one_of_lt Fintype.one_lt_card
  apply (posPrincipalIdeal_eq_iff ha hb).mpr
  constructor
  · obtain ⟨c, hc, hmod⟩ := modEq_mul_solvable_of_gcd_dvd hm
      (h ▸ Nat.gcd_dvd_left a (Fintype.card K - 1))
    exact ⟨c, hc, hmod⟩
  · obtain ⟨c, hc, hmod⟩ := modEq_mul_solvable_of_gcd_dvd hm
      (h.symm ▸ Nat.gcd_dvd_left b (Fintype.card K - 1))
    exact ⟨c, hc, hmod⟩

/-- **J-等价 ⟺ gcd 相等**（双向判别合流）。 -/
theorem posPrincipalIdeal_eq_iff_gcd_eq {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    posPrincipalIdeal (K := K) a = posPrincipalIdeal (K := K) b ↔
      a.gcd (Fintype.card K - 1) = b.gcd (Fintype.card K - 1) :=
  ⟨gcd_eq_of_posPrincipalIdeal_eq ha hb,
    posPrincipalIdeal_eq_of_gcd_eq ha hb⟩

/-- **典范因子代表**：每个 J-类含唯一的 `N−1` 因子
`gcd(a, N−1)`——`gcd(gcd(a,m), m) = gcd(a,m)` 配合
双向判别即得。故 J-类格 ≅ `N−1` 的因子格。 -/
theorem posPrincipalIdeal_eq_gcd {a : ℕ} (ha : 1 ≤ a) :
    posPrincipalIdeal (K := K) a =
      posPrincipalIdeal (K := K) (a.gcd (Fintype.card K - 1)) := by
  have ha' : a ≠ 0 := Nat.ne_of_gt ha
  have hg : 1 ≤ a.gcd (Fintype.card K - 1) :=
    Nat.pos_of_ne_zero (fun h0 =>
      ha' (Nat.gcd_eq_zero_iff.mp h0).1)
  apply posPrincipalIdeal_eq_of_gcd_eq ha hg
  exact (Nat.gcd_eq_left (Nat.gcd_dvd_right a _)).symm

end Fugue
