  
                                                         
                                   
                                
          

     
                                               
                                          
                                                 
        
                                         
                                                    
                        
                                           
                                               
                                       
  

import Fugue.Theorem.FFMonomialUnits
import Fugue.Theorem.FFMonomialJClass
import Fugue.Theorem.FFMonomialCount
import Mathlib

namespace Fugue

open Polynomial

section NatLemmas

/-- `p^n ≡ 1 (mod p^n − 1)`（p ≥ 2）。 -/
theorem pow_self_modEq_sub_pow {p n : ℕ} (hp : 1 < p) :
    p ^ n ≡ 1 [MOD p ^ n - 1] := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
  have h0 : p ^ n - 1 ≡ 0 [MOD p ^ n - 1] :=
    Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h1 := h0.add_right 1
  rw [Nat.sub_add_cancel hpn] at h1
  simpa using h1

/-- **Frobenius 模幂判一**：`p^j ≡ 1 (mod p^n − 1) ⟺ n ∣ j`
（p ≥ 2, n ≥ 1）——乘法阶 `ord_{p^n−1}(p) = n` 的初等形式。 -/
theorem pow_modEq_one_sub_pow_iff {p n j : ℕ} (hp : 1 < p) (hn : 0 < n) :
    p ^ j ≡ 1 [MOD p ^ n - 1] ↔ n ∣ j := by
  have hpm : p ^ n ≡ 1 [MOD p ^ n - 1] := pow_self_modEq_sub_pow hp
  constructor
  · intro h
    have hsplit : p ^ j ≡ p ^ (j % n) [MOD p ^ n - 1] := by
      have e : p ^ j = (p ^ n) ^ (j / n) * p ^ (j % n) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod j n]
      rw [e]
      simpa using (hpm.pow (j / n)).mul_right (p ^ (j % n))
    have hr1 : p ^ (j % n) ≡ 1 [MOD p ^ n - 1] := hsplit.symm.trans h
    have hrlt : j % n < n := Nat.mod_lt _ hn
    have hdvd : p ^ n - 1 ∣ p ^ (j % n) - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hr1.symm
    have hlt : p ^ (j % n) - 1 < p ^ n - 1 := by
      have h3 : p ^ (j % n) < p ^ n := Nat.pow_lt_pow_of_lt hp hrlt
      have h4 : 1 ≤ p ^ (j % n) := Nat.one_le_pow _ _ (by omega)
      omega
    have hz : p ^ (j % n) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have hpr : p ^ (j % n) = 1 := by
      have h4 : 1 ≤ p ^ (j % n) := Nat.one_le_pow _ _ (by omega)
      omega
    have hr0 : j % n = 0 := by
      rcases Nat.eq_zero_or_pos (j % n) with h0 | h0
      · exact h0
      · exfalso
        have hge : p ^ 1 ≤ p ^ (j % n) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_one] at hge
        omega
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    simpa using hpm.pow k

/-- `p` 与 `p^n − 1` 互素（p ≥ 2, n ≥ 1）。 -/
theorem coprime_pow_sub_one {p n : ℕ} (hp : 1 < p) (hn : 0 < n) :
    p.Coprime (p ^ n - 1) := by
  have h1pn : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega)
  have hcop : (p ^ n).Coprime (p ^ n - 1) :=
    (Nat.coprime_self_sub_right h1pn).mpr (Nat.coprime_one_right _)
  exact (Nat.coprime_pow_left_iff hn p _).mp hcop

/-- **Frobenius 模幂判等**：`p^i ≡ p^j (mod p^n − 1) ⟺ i ≡ j (mod n)`。 -/
theorem pow_modEq_pow_sub_pow_iff {p n i j : ℕ} (hp : 1 < p) (hn : 0 < n) :
    p ^ i ≡ p ^ j [MOD p ^ n - 1] ↔ i ≡ j [MOD n] := by
  have key : ∀ {i j : ℕ}, i ≤ j →
      (p ^ i ≡ p ^ j [MOD p ^ n - 1] ↔ i ≡ j [MOD n]) := by
    intro i j hij
    have hpm : p ^ n ≡ 1 [MOD p ^ n - 1] := pow_self_modEq_sub_pow hp
    constructor
    · intro h
      have hdvd : p ^ n - 1 ∣ p ^ j - p ^ i :=
        (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by omega) hij)).mp h
      have hje : p ^ j = p ^ i * p ^ (j - i) := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      have hfact : p ^ j - p ^ i = p ^ i * (p ^ (j - i) - 1) := by
        rw [hje, Nat.mul_sub_left_distrib, mul_one]
      rw [hfact] at hdvd
      have hdvd2 : p ^ n - 1 ∣ p ^ (j - i) - 1 :=
        ((coprime_pow_sub_one hp hn).symm.pow_right i).dvd_of_dvd_mul_left hdvd
      have hji' : n ∣ j - i := by
        have h9 : 1 ≤ p ^ (j - i) := Nat.one_le_pow _ _ (by omega)
        have h8 : p ^ (j - i) ≡ 1 [MOD p ^ n - 1] :=
          ((Nat.modEq_iff_dvd' h9).mpr hdvd2).symm
        exact (pow_modEq_one_sub_pow_iff hp hn).mp h8
      exact (Nat.modEq_iff_dvd' hij).mpr hji'
    · intro h
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hij).mp h
      have hje : j = i + n * t := by omega
      have h5 : p ^ j = p ^ i * (p ^ n) ^ t := by
        rw [hje, pow_add, pow_mul]
      rw [h5]
      simpa using ((hpm.pow t).mul_left (p ^ i)).symm
  rcases Nat.le_total i j with hij | hji
  · exact key hij
  · exact ⟨fun h => ((key hji).mp h.symm).symm,
           fun h => ((key hji).mpr h.symm).symm⟩
end NatLemmas

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- `⟦X⟧ = 1`：商幺半群的单位元（`monomial 1 1 = X`）。 -/
theorem monoFc_one_one :
    ((monoFc 1 (1 : K) : (evalCon K).Quotient)) = 1 := by
  rw [← Con.coe_one]
  congr 1

/-- `q = p^n`（p 素数）蕴含 `n ≥ 1`。 -/
theorem frobenius_exp_pos {p n : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exfalso
    rw [h0, pow_zero] at hcard
    have hN : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  · exact hpos

omit [Fintype K] in
/-- **Frobenius 幂公式**：`⟦X^p⟧^j = ⟦X^{p^j}⟧`——
复合幂对应指数幂（`monomial` 复合闭式归纳）。 -/
theorem frobenius_pow {p : ℕ} (j : ℕ) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ j =
      ((monoFc (p ^ j) (1 : K) : (evalCon K).Quotient)) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact monoFc_one_one.symm
  | succ j ih =>
    rw [pow_succ, ih, ff_monomial_quotient_mul,
      show p ^ j * p = p ^ (j + 1) from (pow_succ p j).symm]
    simp

/-- **Frobenius 商类的 Z/n 参数化**：`⟦X^{p^i}⟧ = ⟦X^{p^j}⟧`
⟺ `i ≡ j (mod n)`（q = p^n）——Frobenius 类恰共 n 个互异元。 -/
theorem frobenius_class_eq_iff {p n i j : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc (p ^ i) (1 : K) : (evalCon K).Quotient)) =
      ((monoFc (p ^ j) (1 : K) : (evalCon K).Quotient)) ↔
      i ≡ j [MOD n] := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [ff_monomial_quotient_iff (Nat.one_le_pow i p (by omega))
    (Nat.one_le_pow j p (by omega)), hcard]
  constructor
  · rintro ⟨_, hmod⟩
    exact (pow_modEq_pow_sub_pow_iff hp hn).mp (hmod one_ne_zero)
  · intro h
    exact ⟨rfl, fun _ => (pow_modEq_pow_sub_pow_iff hp hn).mpr h⟩

/-- **Frobenius 幂判一**：`⟦X^p⟧^j = 1 ⟺ n ∣ j`。 -/
theorem frobenius_pow_eq_one_iff {p n j : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ j = 1 ↔ n ∣ j := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [frobenius_pow, ← monoFc_one_one,
    ff_monomial_quotient_iff (Nat.one_le_pow j p (by omega)) le_rfl, hcard]
  constructor
  · rintro ⟨_, hmod⟩
    exact (pow_modEq_one_sub_pow_iff hp hn).mp (hmod one_ne_zero)
  · intro h
    exact ⟨rfl, fun _ => (pow_modEq_one_sub_pow_iff hp hn).mpr h⟩

/-- **Frobenius 幂判等**：`⟦X^p⟧^i = ⟦X^p⟧^j ⟺ i ≡ j (mod n)`。 -/
theorem frobenius_pow_eq_pow_iff {p n i j : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ i =
      ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ j ↔ i ≡ j [MOD n] := by
  rw [frobenius_pow, frobenius_pow, frobenius_class_eq_iff hcard]

/-- **Frobenius 元是单位**：`⟦X^p⟧ ∈ J_1`（gcd(p, q−1) = 1）。 -/
theorem frobenius_isUnit {p n : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    IsUnit ((monoFc p (1 : K) : (evalCon K).Quotient)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [ff_monomial_isUnit_iff one_ne_zero (show 1 ≤ p by omega), hcard]
  exact coprime_pow_sub_one hp hn

/-- **Frobenius 元的阶**：`orderOf ⟦X^p⟧ = n`（q = p^n）——
商半群单位群内阶恰为扩张次数的元素，即 `Gal(𝔽_{p^n}/𝔽_p) ≅ Z/n`
在半群层的投影。 -/
theorem frobenius_orderOf {p n : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    orderOf ((monoFc p (1 : K) : (evalCon K).Quotient)) = n := by
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [orderOf_eq_iff hn]
  refine ⟨(frobenius_pow_eq_one_iff hcard).mpr dvd_rfl, ?_⟩
  intro j hjn hj0 h
  rw [frobenius_pow_eq_one_iff hcard] at h
  exact absurd (Nat.le_of_dvd hj0 h) (by omega)

                                        

                                          
                                                    
                                     
                                              
                                   
                                  
                         

/-- `m ∣ a·t ⟺ m/gcd(a,m) ∣ t`——gcd 归约消去公共因子。 -/
theorem dvd_mul_iff_div_gcd_dvd {m a t : ℕ} (hg : 0 < a.gcd m) :
    m ∣ a * t ↔ m / a.gcd m ∣ t := by
  have hgm : a.gcd m ∣ m := Nat.gcd_dvd_right a m
  have hga : a.gcd m ∣ a := Nat.gcd_dvd_left a m
  constructor
  · rintro ⟨w, hw⟩
    have hw2 : a.gcd m * ((a / a.gcd m) * t) =
        a.gcd m * ((m / a.gcd m) * w) := by
      have e1 : a.gcd m * ((a / a.gcd m) * t) = a * t := by
        rw [← mul_assoc, Nat.mul_comm (a.gcd m) (a / a.gcd m),
          Nat.div_mul_cancel hga]
      have e2 : a.gcd m * ((m / a.gcd m) * w) = m * w := by
        rw [← mul_assoc, Nat.mul_comm (a.gcd m) (m / a.gcd m),
          Nat.div_mul_cancel hgm]
      rw [e1, e2, hw]
    have hw3 : (a / a.gcd m) * t = (m / a.gcd m) * w :=
      Nat.eq_of_mul_eq_mul_left hg hw2
    have hd : m / a.gcd m ∣ (a / a.gcd m) * t := ⟨w, hw3⟩
    exact (Nat.coprime_comm.mp
      (Nat.coprime_div_gcd_div_gcd hg)).dvd_of_dvd_mul_left hd
  · rintro ⟨w, hw⟩
    refine ⟨(a / a.gcd m) * w, ?_⟩
    calc a * t = a * ((m / a.gcd m) * w) := by rw [hw]
    _ = (a / a.gcd m) * a.gcd m * ((m / a.gcd m) * w) := by
        rw [Nat.div_mul_cancel hga]
    _ = (m / a.gcd m) * a.gcd m * ((a / a.gcd m) * w) := by ring
    _ = m * ((a / a.gcd m) * w) := by rw [Nat.div_mul_cancel hgm]

/-- `p·a ≡ a (mod m) ⟺ m/gcd(a,m) ∣ p−1`（p ≥ 1）——
Frobenius 指数分量稳定子的整除形式。 -/
theorem modEq_mul_self_iff_div_gcd_dvd {m a p : ℕ} (hp : 1 ≤ p)
    (hg : 0 < a.gcd m) :
    p * a ≡ a [MOD m] ↔ m / a.gcd m ∣ p - 1 := by
  have hle : a ≤ p * a := by
    calc a = a * 1 := (mul_one a).symm
    _ ≤ a * p := Nat.mul_le_mul_left a hp
    _ = p * a := mul_comm a p
  have hkey : p * a - a = a * (p - 1) := by
    rw [mul_comm p a, Nat.mul_sub_left_distrib, mul_one]
  constructor
  · intro h
    have h2 := (Nat.modEq_iff_dvd' hle).mp h.symm
    rw [hkey] at h2
    exact (dvd_mul_iff_div_gcd_dvd hg).mp h2
  · intro h
    have hdvd : m ∣ a * (p - 1) := (dvd_mul_iff_div_gcd_dvd hg).mpr h
    rw [← hkey] at hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm

omit [Fintype K] in
/-- **Frobenius 左平移闭式**：`⟦X^p⟧·⟦cX^a⟧ = ⟦c^p·X^{pa}⟧`——
系数方向域 Frobenius `c ↦ c^p`，指数方向 `a ↦ p·a`。 -/
theorem frobenius_mul_monoFc {p a : ℕ} (c : K) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) *
      ((monoFc a c : (evalCon K).Quotient)) =
      ((monoFc (p * a) (c ^ p) : (evalCon K).Quotient)) := by
  rw [ff_monomial_quotient_mul]
  simp

omit [Fintype K] in
/-- **Frobenius 迭代平移**：`⟦X^p⟧^j·⟦cX^a⟧ = ⟦c^{p^j}·X^{p^j·a}⟧`。 -/
theorem frobenius_translate_pow {p : ℕ} (j a : ℕ) (c : K) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ j *
      ((monoFc a c : (evalCon K).Quotient)) =
      ((monoFc (p ^ j * a) (c ^ p ^ j) : (evalCon K).Quotient)) := by
  rw [frobenius_pow, ff_monomial_quotient_mul]
  simp

/-- **Frobenius 保持 J-层**：`gcd(p·a, m) = gcd(a, m)`
（`gcd(p, m) = 1` 即 `Coprime.gcd_mul_left_cancel`）。 -/
theorem frobenius_gcd_invariant {p n a : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    (p * a).gcd (Fintype.card K - 1) = a.gcd (Fintype.card K - 1) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [hcard]
  exact (coprime_pow_sub_one hp hn).gcd_mul_left_cancel a

/-- **Frobenius 保持主理想/J-类**：
`posPrincipalIdeal (p·a) = posPrincipalIdeal a`。 -/
theorem frobenius_posPrincipalIdeal {p n a : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) (ha : 1 ≤ a) :
    posPrincipalIdeal (K := K) (p * a) = posPrincipalIdeal (K := K) a := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpa : 1 ≤ p * a := Nat.mul_pos (by omega) ha
  exact posPrincipalIdeal_eq_of_gcd_eq hpa ha (frobenius_gcd_invariant hcard)

/-- **Frobenius 轨道稳定子判据**：`⟦X^p⟧^j·⟦cX^a⟧ = ⟦cX^a⟧`
⟺ `c^{p^j} = c ∧ (m/gcd(a,m)) ∣ p^j − 1`——指数分量轨道阶为
`ord_{m/g}(p)`（n 的因子）；系数分量固定当且仅当 c 落在
`𝔽_{p^j} ∩ K` 子域。 -/
theorem frobenius_translate_fix_iff {p n a j : ℕ} [Fact p.Prime] {c : K}
    (hcard : Fintype.card K = p ^ n) (hc : c ≠ 0) (ha : 1 ≤ a) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ j *
      ((monoFc a c : (evalCon K).Quotient)) =
        ((monoFc a c : (evalCon K).Quotient)) ↔
      c ^ (p ^ j) = c ∧
        (Fintype.card K - 1) / (a.gcd (Fintype.card K - 1)) ∣ p ^ j - 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  have hpa : 1 ≤ p ^ j * a :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) ha
  rw [frobenius_translate_pow,
    ff_monomial_quotient_iff hpa ha, hcard]
  have hg : 0 < a.gcd (p ^ n - 1) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact (modEq_mul_self_iff_div_gcd_dvd
      (Nat.one_le_pow _ _ (by omega)) hg).mp (h2 (pow_ne_zero _ hc))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun _ => ?_⟩
    exact (modEq_mul_self_iff_div_gcd_dvd
      (Nat.one_le_pow _ _ (by omega)) hg).mpr h2

/-- **Frobenius 逆元**：`⟦X^{p^{n−1}}⟧ = ⟦X^p⟧⁻¹`
（`⟦X^p⟧^{n−1}·⟦X^p⟧ = ⟦X^p⟧^n = 1`——`p^n ≡ 1` 的商层化身）。 -/
theorem frobenius_inv {p n : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) *
        ((monoFc (p ^ (n - 1)) (1 : K) : (evalCon K).Quotient)) = 1 ∧
      ((monoFc (p ^ (n - 1)) (1 : K) : (evalCon K).Quotient)) *
        ((monoFc p (1 : K) : (evalCon K).Quotient)) = 1 := by
  have hn : 0 < n := frobenius_exp_pos hcard
  have h1 : ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ n = 1 :=
    (frobenius_pow_eq_one_iff hcard).mpr dvd_rfl
  constructor
  · rw [← frobenius_pow (n - 1), ← pow_succ', Nat.sub_add_cancel hn]
    exact h1
  · rw [← frobenius_pow (n - 1), ← pow_succ, Nat.sub_add_cancel hn]
    exact h1

/-- **Frobenius 共轭 = 系数 Galois**：
`⟦X^p⟧·⟦cX^a⟧·⟦X^{p^{n−1}}⟧ = ⟦c^p X^a⟧`——
以 Frobenius 类作共轭，固定指数、对系数施加域 Frobenius `c ↦ c^p`。
`Gal(𝔽_{p^n}/𝔽_p)` 的生成元在商半群层实现为**内**自同构。 -/
theorem frobenius_conjugate {p n a : ℕ} [Fact p.Prime] {c : K}
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) *
        ((monoFc a c : (evalCon K).Quotient)) *
        ((monoFc (p ^ (n - 1)) (1 : K) : (evalCon K).Quotient)) =
      ((monoFc a (c ^ p) : (evalCon K).Quotient)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [frobenius_mul_monoFc, ff_monomial_quotient_mul]
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0; simp
  · have hexp : p * a * p ^ (n - 1) = p ^ n * a := by
      have h1 : p * p ^ (n - 1) = p ^ n := by
        rw [← pow_succ' p (n - 1), Nat.sub_add_cancel hn]
      calc p * a * p ^ (n - 1) = p * p ^ (n - 1) * a := by ring
        _ = p ^ n * a := by rw [h1]
    rw [hexp]
    simp only [one_pow, mul_one]
    rw [ff_monomial_quotient_iff
      (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) hpos) hpos, hcard]
    exact ⟨rfl, fun _ => by
      simpa using (pow_self_modEq_sub_pow hp).mul_right a⟩

/-- **Frobenius 共轭迭代**：`⟦X^p⟧^j` 的共轭 = `c ↦ c^{p^j}`
——第 j 个 Galois 幂的内实现（`p^{nj}·a ≡ a` 因 `p^n ≡ 1`）。 -/
theorem frobenius_conjugate_pow {p n a j : ℕ} [Fact p.Prime] {c : K}
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ j *
        ((monoFc a c : (evalCon K).Quotient)) *
        ((monoFc (p ^ (n - 1)) (1 : K) : (evalCon K).Quotient)) ^ j =
      ((monoFc a (c ^ (p ^ j)) : (evalCon K).Quotient)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hn : 0 < n := frobenius_exp_pos hcard
  rw [frobenius_pow, frobenius_pow, frobenius_mul_monoFc,
    ff_monomial_quotient_mul]
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0; simp
  · have hkey : p ^ j * (p ^ (n - 1)) ^ j = (p ^ n) ^ j := by
      rw [← mul_pow, ← pow_succ' p (n - 1), Nat.sub_add_cancel hn]
    have hExp : p ^ j * a * (p ^ (n - 1)) ^ j ≡ a [MOD p ^ n - 1] := by
      have hmod : (p ^ n) ^ j ≡ 1 [MOD p ^ n - 1] := by
        simpa using (pow_self_modEq_sub_pow hp).pow j
      have e : p ^ j * a * (p ^ (n - 1)) ^ j =
          a * (p ^ j * (p ^ (n - 1)) ^ j) := by ring
      rw [e, hkey]
      simpa using hmod.mul_left a
    simp only [one_pow, mul_one]
    rw [ff_monomial_quotient_iff
      (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) hpos)
        (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega)))) hpos, hcard]
    exact ⟨rfl, fun _ => hExp⟩

/-- **Frobenius 共轭的 n 次幂 = 恒等**：
`⟦X^p⟧^n·⟦cX^a⟧·⟦X^{p^{n−1}}⟧^n = ⟦cX^a⟧`
——域 Frobenius 基本定理 `x^{p^n} = x` 的商层见证。 -/
theorem frobenius_conjugate_pow_self {p n a : ℕ} [Fact p.Prime] {c : K}
    (hcard : Fintype.card K = p ^ n) :
    ((monoFc p (1 : K) : (evalCon K).Quotient)) ^ n *
        ((monoFc a c : (evalCon K).Quotient)) *
        ((monoFc (p ^ (n - 1)) (1 : K) : (evalCon K).Quotient)) ^ n =
      ((monoFc a c : (evalCon K).Quotient)) := by
  rw [frobenius_conjugate_pow hcard]
  have hc : c ^ (p ^ n) = c := by
    rw [← hcard]; exact FiniteField.pow_card c
  rw [hc]

/-- **系数 Frobenius 不动点谱 = 子域计数**：
`#{c : K | c^{p^j} = c} = p^{gcd(j,n)}`——
`c^{p^j} = c ⟺ c = 0 ∨ c^{p^j−1} = 1`；单位群中
`x^{p^j−1} = 1` 的解数为 `gcd(p^j−1, m)`
（`pow_ker_card_eq_gcd`），由 gcd-Mersenne
恒等式 `gcd(p^j−1, p^n−1) = p^{gcd(j,n)}−1` 得总数 `p^{gcd(j,n)}`。
几何读法：不动点集正是子域 `𝔽_{p^{gcd(j,n)}} ⊆ K`——
共轭轨道 (T-03) 在系数方向上的长度即 `deg_{𝔽_p} c`。 -/
theorem frobenius_fixed_card {p n j : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p ^ n) :
    Nat.card {c : K // c ^ (p ^ j) = c} = p ^ Nat.gcd j n := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
  have hexp : p ^ j = p ^ j - 1 + 1 := (Nat.sub_add_cancel hpj).symm
  have key : ∀ x : K, x ≠ 0 → (x ^ (p ^ j) = x ↔ x ^ (p ^ j - 1) = 1) := by
    intro x hx
    have hxp : x ^ (p ^ j) = x ^ (p ^ j - 1) * x := by
      conv_lhs => rw [hexp]
      rw [pow_succ]
    rw [hxp]
    constructor
    · intro h
      exact mul_right_cancel₀ hx (h.trans (one_mul x).symm)
    · intro h; rw [h, one_mul]
  have hsub : Nat.card {c : K // c ^ (p ^ j) = c} =
      (Finset.univ.filter fun c : K => c ^ (p ^ j) = c).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by
      simp [Finset.mem_filter])
  have hzero : (0 : K) ∈ Finset.univ.filter
      (fun c : K => c ^ (p ^ j) = c) := by
    simp [zero_pow (pow_ne_zero j (by omega : p ≠ 0))]
  have hST : ((Finset.univ.filter fun c : K => c ^ (p ^ j) = c).erase 0).card =
      (Finset.univ.filter fun u : Kˣ => u ^ (p ^ j - 1) = 1).card := by
    refine Finset.card_bij (fun c hc => Units.mk0 c ?_) ?_ ?_ ?_
    · exact (Finset.mem_erase.mp hc).1
    · intro c hc
      have hcf : c ^ (p ^ j) = c :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Units.ext
      simpa using (key c (Finset.mem_erase.mp hc).1).mp hcf
    · intro a₁ h₁ a₂ h₂ hEq
      have hv := congrArg Units.val hEq
      simpa using hv
    · intro u hu
      have hu' : u ^ (p ^ j - 1) = 1 := (Finset.mem_filter.mp hu).2
      have hv : (u : K) ^ (p ^ j - 1) = 1 := by
        have h1 := congrArg Units.val hu'
        simpa using h1
      refine ⟨u.1, ?_, Units.mk0_val u _⟩
      rw [Finset.mem_erase]
      exact ⟨Units.ne_zero u, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hexp, pow_succ, hv, one_mul]⟩⟩
  have hker : (Finset.univ.filter fun u : Kˣ => u ^ (p ^ j - 1) = 1).card =
      Nat.card ↥((powMonoidHom (p ^ j - 1) : Kˣ →* Kˣ).ker) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        MonoidHom.mem_ker, powMonoidHom_apply])
  rw [hsub, ← Finset.card_erase_add_one hzero, hST, hker,
    pow_ker_card_eq_gcd, hcard, Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))

/-- `ord_d(p)`：`p` 模 `d` 的乘法阶——`(ZMod d)ˣ` 中
`unitOfCoprime p` 的阶（`gcd(p,d) = 1`）。 -/
noncomputable def frobOrderOf (p d : ℕ) (h : Nat.Coprime p d) : ℕ :=
  orderOf (ZMod.unitOfCoprime p h)

/-- **`d | p^j − 1 ⟺ ord_d(p) | j`**——`ord_d(p)` 为 `(ZMod d)ˣ` 中
`unitOfCoprime p` 的阶（`gcd(p,d) = 1`）。把"指数稳定条件"
转写为"乘法阶整除"的桥。 -/
theorem frobOrderOf_dvd_iff {p j d : ℕ} (hp : 1 ≤ p)
    (hcop : Nat.Coprime p d) :
    d ∣ p ^ j - 1 ↔ frobOrderOf p d hcop ∣ j := by
  unfold frobOrderOf
  rw [orderOf_dvd_iff_pow_eq_one]
  calc d ∣ p ^ j - 1
      ↔ (p ^ j ≡ 1 [MOD d]) :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow j p hp)).symm.trans Nat.ModEq.comm
    _ ↔ ((p : ZMod d) ^ j = 1) := by
        rw [← Nat.cast_pow]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).symm.trans
          (by rw [Nat.cast_one])
    _ ↔ (((ZMod.unitOfCoprime p hcop : (ZMod d)ˣ) : ZMod d) ^ j = 1) := by
        rw [ZMod.coe_unitOfCoprime]
    _ ↔ ((ZMod.unitOfCoprime p hcop : (ZMod d)ˣ) ^ j = 1) := by
        constructor
        · intro h
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          exact h
        · intro h
          rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

omit [Fintype K] in
/-- **单位 Frobenius 不动 ⟺ 阶整除**：`c^{p^j} = c ⟺ orderOf c | p^j − 1`
（`c ≠ 0`，乘法阶 `orderOf` 于 `Kˣ`；对任意域成立）。 -/
theorem frobenius_fixed_units_iff {p j : ℕ} (hp : 1 < p) {c : K}
    (hc : c ≠ 0) :
    c ^ (p ^ j) = c ↔ orderOf (Units.mk0 c hc) ∣ p ^ j - 1 := by
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
  have hxp : c ^ (p ^ j) = c ^ (p ^ j - 1) * c := by
    conv_lhs => rw [← Nat.sub_add_cancel hpj]
    rw [pow_succ]
  constructor
  · intro h
    have hv : c ^ (p ^ j - 1) = 1 := by
      rw [hxp] at h
      exact mul_right_cancel₀ hc (h.trans (one_mul c).symm)
    exact orderOf_dvd_of_pow_eq_one (Units.ext (by
      simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using hv))
  · intro h
    have hu : (Units.mk0 c hc) ^ (p ^ j - 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h
    have hv : c ^ (p ^ j - 1) = 1 := by
      have h1 := congrArg Units.val hu
      simpa [Units.val_pow_eq_pow_val, Units.val_mk0] using h1
    rw [hxp, hv, one_mul]

/-- **Frobenius 轨道周期 = lcm 公式**：
`⟦X^p⟧^j·⟦cX^a⟧ = ⟦cX^a⟧` 的解集恰为
`lcm(ord_{ord(c)}(p), ord_{m/g}(p))` 的倍数——
系数方向 `c^{p^j}=c ⟺ ord(c) | p^j−1` 与指数方向
`(m/g) | p^j−1` 同时成立当且仅当 `j` 是两者乘法阶的
公倍数。 -/
theorem frobenius_orbit_period_iff {p n a j : ℕ} [Fact p.Prime] {c : K}
    (hcard : Fintype.card K = p ^ n) (hc : c ≠ 0) (ha : 1 ≤ a) :
    (monoFc p (1 : K) : (evalCon K).Quotient) ^ j *
        (monoFc a c : (evalCon K).Quotient) = monoFc a c ↔
      Nat.lcm
        (frobOrderOf p (orderOf (Units.mk0 c hc))
          (let horder : orderOf (Units.mk0 c hc) ∣ Fintype.card K - 1 := by
            have h1 := orderOf_dvd_natCard (Units.mk0 c hc)
            rwa [Nat.card_units, Nat.card_eq_fintype_card] at h1
           let hfield : Nat.Coprime p (Fintype.card K - 1) := by
            rw [hcard]
            exact coprime_pow_sub_one (Fact.out : p.Prime).one_lt
              (frobenius_exp_pos hcard)
           Nat.Coprime.of_dvd_right horder hfield))
        (frobOrderOf p ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))
          (Nat.Coprime.of_dvd_right
            ⟨a.gcd _, (Nat.div_mul_cancel
              (Nat.gcd_dvd_right a _)).symm⟩
            (by rw [hcard]
                exact coprime_pow_sub_one (Fact.out : p.Prime).one_lt
                  (frobenius_exp_pos hcard)))) ∣ j := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [frobenius_translate_fix_iff hcard hc ha,
    frobenius_fixed_units_iff hp hc,
    frobOrderOf_dvd_iff (by omega) _,
    frobOrderOf_dvd_iff (by omega) _]
  exact lcm_dvd_iff.symm

end Fugue
