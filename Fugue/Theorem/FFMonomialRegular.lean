  
                                  

                              
                          
                                 
                              
                              
                                  
                                     
                                         
                              
                                     
                                    
                                         

                               
                                          

                                        
  

import Fugue.Theorem.FFMonomialIdempotent
import Mathlib

namespace Fugue

open Polynomial

/-- **线性同余可解性的正向**：`b ≡ a·c (mod m)` ⟹
`gcd(a,m) ∣ b`。`gcd | a·c`（`gcd | a`）且
`gcd | m`，`(a·c)%m ≡ 0` 沿 `ModEq.of_dvd` 传递，
再由 `b = b%m + m·(b/m)` 全加法收束。 -/
theorem gcd_dvd_of_modEq_mul {a b c m : ℕ}
    (h : b ≡ a * c [MOD m]) : a.gcd m ∣ b := by
  have hgm : a.gcd m ∣ m := Nat.gcd_dvd_right a m
  have h1 : a * c ≡ 0 [MOD a.gcd m] :=
    Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) c)
  have h2 : (a * c) % m ≡ 0 [MOD a.gcd m] :=
    ((Nat.mod_modEq (a * c) m).of_dvd hgm).trans h1
  have h3 : b % m ≡ 0 [MOD a.gcd m] := by
    rwa [← h] at h2
  have hbm : a.gcd m ∣ b % m := Nat.modEq_zero_iff_dvd.mp h3
  have hx : b = b % m + m * (b / m) := (Nat.mod_add_div b m).symm
  rw [hx]
  exact dvd_add hbm (dvd_mul_of_dvd_left hgm (b / m))

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- **常数类全正则**：`⟦Cc⟧·y·⟦Cc⟧ = ⟦Cc⟧`——
左零律两次（任意 `y`，取 `y = ⟦Cc⟧` 即可；
任意域成立）。 -/
theorem monomial_const_regular (c : K) (q : EvalQuotient K) :
    (monoFc 0 c : EvalQuotient K) * q *
        (monoFc 0 c : EvalQuotient K) =
      (monoFc 0 c : EvalQuotient K) := by
  rw [monomial_const_left_zero, monomial_const_left_zero]

/-- **正指数正则 iff**：`∃ y ∈ S, x·y·x = x` ⟺
`gcd(a², N−1) = gcd(a, N−1)`。
⟹：`y` 为常数则 `xyx` 落常数（两点求值矛盾）；
`y = ⟦dX^b⟧` 则指数同余 `a²b ≡ a` 可解，
`gcd_dvd_of_modEq_mul` + 反向 trivial 得 gcd 等。
⟸：`gcd(a²,m)|a` 时可解性引理取 `a ≡ a²b`（`b≥1`），
见证 `y = ⟦(c^b)⁻¹·X^b⟧`——`d^a = c^{−ab}` 使系数
`c^{1+ab}·c^{−ab} = c` 配平。 -/
theorem monomial_pos_regular_iff {a : ℕ} {c : K} (ha : 1 ≤ a)
    (hc : c ≠ 0) :
    (∃ y : ↥(quotientSemigroup (monomialFamily (K := K))),
        (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K)))) * y *
          (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) =
        (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
          ↥(quotientSemigroup (monomialFamily (K := K))))) ↔
      (a * a).gcd (Fintype.card K - 1) =
        a.gcd (Fintype.card K - 1) := by
  constructor
  · rintro ⟨y, hy⟩
    have hsq : (monoFc a c : EvalQuotient K) * y.1 *
        (monoFc a c : EvalQuotient K) =
        (monoFc a c : EvalQuotient K) := congrArg Subtype.val hy
    rcases (mem_monomial_quotient_iff.mp y.2) with ⟨e, he⟩ |
      ⟨b, d, hb, hd, hyv⟩
    · -- y 常数：xyx 落常数，与正指数类矛盾（两点求值）
      exfalso
      rw [he, monomial_mul_const_eval, monomial_const_left_zero] at hsq
      have hcon := (Con.eq (evalCon K)).mp hsq
      have ha' : a ≠ 0 := Nat.ne_of_gt ha
      have e0 : evalClass ((monoFc a c : EvalQuotient K)) e = (0 : K) := by
        have h0 := hcon 0
        simpa [monoFc, PolyComp.eval, eval_monomial, ha'] using h0
      have e1 : evalClass ((monoFc a c : EvalQuotient K)) e = c := by
        have h1 := hcon 1
        simpa [monoFc, PolyComp.eval, eval_monomial, ha'] using h1
      exact hc (e1.symm.trans e0)
    · -- y 正指数：指数同余 ⇒ gcd(a²,m) | a ⇒ gcd 相等
      rw [hyv, ff_monomial_quotient_mul, ff_monomial_quotient_mul] at hsq
      have hcoef : c * d ^ a * c ^ (a * b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hc (pow_ne_zero a hd)) (pow_ne_zero _ hc)
      obtain ⟨_, hr⟩ := (ff_monomial_quotient_iff (K := K)
        (Nat.mul_le_mul (Nat.mul_le_mul ha hb) ha) ha).mp hsq
      have hab : a ≡ a * a * b [MOD Fintype.card K - 1] := by
        have hcomm : (a * b) * a = a * a * b := by ring
        have hr' := (hr hcoef).symm
        rwa [hcomm] at hr'
      have hdvd : (a * a).gcd (Fintype.card K - 1) ∣ a :=
        gcd_dvd_of_modEq_mul hab
      have h1 : (a * a).gcd (Fintype.card K - 1) ∣
          a.gcd (Fintype.card K - 1) :=
        Nat.dvd_gcd hdvd (Nat.gcd_dvd_right _ _)
      have h2 : a.gcd (Fintype.card K - 1) ∣
          (a * a).gcd (Fintype.card K - 1) :=
        Nat.dvd_gcd
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a _) a)
          (Nat.gcd_dvd_right a _)
      exact Nat.dvd_antisymm h1 h2
  · intro hgcd
    have hdvd : (a * a).gcd (Fintype.card K - 1) ∣ a :=
      hgcd ▸ Nat.gcd_dvd_left a _
    obtain ⟨b, hb, hab⟩ := modEq_mul_solvable_of_gcd_dvd
      (Nat.le_sub_one_of_lt Fintype.one_lt_card) hdvd
    refine ⟨⟨(monoFc b ((c ^ b)⁻¹) : EvalQuotient K), monoClass_mem⟩, ?_⟩
    apply Subtype.ext
    show (monoFc a c : EvalQuotient K) *
        (monoFc b ((c ^ b)⁻¹) : EvalQuotient K) *
        (monoFc a c : EvalQuotient K) =
      (monoFc a c : EvalQuotient K)
    rw [ff_monomial_quotient_mul, ff_monomial_quotient_mul]
    apply (ff_monomial_quotient_iff (K := K)
      (Nat.mul_le_mul (Nat.mul_le_mul ha hb) ha) ha).mpr
    have hcomm : (a * b) * a = a * a * b := by ring
    refine ⟨?_, fun _ => ?_⟩
    · -- 系数：c·((c^b)⁻¹)^a·c^{ab} = c·(c^{ab})⁻¹·c^{ab} = c
      have hd' : ((c ^ b)⁻¹) ^ a = (c ^ (a * b))⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm b a]
      rw [hd', mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), mul_one]
    · have h2 := hab.symm
      rwa [← hcomm] at h2

/-- **商半群正则元全分类**：`q` 正则 ⟺ `q` 是常数类，
或 `q = ⟦cX^a⟧`（`c ≠ 0`，`a ≥ 1`）满足
`gcd(a², N−1) = gcd(a, N−1)`。
载体二分 + 两分支判定（`Subtype.ext` 桥接
`q.1 = ⟦…⟧` 与 `pos_regular_iff` 的字面元素）。 -/
theorem monomial_quotient_regular_iff
    (q : ↥(quotientSemigroup (monomialFamily (K := K)))) :
    (∃ y : ↥(quotientSemigroup (monomialFamily (K := K))),
        q * y * q = q) ↔
      (∃ c : K, q.1 = (monoFc 0 c : EvalQuotient K)) ∨
        (∃ a : ℕ, ∃ c : K, 1 ≤ a ∧ c ≠ 0 ∧
          q.1 = (monoFc a c : EvalQuotient K) ∧
          (a * a).gcd (Fintype.card K - 1) =
            a.gcd (Fintype.card K - 1)) := by
  constructor
  · rintro ⟨y, hy⟩
    rcases (mem_monomial_quotient_iff.mp q.2) with ⟨c, hc⟩ |
      ⟨a, c, ha, hcnz, hc⟩
    · exact Or.inl ⟨c, hc⟩
    · have hq : q = ⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :=
        Subtype.ext hc
      subst hq
      obtain hr := (monomial_pos_regular_iff (K := K) ha hcnz).mp
        ⟨y, hy⟩
      exact Or.inr ⟨a, c, ha, hcnz, hc, hr⟩
  · rintro (⟨c, hc⟩ | ⟨a, c, ha, hcnz, hc, hr⟩)
    · refine ⟨q, ?_⟩
      apply Subtype.ext
      change q.1 * q.1 * q.1 = q.1
      rw [hc]
      exact monomial_const_regular c _
    · have hq : q = ⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :=
        Subtype.ext hc
      subst hq
      exact (monomial_pos_regular_iff (K := K) ha hcnz).mpr hr

end Fugue
