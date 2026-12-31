  
                                            
                                     
                                                        

                          
                                              
                                 
                                   
                                         

   
                                            
                                       
                                                         
                                                
                                       
  

import Fugue.Theorem.MonomialMul
import Mathlib

namespace Fugue

open Polynomial

section

variable {K : Type*} [Field K] [Fintype K]

/-- **Fermat 周期**（全有限域）：`t^a = t^{r_a}`，
`r_a = (a−1)%(N−1)+1 ∈ {1,…,N−1}`——`t^{N−1} = 1`
（`t≠0`）+ `t=0` 由指数 ≥1 兜住。 -/
theorem ff_pow_period (t : K) (a : ℕ) (ha : 1 ≤ a) :
    t ^ a = t ^ ((a - 1) % (Fintype.card K - 1) + 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_pow (by omega : a ≠ 0),
      zero_pow (by omega : (a - 1) % (Fintype.card K - 1) + 1 ≠ 0)]
  · have hf : t ^ (Fintype.card K - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one t ht
    have hsplit : a = (a - 1) + 1 := by omega
    have hdiv : a - 1 = (Fintype.card K - 1) *
        ((a - 1) / (Fintype.card K - 1)) + (a - 1) % (Fintype.card K - 1) :=
      (Nat.div_add_mod (a - 1) (Fintype.card K - 1)).symm
    conv_lhs => rw [hsplit, pow_add, pow_one, hdiv, pow_add, pow_mul, hf,
      one_pow, one_mul]
    rw [pow_succ]

/-- **有限域恒等判别**：次数 < N 的多项式由全部 N 点
取值唯一决定（`card_roots'` 界）。 -/
theorem ff_eq_of_forall_eval_eq {f g : Polynomial K}
    (hf : f.natDegree < Fintype.card K)
    (hg : g.natDegree < Fintype.card K)
    (h : ∀ t : K, f.eval t = g.eval t) : f = g := by
  classical
  by_contra hne
  have hfg : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hle : (Finset.univ : Finset K).val ≤ (f - g).roots := by
    rw [Multiset.le_iff_count]
    intro t
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ t)]
    exact Multiset.count_pos.mpr ((Polynomial.mem_roots hfg).mpr
      (by rw [Polynomial.IsRoot.def, eval_sub, h t, sub_self]))
  have hcard : (Finset.univ : Finset K).card ≤ Multiset.card (f - g).roots :=
    Multiset.card_le_card hle
  rw [Finset.card_univ] at hcard
  have hle' : Multiset.card (f - g).roots ≤ (f - g).natDegree :=
    Polynomial.card_roots' _
  have hnd : (f - g).natDegree < Fintype.card K :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hf hg)
  omega

/-- `monomial a c` 的 `PolyComp` 包装（域泛型）。 -/
noncomputable def monoFc (a : ℕ) (c : K) : PolyComp K :=
  monomial a c

private lemma monoFc_eval (a : ℕ) (c t : K) (ha : 1 ≤ a) :
    PolyComp.eval (monoFc a c) t = c * t ^ ((a - 1) % (Fintype.card K - 1) + 1) := by
  show Polynomial.eval t (monomial a c) = _
  rw [eval_monomial, ff_pow_period t a ha]

/-- **双坐标 eval-分类**（全有限域）：`c·X^a ~ d·X^b` ⟺
`c = d ∧ (c ≠ 0 → a ≡ b (mod N−1))`。 -/
theorem ff_monomial_evalCon_iff {a b : ℕ} {c d : K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalCon K (monoFc a c) (monoFc b d) ↔
      c = d ∧ (c ≠ 0 → a ≡ b [MOD Fintype.card K - 1]) := by
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  have hr_pos : ∀ e : ℕ, 1 ≤ e →
      (e - 1) % (Fintype.card K - 1) + 1 < Fintype.card K := by
    intro e _he
    have hlt : (e - 1) % (Fintype.card K - 1) < Fintype.card K - 1 :=
      Nat.mod_lt _ (by omega)
    omega
  constructor
  · intro hab
    have hpoly : monomial ((a - 1) % (Fintype.card K - 1) + 1) c =
        monomial ((b - 1) % (Fintype.card K - 1) + 1) d := by
      apply ff_eq_of_forall_eval_eq
      · exact lt_of_le_of_lt (natDegree_monomial_le c) (hr_pos a ha)
      · exact lt_of_le_of_lt (natDegree_monomial_le d) (hr_pos b hb)
      · intro t
        rw [eval_monomial, eval_monomial, ← monoFc_eval a c t ha,
          ← monoFc_eval b d t hb]
        exact hab t
    rcases monomial_eq_monomial_iff.mp hpoly with h | h
    · refine ⟨h.2, fun _ => ?_⟩
      have hsub : (a - 1) ≡ (b - 1) [MOD Fintype.card K - 1] := by
        show (a - 1) % (Fintype.card K - 1) =
          (b - 1) % (Fintype.card K - 1); omega
      have := hsub.add_right 1
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
    · exact ⟨h.1.trans h.2.symm, fun hc => absurd h.1 hc⟩
  · rintro ⟨hcd, hmod⟩ t
    rw [monoFc_eval a c t ha, monoFc_eval b d t hb, hcd]
    by_cases hc : c = 0
    · have hd0 : d = 0 := hcd ▸ hc
      rw [hd0, zero_mul, zero_mul]
    · have hab : a ≡ b [MOD Fintype.card K - 1] := hmod hc
      have hsub : (a - 1) ≡ (b - 1) [MOD Fintype.card K - 1] :=
        hab.sub' (iff_of_true ha hb) (Nat.ModEq.refl _)
      have hm : (a - 1) % (Fintype.card K - 1) =
        (b - 1) % (Fintype.card K - 1) := hsub
      rw [hm]

/-- **双坐标商类分类**（全有限域）：`⟦c·X^a⟧ = ⟦d·X^b⟧`
⟺ `c = d ∧ (c ≠ 0 → a ≡ b (mod N−1))`。
`ZMod p` 版即 `N = p` 特例；𝔽_{p^k} 完全覆盖。 -/
theorem ff_monomial_quotient_iff {a b : ℕ} {c d : K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((monoFc a c : (evalCon K).Quotient) =
      (monoFc b d : (evalCon K).Quotient)) ↔
      c = d ∧ (c ≠ 0 → a ≡ b [MOD Fintype.card K - 1]) := by
  rw [Con.eq (evalCon K)]
  exact ff_monomial_evalCon_iff ha hb

omit [Fintype K] in
/-- **商类乘法闭式**（域泛型）：半直积律
`⟦c·X^a⟧·⟦d·X^b⟧ = ⟦c·d^a·X^{ab}⟧` 与域无关。 -/
theorem ff_monomial_quotient_mul {a b : ℕ} {c d : K} :
    ((monoFc a c : (evalCon K).Quotient)) *
      ((monoFc b d : (evalCon K).Quotient)) =
      ((monoFc (a * b) (c * d ^ a) : (evalCon K).Quotient)) := by
  rw [← Con.coe_mul]
  congr 1
  show (monomial a c).comp (monomial b d) = monomial (a * b) (c * d ^ a)
  rw [monomial_comp, monomial_pow, mul_comm b a, C_mul_monomial]

end

end Fugue
