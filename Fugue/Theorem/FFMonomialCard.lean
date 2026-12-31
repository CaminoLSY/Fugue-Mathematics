  
                                     
                

                                         
                                
                                       

                                                  

                             
                  
                                         

                                    
                                         
                                    
                           
  

import Fugue.Theorem.MonomialCardBound
import Fugue.Theorem.MonomialSummary
import Mathlib

namespace Fugue

open Polynomial

section

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- **正规形**：商半群的每个元素都是单项式类 `⟦c·X^d⟧`
（`c = 0`、`d = 0` 不排除——分类在三块分解中处理）。 -/
lemma ff_monomial_normal
    (g : quotientSemigroup (monomialFamily (K := K))) :
    ∃ c : K, ∃ d : ℕ,
      g.1 = (monoFc d c : (evalCon K).Quotient) := by
  obtain ⟨a, ha, hmk⟩ := Subsemigroup.mem_map.mp g.2
  have H : ∃ c d, ((a : PolyComp K) : (evalCon K).Quotient) =
      ((monoFc d c : PolyComp K) : (evalCon K).Quotient) := by
    clear hmk
    induction ha using Subsemigroup.closure_induction with
    | mem x hx =>
        obtain ⟨⟨c, d⟩, rfl⟩ := hx
        exact ⟨c, d, rfl⟩
    | mul x y _hx _hy ihx ihy =>
        obtain ⟨c₁, e₁, h1⟩ := ihx
        obtain ⟨c₂, e₂, h2⟩ := ihy
        refine ⟨c₁ * c₂ ^ e₁, e₁ * e₂, ?_⟩
        rw [Con.coe_mul, h1, h2, ff_monomial_quotient_mul]
  obtain ⟨c, d, hcd⟩ := H
  have hga : g.1 = ((a : PolyComp K) : (evalCon K).Quotient) := hmk.symm
  exact ⟨c, d, hga.trans hcd⟩

/-- **商类的三块索引**：`none` ↦ 零类、`some (c, none)` ↦
非零常数类 `⟦C c⟧`、`some (c, some r)` ↦ `⟦c·X^{r+1}⟧`
（`r ∈ Fin (N−1)` 是 `a ≥ 1` 指数模 `N−1` 的全部剩余）。 -/
private noncomputable def cardIdx :
    Option (Kˣ × Option (Fin (Fintype.card K - 1))) →
      quotientSemigroup (monomialFamily (K := K))
  | none => ⟨(monoFc 1 (0 : K) : (evalCon K).Quotient), monoClass_mem⟩
  | some (c, none) =>
      ⟨(monoFc 0 (c : K) : (evalCon K).Quotient), monoClass_mem⟩
  | some (c, some r) =>
      ⟨(monoFc (r.val + 1) (c : K) : (evalCon K).Quotient), monoClass_mem⟩

private lemma cardIdx_val_none :
    (cardIdx (K := K) none).val =
      (monoFc 1 (0 : K) : (evalCon K).Quotient) := rfl

private lemma cardIdx_val_const (c : Kˣ) :
    (cardIdx (K := K) (some (c, none))).val =
      (monoFc 0 (c : K) : (evalCon K).Quotient) := rfl

private lemma cardIdx_val_pos (c : Kˣ)
    (r : Fin (Fintype.card K - 1)) :
    (cardIdx (K := K) (some (c, some r))).val =
      (monoFc (r.val + 1) (c : K) : (evalCon K).Quotient) := rfl

omit [Fintype K] in
/-- `monoFc` 的 0 点求值：常数类读出系数、正指数类读出 0。 -/
private lemma evalCon_zero {a b : ℕ} {c d : K}
    (h : evalCon K (monoFc a c) (monoFc b d)) :
    c * 0 ^ a = d * 0 ^ b := by
  have h0 := h 0
  simpa [PolyComp.eval, monoFc, eval_monomial] using h0

/-- `cardIdx` 单射：三块间逐情形排除——零类/常数类由
0 点求值区分（常数类给 `c ≠ 0`、正指数类给 0），
正指数类间由双坐标分类给 `c = d ∧ r = s`。 -/
private lemma cardIdx_injective :
    Function.Injective (cardIdx (K := K)) := by
  intro x y h
  rcases x with _ | ⟨c, xi⟩ <;> rcases y with _ | ⟨d, yi⟩
  · rfl
  · rcases yi with _ | s
    · exfalso
      have hc := congrArg Subtype.val h
      rw [cardIdx_val_none, cardIdx_val_const] at hc
      have hev := evalCon_zero ((Con.eq (evalCon K)).mp hc)
      simp at hev
      exact d.ne_zero hev.symm
    · exfalso
      have hc := congrArg Subtype.val h
      rw [cardIdx_val_none, cardIdx_val_pos] at hc
      exact d.ne_zero ((ff_monomial_quotient_iff (K := K) le_rfl
        (Nat.le_add_left _ _)).mp hc).1.symm
  · rcases xi with _ | r
    · exfalso
      have hc := congrArg Subtype.val h
      rw [cardIdx_val_const, cardIdx_val_none] at hc
      have hev := evalCon_zero ((Con.eq (evalCon K)).mp hc)
      simp at hev
    · exfalso
      have hc := congrArg Subtype.val h
      rw [cardIdx_val_pos, cardIdx_val_none] at hc
      exact c.ne_zero ((ff_monomial_quotient_iff (K := K)
        (Nat.le_add_left _ _) le_rfl).mp hc).1
  · rcases xi with _ | r
    · rcases yi with _ | s
      · -- const vs const：0 点求值读出 c = d
        have hc := congrArg Subtype.val h
        rw [cardIdx_val_const, cardIdx_val_const] at hc
        have hev := evalCon_zero ((Con.eq (evalCon K)).mp hc)
        simp at hev
        have hcd : c = d := Units.ext hev
        subst hcd; rfl
      · -- const vs pos：0 点求值给 ↑c = 0
        exfalso
        have hc := congrArg Subtype.val h
        rw [cardIdx_val_const, cardIdx_val_pos] at hc
        have hev := evalCon_zero ((Con.eq (evalCon K)).mp hc)
        simp at hev
    · rcases yi with _ | s
      · -- pos vs const：0 点求值给 0 = ↑d
        exfalso
        have hc := congrArg Subtype.val h
        rw [cardIdx_val_pos, cardIdx_val_const] at hc
        have hev := evalCon_zero ((Con.eq (evalCon K)).mp hc)
        simp at hev
        exact d.ne_zero hev.symm
      · -- pos vs pos：双坐标分类
        have hc := congrArg Subtype.val h
        rw [cardIdx_val_pos, cardIdx_val_pos] at hc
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

/-- `cardIdx` 满射：正规形三分——`c = 0` 归零类、
`c ≠ 0 ∧ d = 0` 归常数类、`c ≠ 0 ∧ d ≥ 1` 归正指数类
（`r = (d−1) % (N−1)` 经 `mod_modEq` 给出同余）。 -/
private lemma cardIdx_surjective :
    Function.Surjective (cardIdx (K := K)) := by
  intro g
  classical
  obtain ⟨c, d, hcd⟩ := ff_monomial_normal g
  by_cases hc : c = 0
  · refine ⟨none, Subtype.ext ?_⟩
    rw [cardIdx_val_none, hcd, hc]
    apply (Con.eq (evalCon K)).mpr
    intro t
    simp [PolyComp.eval, monoFc]
  · by_cases hd : d = 0
    · have hu : ((Units.mk0 c hc : Kˣ) : K) = c := rfl
      refine ⟨some (Units.mk0 c hc, none), Subtype.ext ?_⟩
      rw [cardIdx_val_const, hu, hcd, hd]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      have hN : 2 ≤ Fintype.card K := Fintype.one_lt_card
      let r : Fin (Fintype.card K - 1) :=
        ⟨(d - 1) % (Fintype.card K - 1), Nat.mod_lt _ (by omega)⟩
      refine ⟨some (Units.mk0 c hc, some r), Subtype.ext ?_⟩
      rw [cardIdx_val_pos, hcd]
      apply (ff_monomial_quotient_iff (K := K)
        (Nat.le_add_left _ _) hd1).mpr
      refine ⟨rfl, fun _ => ?_⟩
      show (d - 1) % (Fintype.card K - 1) + 1 ≡ d
        [MOD Fintype.card K - 1]
      have h := (Nat.mod_modEq (d - 1) (Fintype.card K - 1)).add_right 1
      rwa [Nat.sub_add_cancel hd1] at h

/-- **单项式 eval-商精确基数**：`|quotientSemigroup| =
(N−1)·N + 1`——`Option (Kˣ × Option (Fin (N−1)))` 双射：
零类 `1` + 非零常数类 `N−1` + 正指数类 `(N−1)²`。
`MonomialCardBound` 的下界 `(N−1)²+1` 由此精确化。 -/
theorem ff_monomial_quotient_card :
    Nat.card ↥(quotientSemigroup (monomialFamily (K := K))) =
      (Fintype.card K - 1) * Fintype.card K + 1 := by
  classical
  have : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  have h := Nat.card_congr (Equiv.ofBijective _
    ⟨cardIdx_injective (K := K), cardIdx_surjective (K := K)⟩)
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_prod, Fintype.card_units, Fintype.card_option,
    Fintype.card_fin]
  have hN : 1 ≤ Fintype.card K := Fintype.one_lt_card.le
  rw [Nat.sub_add_cancel hN]

end

                                             
                            
                                               
                                        
                    
theorem monomial_summary_min_dim {p : ℕ} [Fact p.Prime] :
    (∀ {D : ℕ} (_S : FiniteSegmentSummary
        (monomialFamily (K := ZMod p)) D), 2 ≤ D) ∧
      Nonempty (FiniteSegmentSummary
        (monomialFamily (K := ZMod p)) 2) := by
  refine ⟨?_, ⟨monomialSummary⟩⟩
  intro D S
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hbound := quotient_count_bound (P := monomialFamily) S
  have hcard := ff_monomial_quotient_card (K := ZMod p)
  rw [ZMod.card p] at hcard
  rw [hcard] at hbound
  by_contra hD
  have hD' : D ≤ 1 := by omega
  have hpow : p ^ D ≤ p ^ 1 := Nat.pow_le_pow_right (by omega) hD'
  rw [pow_one] at hpow
  have hpp : p ≤ (p - 1) * p := by
    have h := Nat.mul_le_mul (show 1 ≤ p - 1 by omega) (le_refl p)
    rwa [one_mul] at h
  have : (p - 1) * p + 1 ≤ p := hbound.trans hpow
  omega

end Fugue
