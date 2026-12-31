  
                                                  

                                                  
                              

                                              
                                                 
                                                    
                               

                                     
                                                       
                                        

                                           
                       

                                           
                                             
    
  

import Fugue.Def.CompositionSemigroup
import Fugue.Theorem.FiniteCollapse
import Mathlib

namespace Fugue

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

private lemma hp_prime : Nat.Prime p := Fact.out
private lemma hp_pos : 0 < p := hp_prime.pos

/-- Frobenius 复合半群的正规形：元素皆 `X^{p^j} + C s`（`j ≥ 1`）。
乘法律是直积 `(j,s)·(k,t) = (j+k, s+t)`——`t^{p^j} = t`
（`ZMod.pow_card_pow`）使内层常数不被扭转。 -/
theorem frobenius_semigroup_form {g : PolyComp (ZMod p)}
    (hg : g ∈ compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    ∃ j : ℕ, ∃ s : ZMod p, 1 ≤ j ∧ g = X ^ (p ^ j) + C s := by
  induction hg using Subsemigroup.closure_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    exact ⟨1, a, le_rfl, by rw [pow_one]; rfl⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨j, s, hj, ha'⟩ := iha
    obtain ⟨k, t, hk, hb'⟩ := ihb
    refine ⟨j + k, s + t, le_trans hj (Nat.le_add_right j k), ?_⟩
    rw [ha', hb']
    show (X ^ (p ^ j) + C s : Polynomial (ZMod p)).comp (X ^ (p ^ k) + C t) = _
    rw [add_comp, X_pow_comp, C_comp, add_pow_char_pow, ← pow_mul, ← C_pow,
      ← pow_add, Nat.add_comm k j, ZMod.pow_card_pow, add_assoc, ← C_add,
      add_comm t s]
    rfl

namespace FrobeniusRep

/-- 从半群元提取的指数指标（由正规形选定）。 -/
noncomputable def idx (p : ℕ) [Fact p.Prime]
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) : ℕ :=
  (frobenius_semigroup_form g.2).choose

/-- 从半群元提取的常数移位。 -/
noncomputable def shift (p : ℕ) [Fact p.Prime]
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) : ZMod p :=
  (frobenius_semigroup_form g.2).choose_spec.choose

private lemma idx_ge_one
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    1 ≤ idx p g :=
  ((frobenius_semigroup_form g.2).choose_spec.choose_spec).1

lemma form
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    (g.1 : Polynomial (ZMod p)) = X ^ (p ^ idx p g) + C (shift p g) :=
  ((frobenius_semigroup_form g.2).choose_spec.choose_spec).2

/-- 正规形的唯一性：`j` 由 `p^j` 次项系数决定，`s` 由常数项决定。 -/
private lemma form_unique
    {g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))}
    {j : ℕ} {s : ZMod p} (_hj : 1 ≤ j)
    (hg : (g.1 : Polynomial (ZMod p)) = X ^ (p ^ j) + C s) :
    idx p g = j ∧ shift p g = s := by
  have hform := form g
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hpi : p ^ idx p g ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hp1 : p ≠ 1 := hp_prime.ne_one
  -- 两种正规形作为多项式相等
  have heq := hform.symm.trans hg
  -- p^j 次项系数比较
  have hcoeff : (X ^ (p ^ idx p g) + C (shift p g)).coeff (p ^ j) =
      (X ^ (p ^ j) + C s).coeff (p ^ j) :=
    congrArg (fun q => q.coeff (p ^ j)) heq
  simp only [coeff_add, coeff_X_pow, coeff_C] at hcoeff
  rw [ite_eq_right hpj, ite_eq_right hpj, add_zero, add_zero] at hcoeff
  -- hcoeff : (if p ^ j = p ^ idx p g then 1 else 0) = if True then 1 else 0
  change (if p ^ j = p ^ idx p g then (1 : ZMod p) else 0) = 1 at hcoeff
  have hpow : p ^ idx p g = p ^ j := by
    split_ifs at hcoeff with heq
    · exact heq.symm
    · exact absurd hcoeff zero_ne_one
  have hidx : idx p g = j := pow_right_injective₀ hp_pos hp1 hpow
  -- 常数项比较
  have hc0 : (X ^ (p ^ idx p g) + C (shift p g)).coeff 0 =
      (X ^ (p ^ j) + C s).coeff 0 :=
    congrArg (fun q => q.coeff 0) heq
  simp only [coeff_add, coeff_X_pow, coeff_C_zero] at hc0
  rw [ite_eq_right (Ne.symm hpi), ite_eq_right (Ne.symm hpj),
    zero_add, zero_add] at hc0
  -- hc0 : shift p g = s
  exact ⟨hidx, hc0⟩

/-- 乘法在正规形坐标上即直积加法。 -/
private lemma mul_form
    (g h : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    idx p (g * h) = idx p g + idx p h ∧ shift p (g * h) = shift p g + shift p h := by
  have hmul : ((g * h).1 : Polynomial (ZMod p)) =
      X ^ (p ^ (idx p g + idx p h)) + C (shift p g + shift p h) := by
    show Polynomial.comp (g.1 : Polynomial (ZMod p)) (h.1 : Polynomial (ZMod p)) = _
    rw [form g, form h]
    show Polynomial.comp (X ^ (p ^ idx p g) + C (shift p g))
        (X ^ (p ^ idx p h) + C (shift p h)) = _
    rw [add_comp, X_pow_comp, C_comp, add_pow_char_pow, ← pow_mul, ← C_pow,
      ← pow_add, Nat.add_comm (idx p h) (idx p g), ZMod.pow_card_pow,
      add_assoc, ← C_add, add_comm (shift p h) (shift p g)]
    rfl
  exact form_unique (le_trans (idx_ge_one g) (Nat.le_add_right _ _)) hmul

/-- `Fin p` 上的循环平移：`perm s k` 的下标为 `(k.val + s.val) % p`。 -/
private noncomputable def perm (p : ℕ) [Fact p.Prime] (s : ZMod p) (k : Fin p) :
    Fin p :=
  ⟨(k.val + s.val) % p, Nat.mod_lt _ hp_pos⟩

private lemma perm_comp (s t : ZMod p) (k : Fin p) :
    perm p (s + t) k = perm p s (perm p t k) := by
  have : NeZero p := ⟨hp_pos.ne'⟩
  apply Fin.ext
  show (k.val + (s + t).val) % p = ((k.val + t.val) % p + s.val) % p
  rw [ZMod.val_add, Nat.add_comm k.val ((s.val + t.val) % p), Nat.mod_add_mod,
    Nat.mod_add_mod]
  congr 1
  omega

/-- 表示作用：`(j,s)` 平移首坐标、置换 `Fin p` 坐标块。 -/
private noncomputable def act (p : ℕ) [Fact p.Prime]
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)))
    (v : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  Fin.cons (v 0 + (idx p g : ℝ)) (fun k : Fin p => Fin.tail v (perm p (shift p g) k))

private lemma act_eval_zero
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)))
    (v : Fin (p + 1) → ℝ) :
    act p g v 0 = v 0 + idx p g := by
  simp only [act, Fin.cons_zero]

private lemma act_eval_succ
    (g : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)))
    (v : Fin (p + 1) → ℝ) (k : Fin p) :
    act p g v k.succ = Fin.tail v (perm p (shift p g) k) := by
  simp only [act, Fin.cons_succ]

/-- Frobenius 复合半群的 `p+1` 维忠实表示。 -/
noncomputable def frobeniusRep (p : ℕ) [Fact p.Prime] :
    FaithfulRep (frobeniusP : ZMod p → Polynomial (ZMod p)) (p + 1) where
  toFun g := act p g
  map_mul g h := by
    funext v
    obtain ⟨hid, hsh⟩ := mul_form g h
    show act p (g * h) v = (act p g ∘ act p h) v
    rw [Function.comp_apply]
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [act_eval_zero, hid]
      push_cast
      ring
    | succ k =>
      simp only [act_eval_succ, hsh]
      show Fin.tail v (perm p (shift p g + shift p h) k) =
        Fin.tail (act p h v) (perm p (shift p g) k)
      have htail : Fin.tail (act p h v) =
          fun k' : Fin p => Fin.tail v (perm p (shift p h) k') := by
        funext k'
        show (act p h v) k'.succ = Fin.tail v (perm p (shift p h) k')
        exact act_eval_succ h v k'
      rw [htail]
      show Fin.tail v (perm p (shift p g + shift p h) k) =
        Fin.tail v (perm p (shift p h) (perm p (shift p g) k))
      rw [add_comm (shift p g) (shift p h), perm_comp]
  continuous g := by
    show Continuous (act p g)
    apply Continuous.finCons
    · exact (continuous_apply 0).add continuous_const
    · refine continuous_pi fun k => ?_
      show Continuous fun v : Fin (p + 1) → ℝ => v (perm p (shift p g) k).succ
      exact continuous_apply _
  injective := by
    intro g h hgh
    have hv : act p g (fun i : Fin (p + 1) => (i.val : ℝ)) =
        act p h (fun i : Fin (p + 1) => (i.val : ℝ)) := congrFun hgh _
    -- 首坐标读出指数指标
    have h0 := congrFun hv (0 : Fin (p + 1))
    simp only [act_eval_zero] at h0
    have hidx : idx p g = idx p h := by
      have e : ((0 : Fin (p + 1)).val : ℝ) + (idx p g : ℝ) =
          ((0 : Fin (p + 1)).val : ℝ) + (idx p h : ℝ) := h0
      simp at e
      exact_mod_cast e
    -- 第 0 个置换坐标读出 s.val
    have h1 := congrFun hv (Fin.succ (0 : Fin p))
    simp only [act_eval_succ, Fin.tail_def] at h1
    have hval : (perm p (shift p g) (0 : Fin p)).val =
        (perm p (shift p h) (0 : Fin p)).val := by
      have e : ((perm p (shift p g) (0 : Fin p)).succ.val : ℝ) =
          ((perm p (shift p h) (0 : Fin p)).succ.val : ℝ) := h1
      rw [Fin.val_succ, Fin.val_succ] at e
      push_cast at e
      have e' : ((perm p (shift p g) (0 : Fin p)).val : ℝ) =
          ((perm p (shift p h) (0 : Fin p)).val : ℝ) := by linarith
      exact_mod_cast e'
    have hz : ∀ s : ZMod p, (perm p s (0 : Fin p)).val = s.val := by
      intro s
      have : NeZero p := ⟨hp_pos.ne'⟩
      show ((0 : Fin p).val + s.val) % p = s.val
      rw [Fin.val_zero, zero_add, Nat.mod_eq_of_lt (ZMod.val_lt s)]
    have hsh : shift p g = shift p h := by
      have : NeZero p := ⟨hp_pos.ne'⟩
      apply ZMod.val_injective p
      rw [← hz (shift p g), ← hz (shift p h)]
      exact hval
    -- 由正规形回收多项式等式
    apply Subtype.ext
    show (g.1 : Polynomial (ZMod p)) = h.1
    rw [form g, form h, hidx, hsh]

end FrobeniusRep

end Fugue
