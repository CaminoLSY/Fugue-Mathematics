import Fugue.Def.FiniteFamily

   
                                           

                                                                    
                          

                                                       
                                             
                                     
                               
                                             
                                                    
                                                       
                                         

                              
                                                              
                                                              
                                                     
                                                      
                                                
  

namespace Fugue

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

/-- 折叠分解（泛型）：把折叠初值换成右复合因子。 -/
lemma finFoldl_comp {K : Type*} [Field K] (l : List (Polynomial K))
    (a : Polynomial K) :
    l.foldl (fun acc p => p.comp acc) a =
      (l.foldl (fun acc p => p.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (p.comp a), ih (p.comp X), comp_X, comp_assoc]

/-- 段映射拆头：`finψ_{m+1}(x) = finψ_m(tail x) ∘ P_{x_0}`。 -/
lemma finψ_cons {K : Type*} [Field K] {U : Type*} {P : U → Polynomial K}
    {m : ℕ} (x : Fin (m + 1) → U) :
    finψ P x = (finψ P (Fin.tail x)).comp (P (x 0)) := by
  have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
  have hof : (List.ofFn fun i => P (x i)) =
      P (x 0) :: (List.ofFn fun i => P (Fin.tail x i)) := by
    conv_lhs => rw [hx]
    rw [List.ofFn_comp', List.ofFn_cons, List.map_cons, ← List.ofFn_comp']
  calc finψ P x
        = (List.ofFn fun i => P (x i)).foldl (fun acc p => p.comp acc) X := rfl
      _ = (P (x 0) :: List.ofFn fun i => P (Fin.tail x i)).foldl
            (fun acc p => p.comp acc) X := by rw [hof]
      _ = ((List.ofFn fun i => P (Fin.tail x i)).foldl
            (fun acc p => p.comp acc) X).comp (P (x 0)) := by
          rw [List.foldl_cons]
          simp only [comp_X]
          exact finFoldl_comp _ _
      _ = (finψ P (Fin.tail x)).comp (P (x 0)) := rfl

namespace FiniteStepFamily

variable (F : FiniteStepFamily p)

/-- `finψ_m` 的次数为 `q^m`。 -/
lemma natDegree_finψ {m : ℕ} (x : Fin m → F.U) :
    (finψ F.P x).natDegree = F.q ^ m := by
  have hq2 := F.q_two_le
  have key : ∀ (l : List (Polynomial (ZMod p))) (a : Polynomial (ZMod p)),
      (∀ p ∈ l, p.natDegree = F.q) → 1 ≤ a.natDegree →
      (l.foldl (fun acc p => p.comp acc) a).natDegree = a.natDegree * F.q ^ l.length ∧
        (l.foldl (fun acc p => p.comp acc) a) ≠ 0 := by
    intro l
    induction l with
    | nil =>
      intro a _ ha
      refine ⟨by simp, fun h => ?_⟩
      simp only [List.foldl_nil] at h
      rw [h, natDegree_zero] at ha
      omega
    | cons p l ih =>
      intro a hl ha
      have hp : p.natDegree = F.q := hl p (by simp)
      have hp0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hp; omega
      have ha0 : a ≠ 0 := fun h => by rw [h, natDegree_zero] at ha; omega
      have hdeg : (p.comp a).natDegree = p.natDegree * a.natDegree :=
        natDegree_comp_eq_of_mul_ne_zero
          (mul_ne_zero (leadingCoeff_ne_zero.mpr hp0)
            (pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha0)))
      have h1 : 1 ≤ (p.comp a).natDegree := by
        rw [hdeg, hp]
        exact Nat.mul_pos (by omega : 0 < F.q) (by omega : 0 < a.natDegree)
      simp only [List.foldl_cons]
      obtain ⟨hd, hne⟩ := ih (p.comp a)
        (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) h1
      refine ⟨?_, hne⟩
      rw [hd, hdeg, hp, List.length_cons, pow_succ]
      ring
  obtain ⟨hd, _⟩ := key (List.ofFn fun i => F.P (x i)) X
    (fun p hp => by
      rw [List.mem_ofFn'] at hp
      obtain ⟨i, rfl⟩ := hp
      exact F.P_degree (x i))
    (by rw [natDegree_X])
  show ((List.ofFn fun i => F.P (x i)).foldl
    (fun acc p => p.comp acc) X).natDegree = F.q ^ m
  rw [hd, List.length_ofFn, natDegree_X, one_mul]

/-- 幂的次首项系数（𝔽_p 版，`coeff_pow_sublead` 的镜像）。 -/
lemma coeff_pow_sublead' (B : Polynomial (ZMod p)) (hB : 1 ≤ B.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    (B ^ n).coeff (n * B.natDegree - 1) =
      n * B.leadingCoeff ^ (n - 1) * B.coeff (B.natDegree - 1) := by
  have hB0 : B ≠ 0 := fun h => by rw [h, natDegree_zero] at hB; omega
  have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [show (n + 1) * B.natDegree = n * B.natDegree + B.natDegree from by ring]
    set d := B.natDegree with hd
    generalize hnd : n * d = nd
    have hnd1 : 1 ≤ nd := by rw [← hnd]; exact Nat.mul_pos hn hB
    have hnpow : (B ^ n).natDegree = nd := by
      have h := natDegree_pow' (pow_ne_zero n hlc)
      rw [← hd, hnd] at h
      exact h
    have him : (B ^ n).coeff (nd - 1) =
        n * B.leadingCoeff ^ (n - 1) * B.coeff (d - 1) := by
      have h := ih
      rw [hnd] at h
      exact h
    have hsub : ({nd - 1, nd} : Finset ℕ) ⊆ Finset.range (nd + d - 1 + 1) := by
      intro i hi
      rw [Finset.mem_range]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega
    have hvan : ∀ i ∈ Finset.range (nd + d - 1 + 1), i ∉ ({nd - 1, nd} : Finset ℕ) →
        (B ^ n).coeff i * B.coeff (nd + d - 1 - i) = 0 := by
      intro i hi hi2
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi2
      push Not at hi2
      by_cases hile : i ≤ nd - 1
      · have hi' : i ≤ nd - 2 := by omega
        have hzero : B.coeff (nd + d - 1 - i) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [← hd]
          omega
        rw [hzero]; exact mul_zero _
      · have hzero : (B ^ n).coeff i = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [hnpow]; omega
        rw [hzero]; exact zero_mul _
    rw [← Finset.sum_subset hsub hvan]
    rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton]
    have e1 : nd + d - 1 - (nd - 1) = d := by omega
    have e2 : nd + d - 1 - nd = d - 1 := by omega
    rw [e1, e2]
    have htop : (B ^ n).coeff nd = B.leadingCoeff ^ n := by
      rw [← hnpow, coeff_natDegree, leadingCoeff_pow' (pow_ne_zero n hlc)]
    have hBd : B.coeff d = B.leadingCoeff := by
      rw [hd]; exact coeff_natDegree
    rw [htop, hBd, him]
    have hpow : B.leadingCoeff ^ (n - 1) * B.leadingCoeff = B.leadingCoeff ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [Nat.add_sub_cancel, ← hpow]
    push_cast
    ring

/-- 复合的次首项系数（𝔽_p 版，`coeff_comp_sublead` 的镜像）。 -/
lemma coeff_comp_sublead' (A B : Polynomial (ZMod p)) (hA : 1 ≤ A.natDegree)
    (hB : 2 ≤ B.natDegree) :
    (A.comp B).coeff (A.natDegree * B.natDegree - 1) =
      A.leadingCoeff * A.natDegree * B.leadingCoeff ^ (A.natDegree - 1) *
        B.coeff (B.natDegree - 1) := by
  have hA0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hA; omega
  have hB0 : B ≠ 0 := fun h => by rw [h, natDegree_zero] at hB; omega
  have hlcA : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA0
  have hlcB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hvan : ∀ k ∈ A.support, k ≠ A.natDegree →
      (C (A.coeff k) * B ^ k).coeff (A.natDegree * B.natDegree - 1) = 0 := by
    intro k hk hne
    rw [coeff_C_mul]
    have hk1 : k ≤ A.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
    have hlt : k < A.natDegree := lt_of_le_of_ne hk1 hne
    have hdegB : (B ^ k).natDegree = k * B.natDegree :=
      natDegree_pow' (pow_ne_zero k hlcB)
    have hle : k * B.natDegree ≤ (A.natDegree - 1) * B.natDegree :=
      Nat.mul_le_mul (by omega : k ≤ A.natDegree - 1) (le_refl _)
    have heq : (A.natDegree - 1) * B.natDegree + B.natDegree =
        A.natDegree * B.natDegree := by
      have h1 : (A.natDegree - 1 + 1) * B.natDegree = A.natDegree * B.natDegree := by
        rw [Nat.sub_add_cancel hA]
      rw [add_mul, one_mul] at h1
      exact h1
    have hsmall : (B ^ k).natDegree < A.natDegree * B.natDegree - 1 := by
      rw [hdegB]; omega
    rw [coeff_eq_zero_of_natDegree_lt hsmall]
    exact mul_zero _
  rw [comp_eq_sum_left, coeff_sum, Polynomial.sum_def]
  rw [Finset.sum_eq_single_of_mem A.natDegree
    (mem_support_iff.mpr (by rw [coeff_natDegree]; exact hlcA)) hvan]
  rw [coeff_C_mul, coeff_pow_sublead' B (by omega) hA, coeff_natDegree]
  ring

/-- 复合的子前导比（𝔽_p 版）：`ρ(A∘B) = deg A·ρ(B)`。 -/
lemma comp_ratio' (A B : Polynomial (ZMod p)) (hA : 1 ≤ A.natDegree)
    (hB : 2 ≤ B.natDegree) :
    (A.comp B).coeff ((A.comp B).natDegree - 1) / (A.comp B).coeff (A.comp B).natDegree =
      A.natDegree * (B.coeff (B.natDegree - 1) / B.coeff B.natDegree) := by
  have hA0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hA; omega
  have hB0 : B ≠ 0 := fun h => by rw [h, natDegree_zero] at hB; omega
  have hlcA : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA0
  have hlcB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hdeg : (A.comp B).natDegree = A.natDegree * B.natDegree :=
    natDegree_comp_eq_of_mul_ne_zero (mul_ne_zero hlcA (pow_ne_zero _ hlcB))
  rw [hdeg, coeff_comp_sublead' A B hA hB,
    coeff_comp_degree_mul_degree (by omega : B.natDegree ≠ 0), coeff_natDegree]
  have hden : A.leadingCoeff * B.leadingCoeff ^ A.natDegree ≠ 0 :=
    mul_ne_zero hlcA (pow_ne_zero _ hlcB)
  have hb : B.leadingCoeff ^ (A.natDegree - 1) * B.leadingCoeff =
      B.leadingCoeff ^ A.natDegree := by
    rw [← pow_succ, Nat.sub_add_cancel hA]
  rw [div_eq_iff hden, ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hlcB, ← hb]
  ring

/-- 非常数右因子消去（𝔽_p 版）。 -/
lemma comp_right_cancel' {A B P : Polynomial (ZMod p)} (hP : 1 ≤ P.natDegree)
    (h : A.comp P = B.comp P) : A = B := by
  by_contra hne
  have hcomp : (A - B).comp P = 0 := by rw [sub_comp, h, sub_self]
  have hAB : A - B ≠ 0 := sub_ne_zero.mpr hne
  have hP0 : P ≠ 0 := fun hp => by rw [hp, natDegree_zero] at hP; omega
  by_cases hdeg0 : (A - B).natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg0, C_comp] at hcomp
    have hc : (A - B).coeff 0 = 0 := by
      have h0 := C_eq_zero.mp hcomp
      simpa using h0
    rw [eq_C_of_natDegree_eq_zero hdeg0, hc, C_0] at hAB
    exact hAB rfl
  · have hdeg : ((A - B).comp P).natDegree = (A - B).natDegree * P.natDegree :=
      natDegree_comp_eq_of_mul_ne_zero
        (mul_ne_zero (leadingCoeff_ne_zero.mpr hAB)
          (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hP0)))
    rw [hcomp, natDegree_zero] at hdeg
    rcases Nat.mul_eq_zero.mp hdeg.symm with h | h <;> omega

/-- `ρ(finψ_{m+1} x) = q^m·r(x_0)`：读出最内层因子的子前导比。 -/
lemma ratio_finψ (m : ℕ) : ∀ x : Fin (m + 1) → F.U,
    (finψ F.P x).coeff ((finψ F.P x).natDegree - 1) /
        (finψ F.P x).coeff (finψ F.P x).natDegree =
      (F.q : ZMod p) ^ m * F.r (x 0) := by
  induction m with
  | zero =>
    intro x
    have hψ : finψ F.P x = F.P (x 0) := by
      rw [finψ_cons]
      have ht : finψ F.P (Fin.tail x) = X := by
        show (List.ofFn fun i : Fin 0 => F.P (Fin.tail x i)).foldl
          (fun acc p => p.comp acc) X = X
        rw [List.ofFn_zero]; rfl
      rw [ht, X_comp]
    rw [hψ, F.P_degree, F.r_eq]
    simp
  | succ m =>
    intro x
    rw [finψ_cons]
    have hR : 1 ≤ (finψ F.P (Fin.tail x)).natDegree := by
      rw [natDegree_finψ]
      have := F.q_two_le
      exact pow_pos (show 0 < F.q by omega) _
    have hP : 2 ≤ (F.P (x 0)).natDegree := by
      rw [F.P_degree]; exact F.q_two_le
    rw [comp_ratio' _ _ hR hP, natDegree_finψ, F.P_degree, ← F.r_eq]
    push_cast
    ring

end FiniteStepFamily

/-- 次数 `< p` 的多项式由全部 `p` 个取值唯一决定：
若 `f − g ≠ 0`，则 `f − g` 在 `p` 个点上全是根，根的计数 `≥ p > deg(f−g)`，
与 `card_roots'` 矛盾。 -/
lemma eq_of_forall_eval_eq {f g : Polynomial (ZMod p)}
    (hf : f.natDegree < p) (hg : g.natDegree < p)
    (h : ∀ t : ZMod p, f.eval t = g.eval t) : f = g := by
  classical
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).pos.ne'⟩
  by_contra hne
  have hfg : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hle : (Finset.univ : Finset (ZMod p)).val ≤ (f - g).roots := by
    rw [Multiset.le_iff_count]
    intro t
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ t)]
    exact Multiset.count_pos.mpr ((Polynomial.mem_roots hfg).mpr
      (by rw [Polynomial.IsRoot.def, eval_sub, h t, sub_self]))
  have hcard : (Finset.univ : Finset (ZMod p)).card ≤ Multiset.card (f - g).roots :=
    Multiset.card_le_card hle
  rw [Finset.card_univ, ZMod.card] at hcard
  have hle' : Multiset.card (f - g).roots ≤ (f - g).natDegree :=
    Polynomial.card_roots' _
  have hnd : (f - g).natDegree < p :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hf hg)
  omega

/-- **有限域剥离镜像（B1）**：良特征 `p ∤ q` 时，`finψ_m` 单射——
复合多项式本身已无压缩地记录全部 `m` 个输入。
（`q^m` 在 𝔽_p 中非零是 `r(x₀)` 消去的前提；`p ∣ q` 侧见
`FiniteCollapse.lean` 的塌缩反例。） -/
theorem fin_peeling (F : FiniteStepFamily p) (hpq : ¬ p ∣ F.q) (m : ℕ) :
    Function.Injective (fun x : Fin m → F.U => finψ F.P x) := by
  induction m with
  | zero =>
    intro x y _
    funext i
    exact i.elim0
  | succ m ih =>
    intro x y h
    have h' : finψ F.P x = finψ F.P y := h
    have hρx := FiniteStepFamily.ratio_finψ F m x
    have hρy := FiniteStepFamily.ratio_finψ F m y
    rw [h'] at hρx
    have hq0 : (F.q : ZMod p) ^ m ≠ 0 := by
      rw [Ne, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact fun hdiv => hpq (Nat.Prime.dvd_of_dvd_pow Fact.out hdiv)
    have hr : F.r (x 0) = F.r (y 0) :=
      mul_left_cancel₀ hq0 (hρx.symm.trans hρy)
    have hx0 : x 0 = y 0 := F.r_injective hr
    have htail : finψ F.P (Fin.tail x) = finψ F.P (Fin.tail y) := by
      rw [finψ_cons, finψ_cons, hx0] at h'
      exact FiniteStepFamily.comp_right_cancel'
        (by rw [F.P_degree]; have := F.q_two_le; omega) h'
    have ht : Fin.tail x = Fin.tail y := ih htail
    calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = Fin.cons (y 0) (Fin.tail y) := by rw [hx0, ht]
      _ = y := Fin.cons_self_tail y

/-- 段摘要函数单射：`q^m < p` 时 `finψ_m` 的次数 `< p`，由取值唯一性
（`eq_of_forall_eval_eq`）把 `eval` 逐点等式升级为多项式相等，
归约到 `fin_peeling`。 -/
theorem finite_σ_injective (F : FiniteStepFamily p) (hpq : ¬ p ∣ F.q)
    {D : ℕ} (S : FiniteSegmentSummary F.P D) {m : ℕ} (hm : F.q ^ m < p) :
    Function.Injective (S.σ m) := by
  intro x y hxy
  apply fin_peeling F hpq
  apply eq_of_forall_eval_eq
  · rw [FiniteStepFamily.natDegree_finψ]; exact hm
  · rw [FiniteStepFamily.natDegree_finψ]; exact hm
  · intro t
    rw [← S.exact m x t, ← S.exact m y t, hxy]

/-- **有限域计数界**：良特征 `p ∤ q`、段长 `m` 满足 `q^m < p` 时，
任何 `D` 维精确段摘要在 `m` 处迫使 `𝔽_p^D` 容纳 `U^m` 的单射副本，
鸽笼给出 `|U|^m ≤ p^D`，即 `D ≥ m·log_p |U|`。
（`|U| < p` 时 `D ≥ m` 一般不成立——`|U| = 1` 的极端情形 `D = 0`
摘要平凡存在，这与 ℝ 侧 `U` 无限的情形本质不同。） -/
theorem finite_counting_bound (F : FiniteStepFamily p) (hpq : ¬ p ∣ F.q)
    [Fintype ↥F.U]
    (D : ℕ) (S : FiniteSegmentSummary F.P D) {m : ℕ} (hm : F.q ^ m < p) :
    Fintype.card ↥F.U ^ m ≤ p ^ D := by
  classical
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).pos.ne'⟩
  have hinj := finite_σ_injective F hpq S hm
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_pi, Fintype.card_pi] at hcard
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

/-- **有限域维数下界（满参数域版）**：`U = 𝔽_p` 全域时 `|U| = p`，
计数界 `p^m ≤ p^D` 给出 `D ≥ m`——Theorem 3.7 维数下界的忠实
𝔽_p 镜像，零拓扑输入。 -/
theorem finite_dimension_bound (F : FiniteStepFamily p) (hpq : ¬ p ∣ F.q)
    [Fintype ↥F.U]
    (D : ℕ) (S : FiniteSegmentSummary F.P D) {m : ℕ} (hm : F.q ^ m < p)
    (hU : Fintype.card ↥F.U = p) : m ≤ D := by
  have h := finite_counting_bound F hpq D S hm
  rw [hU] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : Nat.Prime p).one_lt).mp h

/-- **所有可审计段长的统一包装**：在良特征且参数域为全域时，
每一个满足 `q^m < p` 的段长都给出同一个维数下界 `m ≤ D`。
这里显式保留有限域取值唯一性所需的次数窗口；不能把结论推广到
任意 `m`，因为 `q^m ≥ p` 后低次数多项式取值判定不再适用。 -/
theorem finite_dimension_bound_admissible (F : FiniteStepFamily p)
    (hpq : ¬ p ∣ F.q) [Fintype ↥F.U]
    (D : ℕ) (S : FiniteSegmentSummary F.P D)
    (hU : Fintype.card ↥F.U = p) :
    ∀ m : ℕ, F.q ^ m < p → m ≤ D := by
  intro m hm
  exact finite_dimension_bound F hpq D S hm hU

set_option linter.style.haveILetI false in
/- 全参数域的便捷版：当 `U = 𝔽_p` 时，基数假设由 `ZMod.card` 自动提供。 -/
theorem finite_dimension_bound_univ (F : FiniteStepFamily p)
    (hpq : ¬ p ∣ F.q) (hU : F.U = Set.univ)
    (D : ℕ) (S : FiniteSegmentSummary F.P D) :
    ∀ m : ℕ, F.q ^ m < p → m ≤ D := by
  classical
  letI : Fintype ↥F.U := Fintype.ofFinite _
  apply finite_dimension_bound_admissible F hpq D S
  let e : (↥F.U) ≃ (↥(Set.univ : Set (ZMod p))) :=
    { toFun := fun x => ⟨x.1, by simp⟩
      invFun := fun x => ⟨x.1, by
        rw [hU]
        simp⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  calc
    Fintype.card ↥F.U = Fintype.card ↥(Set.univ : Set (ZMod p)) :=
      Fintype.card_congr e
    _ = p := by simp

/-- 有效段长的精确窗口：`q^m < p` 等价地给出粗略上界
`m ≤ Nat.log q (p - 1)`；同时摘要维数满足 `m ≤ D`。 -/
theorem finite_dimension_bound_log (F : FiniteStepFamily p)
    (hpq : ¬ p ∣ F.q) [Fintype ↥F.U]
    (D : ℕ) (S : FiniteSegmentSummary F.P D)
    (hU : Fintype.card ↥F.U = p) :
    ∀ m : ℕ, F.q ^ m < p →
      m ≤ Nat.log F.q (p - 1) ∧ m ≤ D := by
  intro m hm
  have hlog : m ≤ Nat.log F.q (p - 1) := by
    exact Nat.le_log_of_pow_le (b := F.q) (x := m) (y := p - 1)
      (lt_of_lt_of_le (by decide) F.q_two_le) (Nat.le_sub_one_of_lt hm)
  exact ⟨hlog, finite_dimension_bound F hpq D S hm hU⟩

end Fugue
