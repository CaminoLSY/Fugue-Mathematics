import Fugue.Def.PolynomialFamily

/-!
# Theorem 3.7（多项式剥离不可合并定理）——剥离部分

来源：既有研究材料 IS 稿补编 S.13，Statement 第一句。
证明思路（原文）：子前导比在复合下按 `ρ(A∘B) = deg A·ρ(B)` 演化，
故 `ρ(ψ_m) = q^{m-1}·r(x₁)`；从次数读出 `m`，从 `ρ` 读出 `r(x₁)`，
再由 `r` 单射得 `x₁`，右因子 `P_{x_1}` 消去后归纳剥离出整个输入元组。

证明链（本文件全部实现）：
- `foldl_comp`：折叠泛型分解 `foldl f a l = (foldl f X l).comp a`；
- `ψ_cons`：`ψ_{m+1}(x) = ψ_m(tail x) ∘ P_{x_0}`（`x_0` 是最内层因子）；
- `natDegree_ψ`：`deg ψ_m = q^m`；
- `coeff_pow_sublead`：`coeff(B^n, n·d−1) = n·b_d^{n−1}·b_{d−1}`；
- `coeff_comp_sublead`：复合的次首项系数（外层次数 ≥ 1、内层 ≥ 2 时，
  外层低阶项 `a_k B^k`（`k < dA`）次数 `≤ dA·dB − 2`，够不到 `dA·dB − 1`）；
- `comp_ratio`：`ρ(A∘B) = deg A·ρ(B)`；
- `comp_right_cancel`：非常数右因子的复合消去（次数乘积论证）；
- `ratio_ψ`：`ρ(ψ_{m+1} x) = q^m·r(x_0)`；
- `theorem_3_7_peeling`：归纳剥离。
-/

namespace Fugue

open Polynomial Finset

namespace PolynomialStepFamily

variable (F : PolynomialStepFamily)

/-- 折叠分解：把折叠初值换成右复合因子。逐步看 `p.comp (g.comp a) = (p.comp g).comp a`。 -/
private lemma foldl_comp (l : List (Polynomial ℝ)) (a : Polynomial ℝ) :
    l.foldl (fun acc p => p.comp acc) a =
      (l.foldl (fun acc p => p.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (p.comp a), ih (p.comp X), comp_X, comp_assoc]

/-- 段映射拆头：`ψ_{m+1}(x) = ψ_m(tail x) ∘ P_{x_0}`。 -/
lemma ψ_cons {m : ℕ} (x : Fin (m + 1) → F.U) :
    F.ψ x = (F.ψ (Fin.tail x)).comp (F.P (x 0)) := by
  have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
  have hof : (List.ofFn fun i => F.P (x i)) =
      F.P (x 0) :: (List.ofFn fun i => F.P (Fin.tail x i)) := by
    conv_lhs => rw [hx]
    rw [List.ofFn_comp', List.ofFn_cons, List.map_cons, ← List.ofFn_comp']
  calc F.ψ x
        = (List.ofFn fun i => F.P (x i)).foldl (fun acc p => p.comp acc) X := rfl
      _ = (F.P (x 0) :: List.ofFn fun i => F.P (Fin.tail x i)).foldl
            (fun acc p => p.comp acc) X := by rw [hof]
      _ = ((List.ofFn fun i => F.P (Fin.tail x i)).foldl
            (fun acc p => p.comp acc) X).comp (F.P (x 0)) := by
          rw [List.foldl_cons]
          simp only [comp_X]
          exact foldl_comp _ _
      _ = (F.ψ (Fin.tail x)).comp (F.P (x 0)) := rfl

/-- `ψ_m` 的次数为 `q^m`（各因子次数均为 `q`，复合次数相乘）。 -/
lemma natDegree_ψ {m : ℕ} (x : Fin m → F.U) : (F.ψ x).natDegree = F.q ^ m := by
  have hq2 := F.q_two_le
  have key : ∀ (l : List (Polynomial ℝ)) (a : Polynomial ℝ),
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

/-- 幂的次首项系数：`B` 次数 `d ≥ 1` 时，`coeff(B^n, n·d − 1) = n·b_d^{n−1}·b_{d−1}`。
取 `x^{nd−1}` 的项相当于在 `n` 个因子中恰选一个取 `b_{d−1}` 次项、其余取首项。 -/
lemma coeff_pow_sublead (B : Polynomial ℝ) (hB : 1 ≤ B.natDegree)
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
    -- 求和收缩到 {nd − 1, nd} 两项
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

/-- 复合的次首项系数：外层次数 `dA ≥ 1`、内层次数 `dB ≥ 2` 时，
`coeff(A∘B, dA·dB − 1) = a_{dA}·dA·b_{dB}^{dA−1}·b_{dB−1}`。
外层第 `k < dA` 项 `a_k B^k` 的次数 `≤ (dA−1)·dB ≤ dA·dB − 2`，不贡献次首项。 -/
lemma coeff_comp_sublead (A B : Polynomial ℝ) (hA : 1 ≤ A.natDegree)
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
  rw [coeff_C_mul, coeff_pow_sublead B (by omega) hA, coeff_natDegree]
  ring

/-- 复合的子前导比：`ρ(A∘B) = deg A·ρ(B)`（`deg B ≥ 2`、`deg A ≥ 1`）。
推导：首项 `a_{dA} b_{dB}^{dA}`，次首项 `a_{dA}·dA·b_{dB}^{dA−1}·b_{dB−1}`，相除即得。 -/
lemma comp_ratio (A B : Polynomial ℝ) (hA : 1 ≤ A.natDegree)
    (hB : 2 ≤ B.natDegree) :
    (A.comp B).coeff ((A.comp B).natDegree - 1) / (A.comp B).coeff (A.comp B).natDegree =
      A.natDegree * (B.coeff (B.natDegree - 1) / B.coeff B.natDegree) := by
  have hA0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hA; omega
  have hB0 : B ≠ 0 := fun h => by rw [h, natDegree_zero] at hB; omega
  have hlcA : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA0
  have hlcB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hdeg : (A.comp B).natDegree = A.natDegree * B.natDegree :=
    natDegree_comp_eq_of_mul_ne_zero (mul_ne_zero hlcA (pow_ne_zero _ hlcB))
  rw [hdeg, coeff_comp_sublead A B hA hB,
    coeff_comp_degree_mul_degree (by omega : B.natDegree ≠ 0), coeff_natDegree]
  have hden : A.leadingCoeff * B.leadingCoeff ^ A.natDegree ≠ 0 :=
    mul_ne_zero hlcA (pow_ne_zero _ hlcB)
  have hb : B.leadingCoeff ^ (A.natDegree - 1) * B.leadingCoeff =
      B.leadingCoeff ^ A.natDegree := by
    rw [← pow_succ, Nat.sub_add_cancel hA]
  rw [div_eq_iff hden, ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hlcB, ← hb]
  ring

/-- 非常数右因子消去：`A ∘ P = B ∘ P` 且 `deg P ≥ 1` 则 `A = B`。
若 `A − B ≠ 0`，`(A−B)∘P` 的次数为 `deg(A−B)·deg P ≥ 1`，不能恒为零。 -/
lemma comp_right_cancel {A B P : Polynomial ℝ} (hP : 1 ≤ P.natDegree)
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

/-- `ρ(ψ_{m+1} x) = q^m·r(x_0)`：读出最内层因子的子前导比。 -/
lemma ratio_ψ (m : ℕ) : ∀ x : Fin (m + 1) → F.U,
    (F.ψ x).coeff ((F.ψ x).natDegree - 1) / (F.ψ x).coeff (F.ψ x).natDegree =
      (F.q : ℝ) ^ m * F.r (x 0) := by
  induction m with
  | zero =>
    intro x
    have hψ : F.ψ x = F.P (x 0) := by
      rw [ψ_cons]
      have ht : F.ψ (Fin.tail x) = X := by
        show (List.ofFn fun i : Fin 0 => F.P (Fin.tail x i)).foldl
          (fun acc p => p.comp acc) X = X
        rw [List.ofFn_zero]; rfl
      rw [ht, X_comp]
    rw [hψ, F.P_degree, F.r_eq]
    simp
  | succ m =>
    intro x
    rw [ψ_cons]
    have hR : 1 ≤ (F.ψ (Fin.tail x)).natDegree := by
      rw [natDegree_ψ]
      have := F.q_two_le
      exact pow_pos (show 0 < F.q by omega) _
    have hP : 2 ≤ (F.P (x 0)).natDegree := by
      rw [F.P_degree]; exact F.q_two_le
    rw [comp_ratio _ _ hR hP, natDegree_ψ, F.P_degree, ← F.r_eq]
    push_cast
    ring

/-- **Theorem 3.7（剥离部分）**：设 `{P_x : x ∈ U}` 是次数 `q ≥ 2` 固定、
子前导比 `r` 在 `U` 上单射的多项式步映射族。则对每个 `m ∈ ℕ`，
`Ψ_m : (x₁,…,x_m) ↦ P_{x_m} ∘ ⋯ ∘ P_{x_1}` 单射——
复合多项式本身已无压缩地记录全部 `m` 个输入。 -/
theorem theorem_3_7_peeling (F : PolynomialStepFamily) (m : ℕ) :
    Function.Injective (fun x : Fin m → F.U => F.ψ x) := by
  induction m with
  | zero =>
    intro x y _
    funext i
    exact i.elim0
  | succ m ih =>
    intro x y h
    have h' : F.ψ x = F.ψ y := h
    have hρx := ratio_ψ F m x
    have hρy := ratio_ψ F m y
    rw [h'] at hρx
    have hq0 : (F.q : ℝ) ^ m ≠ 0 := by
      apply pow_ne_zero
      have := F.q_two_le
      exact_mod_cast (show F.q ≠ 0 by omega)
    have hr : F.r (x 0) = F.r (y 0) :=
      mul_left_cancel₀ hq0 (hρx.symm.trans hρy)
    have hx0 : x 0 = y 0 := F.r_injective hr
    have htail : F.ψ (Fin.tail x) = F.ψ (Fin.tail y) := by
      rw [ψ_cons, ψ_cons, hx0] at h'
      exact comp_right_cancel (by rw [F.P_degree]; have := F.q_two_le; omega) h'
    have ht : Fin.tail x = Fin.tail y := ih htail
    calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = Fin.cons (y 0) (Fin.tail y) := by rw [hx0, ht]
      _ = y := Fin.cons_self_tail y

end PolynomialStepFamily
end Fugue
