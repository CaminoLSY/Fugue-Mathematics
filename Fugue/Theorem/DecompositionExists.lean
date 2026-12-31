import Fugue.Def.Decomposition

/-!
# 完全分解的存在性与基本性质

- `listComp_foldl` / `listComp_append`：折叠复合的结构引理；
- `exists_completeDecomposition`：次数 ≥ 2 的多项式都有完全分解
  （对次数强归纳：不可分解即原子，可分解则两因子次数严格变小、归纳）；
- 推论：次数 ≤ 3 / 素数 ⇒ 不可分解；`X^{mn} = X^m ∘ X^n` 可分解；
  Chebyshev `T_{mn} = T_m ∘ T_n`（mathlib 已含复合律）。
-/

namespace Fugue

variable {K : Type*} [Field K]

/-- 从任意种子 `a` 折叠：`l` 的折叠复合 = `listComp l ∘ a`。 -/
lemma listComp_foldl (l : List (Polynomial K)) (a : Polynomial K) :
    l.foldl (fun acc p => p.comp acc) a = (listComp l).comp a := by
  induction l generalizing a with
  | nil => simp [listComp]
  | cons p l ih =>
    rw [List.foldl_cons, ih (p.comp a)]
    have h : listComp (p :: l) = (listComp l).comp p := by
      show l.foldl (fun acc q => q.comp acc) (p.comp Polynomial.X) = _
      rw [Polynomial.comp_X]
      exact ih p
    rw [h, Polynomial.comp_assoc]

/-- 列表拼接对应复合：`l₁ ++ l₂`（先 `l₁` 后 `l₂`）= `listComp l₂ ∘ listComp l₁`。 -/
lemma listComp_append (l₁ l₂ : List (Polynomial K)) :
    listComp (l₁ ++ l₂) = (listComp l₂).comp (listComp l₁) := by
  simp only [listComp, List.foldl_append]
  exact listComp_foldl l₂ (l₁.foldl (fun acc p => p.comp acc) Polynomial.X)

/-- **完全分解存在性**：次数 ≥ 2 的多项式必能分解为不可分解因子的复合。 -/
theorem exists_completeDecomposition (f : Polynomial K) (hf : 2 ≤ f.natDegree) :
    Nonempty (CompleteDecomposition f) := by
  suffices ∀ n f, f.natDegree = n → 2 ≤ n → Nonempty (CompleteDecomposition f) from
    this _ f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro f hfn hfn2
    by_cases hdec : IsDecomposable f
    · obtain ⟨A, B, hfAB, hA, hB⟩ := hdec
      have hdeg : A.natDegree * B.natDegree = n := by
        rw [← hfn, hfAB]
        exact (Polynomial.natDegree_comp (p := A) (q := B)).symm
      have hAn : A.natDegree < n := by
        have h2 : A.natDegree * 2 ≤ n :=
          calc A.natDegree * 2 ≤ A.natDegree * B.natDegree :=
            Nat.mul_le_mul_left _ hB
          _ = n := hdeg
        omega
      have hBn : B.natDegree < n := by
        have h2 : 2 * B.natDegree ≤ n :=
          calc 2 * B.natDegree ≤ A.natDegree * B.natDegree :=
            Nat.mul_le_mul_right _ hA
          _ = n := hdeg
        omega
      obtain ⟨dA⟩ := IH A.natDegree hAn A rfl hA
      obtain ⟨dB⟩ := IH B.natDegree hBn B rfl hB
      exact ⟨{ factors := dB.factors ++ dA.factors
               factors_indecomp := fun p hp => by
                 rw [List.mem_append] at hp
                 rcases hp with hp | hp
                 · exact dB.factors_indecomp p hp
                 · exact dA.factors_indecomp p hp
               comp_eq := by
                 rw [listComp_append, dA.comp_eq, dB.comp_eq, hfAB] }⟩
    · exact ⟨{ factors := [f]
               factors_indecomp := fun p hp => by
                 simp only [List.mem_singleton] at hp
                 subst hp
                 exact ⟨hfn ▸ hfn2, hdec⟩
               comp_eq := by simp [listComp] }⟩

/-- 次数 ≤ 3 的多项式不可分解（可分解需两因子次数 ≥ 2，乘积 ≥ 4）。 -/
lemma indecomposable_of_natDegree_le_three {f : Polynomial K}
    (hf : 2 ≤ f.natDegree) (hf3 : f.natDegree ≤ 3) : Indecomposable f := by
  refine ⟨hf, ?_⟩
  rintro ⟨A, B, hfAB, hA, hB⟩
  have hdeg : A.natDegree * B.natDegree = f.natDegree := by
    rw [hfAB]
    exact (Polynomial.natDegree_comp (p := A) (q := B)).symm
  have h4 : 2 * 2 ≤ A.natDegree * B.natDegree := Nat.mul_le_mul hA hB
  omega

/-- 素数次多项式不可分解。 -/
lemma indecomposable_of_prime_natDegree {f : Polynomial K}
    (hf : f.natDegree.Prime) : Indecomposable f := by
  refine ⟨hf.two_le, ?_⟩
  rintro ⟨A, B, hfAB, hA, hB⟩
  have hdeg : A.natDegree * B.natDegree = f.natDegree := by
    rw [hfAB]
    exact (Polynomial.natDegree_comp (p := A) (q := B)).symm
  have hdvd : A.natDegree ∣ f.natDegree := ⟨B.natDegree, hdeg.symm⟩
  rcases hf.eq_one_or_self_of_dvd A.natDegree hdvd with h1 | h1
  · omega
  · rw [h1] at hdeg
    -- `f.natDegree * degB = f.natDegree` ⇒ degB = 1，与 degB ≥ 2 矛盾
    have hB1 : B.natDegree = 1 := by
      have he : f.natDegree * B.natDegree = f.natDegree * 1 := by
        rw [mul_one]; exact hdeg
      exact Nat.mul_left_cancel (by have := hf.two_le; omega) he
    omega

/-- 幂映射可分解：`X^{mn} = X^m ∘ X^n`（`m, n ≥ 2` 时是真分解）。 -/
lemma pow_comp_pow (m n : ℕ) :
    (Polynomial.X : Polynomial K) ^ (m * n) =
      ((Polynomial.X : Polynomial K) ^ m).comp ((Polynomial.X : Polynomial K) ^ n) := by
  rw [Polynomial.X_pow_comp, ← pow_mul, mul_comm n m]

end Fugue
