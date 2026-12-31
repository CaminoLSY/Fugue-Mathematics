import Fugue.Theorem.FinitePeeling

/-!
# q = p 塌缩（R2-2 第二半）：freshman's dream 杀死剥离

`Fugue/Theorem/FinitePeeling.lean` 的坏特征侧。取 𝔽_p 上的
Frobenius 族 `P_a = X^p + a`（`q = p`，注意此时 `p ∤ q` 失败，
B1 的前提恰好不成立）：

- `finψ_frobenius`：**完全塌缩**——`(u+v)^{p^k} = u^{p^k}+v^{p^k}`
  （freshman's dream，`add_pow_char_pow`）使
  `finψ_m(x) = X^{p^m} + ∑xᵢ`：复合多项式只记住输入之和，
  `m` 个参数被压成 1 个 𝔽_p 值；
- `frobenius_ratio_zero`：`r(P_a) = c_{p−1}/c_p = 0` 对所有 `a` 成立——
  子前导比退化与复合塌缩**精确同步**，ρ-读出机制失效的原因正是
  `a ↦ (X^p)' = pX^{p−1} = 0` 处系数 `p ≡ 0`；
- `frobenius_not_injective`：`m ≥ 2` 时 `finψ_m` 非单射
  （`(1,0,…)` 与 `(0,1,…)` 同像）；
- `frobeniusSummary`：`D = 1` 精确段摘要存在（`σ = ∑`，`merge = +`，
  `eval s t = t + s₀`）——维数下界方向被完全翻转。

与 ℝ 侧 `Q1Collapse.lean`（`q = 1` 平移族塌缩）构成两条必要性边界：
特征 `p` 的塌缩机制是 Frobenius，特征 0 的塌缩机制是仿射退化。
-/

namespace Fugue

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

/-- Frobenius 族：`P_a = X^p + a`，`𝔽_p` 上次数 `p` 的步映射。 -/
noncomputable def frobeniusP (a : ZMod p) : Polynomial (ZMod p) := X ^ p + C a

/-- `Fin.append` 求和拆分：`∑ Fin.append x y = ∑ x + ∑ y`。 -/
lemma fin_sum_univ_append {m n : ℕ} (x : Fin m → ZMod p) (y : Fin n → ZMod p) :
    ∑ i, Fin.append x y i = ∑ i, x i + ∑ i, y i := by
  rw [Fin.sum_univ_add]
  simp

/-- **freshman's dream 塌缩**：`finψ_m(x) = X^{p^m} + ∑ᵢxᵢ`。
归纳：`finψ_{m+1}(x) = (X^{p^m} + C∑tail) ∘ (X^p + x₀)`，
`(X^p + x₀)^{p^m} = X^{p^{m+1}} + x₀^{p^m} = X^{p^{m+1}} + x₀`
（`add_pow_char_pow` + Fermat 小定理 `x^{p^m} = x`）。 -/
theorem finψ_frobenius : ∀ {m : ℕ} (x : Fin m → ZMod p),
    finψ frobeniusP x = X ^ (p ^ m) + C (∑ i, x i) := by
  intro m
  induction m with
  | zero =>
    intro x
    show (List.ofFn fun i : Fin 0 => frobeniusP (x i)).foldl
      (fun acc p => p.comp acc) X = X ^ (p ^ 0) + C (∑ i, x i)
    rw [List.ofFn_zero]
    simp
  | succ m ih =>
    intro x
    rw [finψ_cons, ih (Fin.tail x)]
    show ((X ^ (p ^ m) + C (∑ i, Fin.tail x i)) : Polynomial (ZMod p)).comp
        (X ^ p + C (x 0)) = X ^ (p ^ (m + 1)) + C (∑ i, x i)
    rw [add_comp, pow_comp, X_comp, C_comp]
    rw [add_pow_char_pow]
    rw [← pow_mul, ← map_pow, ZMod.pow_card_pow]
    rw [add_assoc, ← C_add, ← pow_succ', Fin.sum_univ_succ]
    rfl

/-- Frobenius 族在任意点求值：`finψ_m(x)(t) = t + ∑xᵢ`——
函数层面同样塌缩（`t^{p^m} = t`）。 -/
lemma finψ_frobenius_eval {m : ℕ} (x : Fin m → ZMod p) (t : ZMod p) :
    (finψ frobeniusP x).eval t = t + ∑ i, x i := by
  rw [finψ_frobenius x, eval_add, eval_pow, eval_X, ZMod.pow_card_pow, eval_C]

/-- 子前导比同步退化：`r(P_a) = c_{p−1}(P_a)/c_p(P_a) = 0/1 = 0`
（`X^p` 的中间系数全为 0——这正是 `(X^p)' = pX^{p−1} = 0` 的系数侧）。 -/
lemma frobenius_ratio_zero (a : ZMod p) :
    (frobeniusP a).coeff (p - 1) / (frobeniusP a).coeff p = 0 := by
  have hp2 := (Fact.out : Nat.Prime p).two_le
  have hcoeff : (frobeniusP a).coeff (p - 1) = 0 := by
    show (X ^ p + C a).coeff (p - 1) = 0
    rw [coeff_add, coeff_X_pow, coeff_C]
    split_ifs <;> first | omega | simp
  rw [hcoeff, zero_div]

/-- `m ≥ 2` 时 `finψ_m` 非单射：`(1,0,…)` 与 `(0,1,…)` 之和同为 1。 -/
theorem frobenius_not_injective {m : ℕ} (hm : 2 ≤ m) :
    ¬ Function.Injective (fun x : Fin m → ZMod p => finψ frobeniusP x) := by
  classical
  intro hinj
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).pos.ne'⟩
  set x : Fin m → ZMod p := fun i => if i.val = 0 then 1 else 0 with hx
  set y : Fin m → ZMod p := fun i => if i.val = 1 then 1 else 0 with hy
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have hsumx : ∑ i, x i = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [hx]
    · intro b _ hb
      have hbv : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [hx, hbv]
    · simp
  have hsumy : ∑ i, y i = 1 := by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [hy]
    · intro b _ hb
      have hbv : b.val ≠ 1 := fun h => hb (Fin.ext h)
      simp [hy, hbv]
    · simp
  have hψ : finψ frobeniusP x = finψ frobeniusP y := by
    rw [finψ_frobenius, finψ_frobenius, hsumx, hsumy]
  have hxy := hinj hψ
  have h0 := congrFun hxy i0
  have hx0 : x i0 = 1 := by simp [hx, i0]
  have hy0 : y i0 = 0 := by simp [hy, i0]
  rw [hx0, hy0] at h0
  exact one_ne_zero h0

/-- **D = 1 精确段摘要存在**：`σ_m(x) = ∑xᵢ ∈ 𝔽_p^1`，`merge = +`，
`eval s t = t + s₀`。塌缩的正面侧——信息损失恰好允许一维摘要。 -/
noncomputable def frobeniusSummary :
    FiniteSegmentSummary (frobeniusP (p := p)) 1 where
  merge := fun a b => a + b
  merge_assoc := fun a b c => by funext i; exact add_assoc _ _ _
  eval := fun s t => t + s 0
  σ := fun _ x => fun _ => ∑ i, x i
  concat := fun m n x y => by
    funext i
    show (∑ j, Fin.append x y j) = (∑ j, x j) + (∑ j, y j)
    exact fin_sum_univ_append x y
  exact := fun m x t => by
    show t + (∑ j, x j) = (finψ frobeniusP x).eval t
    rw [finψ_frobenius_eval]

end Fugue
