import Fugue.Theorem.FinitePeeling

/-!
# 尺度单项式塌缩：`r` 退化的第三条边界（ℝ，特征 0，`q ≥ 2`）

`Q1Collapse.lean`（`q = 1` 仿射和塌缩）与 `FiniteCollapse.lean`
（`q = p` Frobenius 和塌缩）之外的第三条必要性边界：
**子前导比 `r` 本身退化**。

尺度单项式族 `P_a = a·X^q`（`a ∈ ℝ₊`，`q ≥ 2`）：

- `scaled_ratio_zero`：`r(P_a) = c_{q−1}/c_q ≡ 0`——`r` 为常数，
  `r_injective` 恰好是此时失效的假设（对照 `Q1Collapse` 中
  `r(x) = x` 仍单射、塌缩纯由次数退化的情形）；
- `finψ_scaled`：`finψ_m(x) = (∏ᵢxᵢ^{q^{m−1−i}})·X^{q^m}`——
  `m` 个输入塌缩为单个加权积系数（自由参数 `2m → 2`）；
- `scaledSummary`：**`D = 2` 精确连续段摘要存在**——
  `σ_m(x) = (log c_m, q^m)`，`merge((a,e),(b,f)) = (a·f + b, e·f)`
  （半直积半群），`eval(s,t) = exp(s₀)·t^{s₁}`。
  与两条和式塌缩的 `D = 1` 不同：次数 `q^m` 随 `m` 增长，
  固定 `eval` 无法隐式知晓 `m`，指数自由度必须进摘要；
- `scaled_not_injective`：`m ≥ 2` 时 `finψ_m` 非单射
  （`2^q` 置于 `m−2` vs `2^{q²}` 置于 `m−1`，加权积同为 `2^{q²}`）。

机理：剥离链第一步 `ρ(finψ_{m+1}) = q^m·r(x₀)` 用 `r` 读出最内层参数；
`r ≡ 0` 时 ρ 不提供任何信息，复合把参数全压进唯一的首项系数自由度。
三条边界刻画三种不同退化机制：仿射（`q=1`，特征无关）、
Frobenius（`q=p`，坏特征）、系数退化（`r` 常数，特征无关）。
-/

namespace Fugue

open Polynomial Finset

/-- 正实数参数域。 -/
abbrev PosR := {x : ℝ // 0 < x}

/-- 尺度单项式步映射 `P_a = a·X^q`。 -/
noncomputable def scaledP (q : ℕ) (a : PosR) : Polynomial ℝ := C (a : ℝ) * X ^ q

/-- 段系数 `c_m(x) = ∏ᵢ xᵢ^{q^{m−1−i}}`（位置 `i` 的权重 `q^{m−1−i}`：
最内层 `x₀` 权重最大，最外层 `x_{m−1}` 权重 `q⁰ = 1`）。 -/
noncomputable def scaleCoeff (q : ℕ) {m : ℕ} (x : Fin m → PosR) : ℝ :=
  ∏ i : Fin m, (x i : ℝ) ^ q ^ (m - 1 - i.val)

lemma scaleCoeff_pos (q : ℕ) {m : ℕ} (x : Fin m → PosR) :
    0 < scaleCoeff q x :=
  Finset.prod_pos fun i _ => pow_pos (x i).2 _

/-- 子前导比退化：`r(P_a) = c_{q−1}/c_q = 0` 对一切 `a` 成立。 -/
lemma scaled_ratio_zero (q : ℕ) (_hq : 2 ≤ q) (a : PosR) :
    (scaledP q a).coeff (q - 1) / (scaledP q a).coeff q = 0 := by
  have hc : (scaledP q a).coeff (q - 1) = 0 := by
    have hne : q - 1 ≠ q := by omega
    simp [scaledP, coeff_C_mul, coeff_X_pow, hne]
  rw [hc, zero_div]

/-- 段映射闭式：`finψ_m(x) = c_m(x)·X^{q^m}`。
归纳步 `(c·X^{q^m}) ∘ (x₀·X^q) = c·x₀^{q^m}·X^{q^{m+1}}`。 -/
theorem finψ_scaled (q : ℕ) (_hq : 2 ≤ q) :
    ∀ {m : ℕ} (x : Fin m → PosR),
      finψ (scaledP q) x = C (scaleCoeff q x) * X ^ (q ^ m) := by
  intro m
  induction m with
  | zero =>
    intro x
    simp [finψ, scaleCoeff]
  | succ m ih =>
    intro x
    rw [finψ_cons, ih (Fin.tail x)]
    show (C (scaleCoeff q (Fin.tail x)) * X ^ (q ^ m)).comp
        (C (x 0 : ℝ) * X ^ q) = C (scaleCoeff q x) * X ^ (q ^ (m + 1))
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, ← pow_mul,
      ← mul_assoc, ← C_mul, ← pow_succ']
    have hprod : scaleCoeff q x =
        (x 0 : ℝ) ^ q ^ m * scaleCoeff q (Fin.tail x) := by
      show (∏ i : Fin (m + 1), (x i : ℝ) ^ q ^ ((m + 1) - 1 - i.val)) = _
      rw [Fin.prod_univ_succ]
      congr 1
      rw [show scaleCoeff q (Fin.tail x) =
          ∏ i : Fin m, ((Fin.tail x i : ℝ)) ^ q ^ (m - 1 - i.val) from rfl]
      apply Finset.prod_congr rfl
      intro i _
      have he : (m + 1) - 1 - (i.succ).val = m - 1 - i.val := by
        have hi := i.isLt
        have hv : (i.succ).val = i.val + 1 := rfl
        omega
      rw [he]
      rfl
    rw [hprod, mul_comm (scaleCoeff q (Fin.tail x)) ((x 0 : ℝ) ^ q ^ m)]

/-- 段系数拼接律：`c_{m+n}(x⌢y) = c_m(x)^{q^n}·c_n(y)`
（`Fin.prod_univ_add` 沿 `castAdd`/`natAdd` 拆两段，`castAdd` 侧指数
`(m+n)−1−i = (m−1−i)+n` 提出公因子 `q^n`）。 -/
lemma scaleCoeff_append (q : ℕ) {m n : ℕ}
    (x : Fin m → PosR) (y : Fin n → PosR) :
    scaleCoeff q (Fin.append x y) =
      scaleCoeff q x ^ (q ^ n) * scaleCoeff q y := by
  show (∏ i : Fin (m + n), ((Fin.append x y i : PosR) : ℝ) ^
      q ^ ((m + n) - 1 - i.val)) = _
  rw [Fin.prod_univ_add]
  have hcast : (∏ i : Fin m, ((Fin.append x y (Fin.castAdd n i) : PosR) : ℝ) ^
      q ^ ((m + n) - 1 - (Fin.castAdd n i).val)) =
      (∏ i : Fin m, (x i : ℝ) ^ q ^ (m - 1 - i.val)) ^ (q ^ n) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.append_left]
    have hv : (Fin.castAdd n i).val = i.val := rfl
    rw [hv]
    have he : m + n - 1 - i.val = (m - 1 - i.val) + n := by
      have hi := i.isLt
      omega
    rw [he, pow_add, pow_mul]
  have hnat : (∏ j : Fin n, ((Fin.append x y (Fin.natAdd m j) : PosR) : ℝ) ^
      q ^ ((m + n) - 1 - (Fin.natAdd m j).val)) =
      ∏ j : Fin n, (y j : ℝ) ^ q ^ (n - 1 - j.val) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [Fin.append_right]
    have hv : (Fin.natAdd m j).val = m + j.val := rfl
    rw [hv]
    have hj := j.isLt
    congr 1
    congr 1
    omega
  rw [hcast, hnat]
  rfl

/-- 裸族连续段摘要：`ContinuousSegmentSummary`/`ContinuousAffineSummary`
的第三个平行版本——`P : U → ℝ[X]` 不带族结构字段
（`finψ` 段映射，`exact` 量化全 ℝ）。 -/
structure ContinuousScalarSummary {U : Type*} [TopologicalSpace U]
    (P : U → Polynomial ℝ) (D : ℕ) where
  /-- 摘要合并 `⊕ : ℝ^D → ℝ^D → ℝ^D`（全局结合） -/
  merge : (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  merge_assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  /-- 求值 `Eval : ℝ^D → ℝ → ℝ` -/
  eval : (Fin D → ℝ) → ℝ → ℝ
  /-- 段摘要 `σ_m` -/
  σ : (m : ℕ) → (Fin m → U) → (Fin D → ℝ)
  /-- 代数性：`σ(S₁S₂) = σ(S₁) ⊕ σ(S₂)` -/
  concat : ∀ (m n : ℕ) (x : Fin m → U) (y : Fin n → U),
      σ (m + n) (Fin.append x y) = merge (σ m x) (σ n y)
  /-- 精确性：`Eval(σ_m(x), h) = finψ_m(x)(h)` 对一切 `h : ℝ` -/
  exact : ∀ (m : ℕ) (x : Fin m → U) (h : ℝ),
      eval (σ m x) h = (finψ P x).eval h
  /-- 连续类正则性 -/
  σ_cont : ∀ m : ℕ, Continuous (σ m)

/-- **`D = 2` 精确连续段摘要存在**：`σ = (log c_m, q^m)`，
`merge = (a·f + b, e·f)`（半直积），`eval = exp(s₀)·t^{s₁}`。
`r ≡ 0` 退化 ⇒ 维数下界方向整体失效；`log` 编码使 merge 在
全 ℝ² 上多项式化、结合律全局成立。 -/
noncomputable def scaledSummary (q : ℕ) (hq : 2 ≤ q) :
    ContinuousScalarSummary (scaledP q) 2 where
  merge := fun a b => ![a 0 * b 1 + b 0, a 1 * b 1]
  merge_assoc := fun a b c => by
    rw [funext_iff, Fin.forall_fin_two]
    constructor <;> simp <;> ring
  eval := fun s t => Real.exp (s 0) * t ^ (s 1)
  σ := fun m x => ![Real.log (scaleCoeff q x), (q : ℝ) ^ m]
  concat := fun m n x y => by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [scaleCoeff_append q x y,
        Real.log_mul (ne_of_gt (pow_pos (scaleCoeff_pos q x) _))
          (ne_of_gt (scaleCoeff_pos q y)),
        Real.log_pow, Nat.cast_pow]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_add]
  exact := fun m x t => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.exp_log (scaleCoeff_pos q x), ← Nat.cast_pow, Real.rpow_natCast,
      finψ_scaled q hq, eval_mul, eval_C, eval_pow, eval_X]
  σ_cont := fun m => by
    apply continuous_pi
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      apply Continuous.log _ fun x => ne_of_gt (scaleCoeff_pos q x)
      apply continuous_finsetProd
      intro j _
      exact ((continuous_subtype_val).comp (continuous_apply j)).pow _
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact continuous_const

/-- `m ≥ 2` 时 `finψ_m` 非单射：`2^q` 置于 `m−2` 与 `2^{q²}` 置于 `m−1`
的加权积同为 `2^{q²}`（位置 `m−2` 的指数 `q¹` 换位置 `m−1` 的 `q⁰`）。 -/
theorem scaled_not_injective (q : ℕ) (hq : 2 ≤ q) {m : ℕ} (hm : 2 ≤ m) :
    ¬ Function.Injective (fun x : Fin m → PosR => finψ (scaledP q) x) := by
  intro hinj
  set x : Fin m → PosR :=
    fun i => ⟨if i.val = m - 2 then (2 : ℝ) ^ q else 1,
      by split_ifs <;> positivity⟩ with hx
  set y : Fin m → PosR :=
    fun i => ⟨if i.val = m - 1 then (2 : ℝ) ^ (q ^ 2) else 1,
      by split_ifs <;> positivity⟩ with hy
  have hcx : scaleCoeff q x = (2 : ℝ) ^ (q ^ 2) := by
    show ∏ i : Fin m, ((x i : ℝ)) ^ q ^ (m - 1 - i.val) = 2 ^ (q ^ 2)
    rw [Finset.prod_eq_single ⟨m - 2, by omega⟩]
    · show ((x ⟨m - 2, by omega⟩ : PosR) : ℝ) ^
        q ^ (m - 1 - (⟨m - 2, by omega⟩ : Fin m).val) = 2 ^ (q ^ 2)
      have hxv : ((x ⟨m - 2, by omega⟩ : PosR) : ℝ) = (2 : ℝ) ^ q := by
        simp [hx]
      have hv : ((⟨m - 2, by omega⟩ : Fin m)).val = m - 2 := rfl
      rw [hxv, hv, show m - 1 - (m - 2) = 1 from by omega, pow_one,
        ← pow_mul, ← pow_two]
    · intro b _ hb
      have hbv : b.val ≠ m - 2 := fun h => hb (Fin.ext h)
      simp [hx, hbv]
    · simp
  have hcy : scaleCoeff q y = (2 : ℝ) ^ (q ^ 2) := by
    show ∏ i : Fin m, ((y i : ℝ)) ^ q ^ (m - 1 - i.val) = 2 ^ (q ^ 2)
    rw [Finset.prod_eq_single ⟨m - 1, by omega⟩]
    · show ((y ⟨m - 1, by omega⟩ : PosR) : ℝ) ^
        q ^ (m - 1 - (⟨m - 1, by omega⟩ : Fin m).val) = 2 ^ (q ^ 2)
      have hyv : ((y ⟨m - 1, by omega⟩ : PosR) : ℝ) = (2 : ℝ) ^ (q ^ 2) := by
        simp [hy]
      have hv : ((⟨m - 1, by omega⟩ : Fin m)).val = m - 1 := rfl
      rw [hyv, hv, show m - 1 - (m - 1) = 0 from by omega, pow_zero, pow_one]
    · intro b _ hb
      have hbv : b.val ≠ m - 1 := fun h => hb (Fin.ext h)
      simp [hy, hbv]
    · simp
  have hψ : finψ (scaledP q) x = finψ (scaledP q) y := by
    rw [finψ_scaled q hq, finψ_scaled q hq, hcx, hcy]
  have hxy := hinj hψ
  have hne : (m : ℕ) - 1 ≠ m - 2 := by omega
  have hval : (1 : ℝ) = 2 ^ (q ^ 2) := by
    have h := congrFun hxy ⟨m - 1, by omega⟩
    rw [hx, hy] at h
    simpa [hne] using h
  have hlt : (1 : ℝ) < 2 ^ (q ^ 2) :=
    one_lt_pow₀ (by norm_num) (ne_of_gt (pow_pos (by omega : (0 : ℕ) < q) 2))
  exact absurd hval (ne_of_lt hlt)

end Fugue
