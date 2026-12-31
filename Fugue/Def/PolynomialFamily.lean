import Mathlib

/-!
# 参数化多项式步映射族（Theorem 3.7 的对象侧定义）

来源：既有研究材料IS 稿补编 S.13 与主文 §3。
对象：区间 `I` 上由开参数集 `U` 索引、次数固定为 `q ≥ 2` 的多项式步映射族，
其子前导比 `r(x) = c_{q-1}(x)/c_q(x)` 在 `U` 上单射。

- `PolynomialStepFamily`：带全部不变式的族结构；
- `PolynomialStepFamily.ψ`：段映射 `(x₁,…,x_m) ↦ P_{x_m} ∘ ⋯ ∘ P_{x_1}`。
-/

namespace Fugue

/-- Theorem 3.7 的多项式步映射族：`I` 为内蕴非空的区间，`U` 为开集，
每张步映射 `P_x` 是固定的 `q ≥ 2` 次多项式且把 `I` 映入 `I`，
子前导比 `r(x) = c_{q-1}(x)/c_q(x)` 在 `U` 上单射。
`natDegree = q` 蕴含首项系数 `c_q(x) ≠ 0`。 -/
structure PolynomialStepFamily where
  /-- 状态区间 `I ⊆ ℝ`（序连通集，即区间） -/
  I : Set ℝ
  I_ord : Set.OrdConnected I
  I_interior_nonempty : (interior I).Nonempty
  /-- 参数开集 `U ⊆ ℝ`（非空：否则维数下界对空域平凡失效） -/
  U : Set ℝ
  U_open : IsOpen U
  U_nonempty : U.Nonempty
  /-- 固定次数 `q ≥ 2` -/
  q : ℕ
  q_two_le : 2 ≤ q
  /-- 步映射族 `x ↦ P_x`，均为 `q` 次多项式 -/
  P : U → Polynomial ℝ
  P_degree : ∀ x : U, (P x).natDegree = q
  /-- 每张步映射把 `I` 映入 `I` -/
  P_maps_I : ∀ x : U, ∀ h ∈ I, (P x).eval h ∈ I
  /-- 子前导比 `r(x) = c_{q-1}(x) / c_q(x)`（注意 `q - 1` 良定因 `q ≥ 2`） -/
  r : U → ℝ
  r_eq : ∀ x : U, r x = (P x).coeff (q - 1) / (P x).coeff q
  r_injective : Function.Injective r

namespace PolynomialStepFamily

variable (F : PolynomialStepFamily)

/-- 段映射 `ψ_m(x) = P_{x_m} ∘ ⋯ ∘ P_{x_1}`，即长度 `m` 的输入序列的复合多项式。
从恒等多项式 `X` 起步向左复合（`Polynomial.comp_X`）；
`m = 0` 时 `ψ = X` 为恒等映射——空复合的正确语义。
注意复合的单位元是 `X` 而非 `1`：`p.comp 1 = C (p.eval 1)` 会把一切坍缩成常数
（`Polynomial.comp_one`），先前以 `1` 起步的写法使 `ψ_m` 对 `m ≥ 1` 恒为常数。 -/
noncomputable def ψ {m : ℕ} (x : Fin m → F.U) : Polynomial ℝ :=
  (List.ofFn fun i => F.P (x i)).foldl (fun acc p => p.comp acc) Polynomial.X

end PolynomialStepFamily
end Fugue
