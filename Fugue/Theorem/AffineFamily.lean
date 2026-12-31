/-
AffineFamily：仿射族 `aX + b` 的 eval-商完全分类、精确基数
`N²`、无条件 `D ≥ 2` 下界与群核刻画——eval-商机器的
**第三个实例族**（前为 frobenius 加法群、单项式半群），
也是首个**含全部常数映射的仿射幺半群**实例。

与单项式族的关键区别：

- **分类无条件成立**：`⟦aX+b⟧ = ⟦cX+d⟧ ⟺ a = c ∧ b = d`
  只需 0、1 两点求值——任意域（含无限域）上成立，
  不依赖 Fermat 周期；
- **精确基数 `N²`**：`N² > N` 对一切 `N ≥ 2` 成立——
  商版计数界给出**无条件** `D ≥ 2`（`p = 2` 亦覆盖，
  与单项式族的 `(N−1)N+1` 计数并列第二个无条件下界）；
- **群核 = 仿射群 `Aff(K)`**：`⟦aX+b⟧` 是单位 ⟺ `a ≠ 0`，
  非单位恰为 `N` 个常数类——商半群的群核第一次
  不是整个非零部分（单项式群核要求 `gcd(a, N−1) = 1`）。
-/

import Fugue.Theorem.QuotientCountBound
import Fugue.Theorem.EvalQuotientFinite
import Mathlib

namespace Fugue

open Polynomial

section

variable {K : Type*} [Field K] [Fintype K]

/-- **仿射族**：`P (a,b) = a·X + b`——全体仿射映射为生成元
（含 `a = 0` 的常数元）。 -/
noncomputable def affineFamily : K × K → Polynomial K :=
  fun u => C u.1 * X + C u.2

/-- 仿射生成元的 `PolyComp` 写法——内层 `Polynomial` 标注防止
`PolyComp` 目标类型泄漏进 `+`/`*` 的 `HAdd`/`HMul` 结果类型
（否则 `Polynomial.eval_*` 的 `?p + ?q` 模式失配）。 -/
noncomputable abbrev affPc (a b : K) : PolyComp K :=
  ((C a * X + C b : Polynomial K))

omit [Fintype K] in
/-- 每个仿射类都在族生成半群的商像中。 -/
lemma affClass_mem {a b : K} :
    ((affPc a b : (evalCon K).Quotient)) ∈
      quotientSemigroup (affineFamily (K := K)) := by
  refine Subsemigroup.mem_map.mpr ⟨affPc a b, ?_, ?_⟩
  · exact Subsemigroup.subset_closure ⟨(a, b), rfl⟩
  · rfl

omit [Fintype K] in
/-- `affPc` 的复合闭式：`(aX+b) ∘ (cX+d) = ac·X + (ad+b)`
——`Aff(K)` 群律 `(a,b)(c,d) = (ac, ad+b)`。 -/
lemma affPc_comp {a b c d : K} :
    (affPc a b).comp (affPc c d) = affPc (a * c) (a * d + b) := by
  show (C a * X + C b).comp (C c * X + C d) =
    C (a * c) * X + C (a * d + b)
  simp only [add_comp, mul_comp, C_comp, X_comp, mul_add,
    ← mul_assoc, ← C_mul, add_assoc, ← C_add]

omit [Fintype K] in
/-- **仿射商类乘法闭式**：`⟦aX+b⟧·⟦cX+d⟧ = ⟦acX + ad+b⟧`，
任意域上成立。 -/
theorem affine_quotient_mul {a b c d : K} :
    ((affPc a b : (evalCon K).Quotient)) *
      ((affPc c d : (evalCon K).Quotient)) =
      ((affPc (a * c) (a * d + b) : (evalCon K).Quotient)) := by
  rw [← Con.coe_mul]
  rw [show (affPc a b * affPc c d : PolyComp K) =
    affPc (a * c) (a * d + b) from affPc_comp]

omit [Fintype K] in
/-- **仿射 eval-分类**：`aX+b ~ cX+d ⟺ a = c ∧ b = d`——
0 点求值读出 `b = d`，1 点求值读出 `a = c`；仿射函数由
两点唯一决定，任意域上成立（不需要有限性/Fermat 周期）。 -/
theorem affine_evalCon_iff {a b c d : K} :
    evalCon K (affPc a b) (affPc c d) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 : b = d := by
      have e := h 0
      simpa only [PolyComp.eval, affPc, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero, zero_add] using e
    have h1 : a + b = c + d := by
      have e := h 1
      simpa only [PolyComp.eval, affPc, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_one] using e
    rw [← h0] at h1
    exact ⟨add_right_cancel h1, h0⟩
  · rintro ⟨rfl, rfl⟩ t
    rfl

omit [Fintype K] in
/-- **仿射商类分类**：`⟦aX+b⟧ = ⟦cX+d⟧ ⟺ a = c ∧ b = d`。 -/
theorem affine_quotient_iff {a b c d : K} :
    ((affPc a b : (evalCon K).Quotient)) =
      ((affPc c d : (evalCon K).Quotient)) ↔ a = c ∧ b = d := by
  rw [Con.eq (evalCon K)]
  exact affine_evalCon_iff

omit [Fintype K] in
/-- **正规形**：商半群的每个元素都是仿射类 `⟦aX+b⟧`
——仿射在 comp 下封闭（`affPc_comp`），
生成元的任意乘积仍是仿射。 -/
private lemma affine_normal
    (g : quotientSemigroup (affineFamily (K := K))) :
    ∃ c d : K, g.1 =
      ((affPc c d : PolyComp K) : (evalCon K).Quotient) := by
  obtain ⟨a, ha, hmk⟩ := Subsemigroup.mem_map.mp g.2
  have H : ∃ c d, ((a : PolyComp K) : (evalCon K).Quotient) =
      ((affPc c d : PolyComp K) : (evalCon K).Quotient) := by
    clear hmk
    induction ha using Subsemigroup.closure_induction with
    | mem x hx =>
        obtain ⟨⟨c, d⟩, rfl⟩ := hx
        exact ⟨c, d, rfl⟩
    | mul x y _hx _hy ihx ihy =>
        obtain ⟨c₁, d₁, h1⟩ := ihx
        obtain ⟨c₂, d₂, h2⟩ := ihy
        refine ⟨c₁ * c₂, c₁ * d₂ + d₁, ?_⟩
        rw [Con.coe_mul, h1, h2, affine_quotient_mul]
  obtain ⟨c, d, hcd⟩ := H
  have hga : g.1 = ((a : PolyComp K) : (evalCon K).Quotient) := hmk.symm
  exact ⟨c, d, hga.trans hcd⟩

/-- **商类的双坐标索引**：`(a, b) ↦ ⟦aX+b⟧`——`K × K`
到商半群的显式双射。 -/
private noncomputable def affClassOf :
    K × K → quotientSemigroup (affineFamily (K := K)) :=
  fun u => ⟨(affPc u.1 u.2 : (evalCon K).Quotient), affClass_mem⟩

omit [Fintype K] in
private lemma affClassOf_injective :
    Function.Injective (affClassOf (K := K)) := by
  intro u v h
  have hc : ((affPc u.1 u.2 : (evalCon K).Quotient)) =
      ((affPc v.1 v.2 : (evalCon K).Quotient)) :=
    congrArg Subtype.val h
  exact Prod.ext_iff.mpr ((affine_quotient_iff (K := K)).mp hc)

omit [Fintype K] in
private lemma affClassOf_surjective :
    Function.Surjective (affClassOf (K := K)) := by
  intro g
  obtain ⟨c, d, hcd⟩ := affine_normal g
  exact ⟨(c, d), Subtype.ext hcd.symm⟩

/-- **仿射 eval-商精确基数**：`|quotientSemigroup
affineFamily| = N²`——`K × K` 双射（`a` 含 0，
常数类与斜率坐标一并计入）。 -/
theorem affine_quotient_card :
    Nat.card ↥(quotientSemigroup (affineFamily (K := K))) =
      Fintype.card K * Fintype.card K := by
  classical
  have : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  have h := Nat.card_congr (Equiv.ofBijective _
    ⟨affClassOf_injective (K := K), affClassOf_surjective (K := K)⟩)
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_prod]

/-- **无条件 `D ≥ 2`**：对一切素数 `p`（含 `p = 2`），
𝔽_p 上仿射族的任何精确摘要维数 `≥ 2`——精确基数
`p² > p¹` 排除 `D ≤ 1`（`p = 2` 时 `4 > 2`）。 -/
theorem affine_summary_dim_ge_two {p : ℕ} [Fact p.Prime]
    {D : ℕ} (S : FiniteSegmentSummary
      (affineFamily (K := ZMod p)) D) :
    2 ≤ D := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hbound := quotient_count_bound (P := affineFamily) S
  have hcard := affine_quotient_card (K := ZMod p)
  rw [ZMod.card p] at hcard
  rw [hcard] at hbound
  by_contra hD
  have hD' : D ≤ 1 := by omega
  have hpow : p ^ D ≤ p ^ 1 := Nat.pow_le_pow_right (by omega) hD'
  rw [pow_one] at hpow
  have hle : p * p ≤ p := hbound.trans hpow
  have hle' : p * p ≤ p * 1 := by rwa [mul_one]
  have := Nat.le_of_mul_le_mul_left hle' (by omega : 0 < p)
  omega

omit [Fintype K] in
/-- `⟦X⟧ = 1` 的仿射见证：`affPc 1 0` 是恒等映射 `X`。 -/
private lemma affPc_one_zero :
    ((affPc 1 0 : PolyComp K) : (evalCon K).Quotient) =
      (1 : (evalCon K).Quotient) := by
  apply (Con.eq (evalCon K)).mpr
  intro t
  show PolyComp.eval (affPc 1 0) t = PolyComp.eval (1 : PolyComp K) t
  simp only [PolyComp.eval, affPc, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    one_mul, add_zero,
    show (1 : PolyComp K) = Polynomial.X from rfl]

omit [Fintype K] in
/-- **仿射商类的单位刻画**：`⟦aX+b⟧` 是 `EvalQuotient K`
单位 ⟺ `a ≠ 0`——群核恰为仿射群 `Aff(K)`；`a = 0`
的常数类复合左吸收，永不可逆。 -/
theorem affine_isUnit_iff {a b : K} :
    IsUnit ((affPc a b : PolyComp K) : EvalQuotient K) ↔ a ≠ 0 := by
  constructor
  · intro hunit ha0
    subst ha0
    obtain ⟨q', hq1, -⟩ := isUnit_iff_exists.mp hunit
    have hrep : ((q'.out : PolyComp K) : EvalQuotient K) = q' :=
      Quotient.out_eq q'
    rw [← hrep, ← Con.coe_mul] at hq1
    have hq1' : ((affPc 0 b * q'.out : PolyComp K) :
        (evalCon K).Quotient) = ((1 : PolyComp K) : EvalQuotient K) := hq1
    have hev := (Con.eq (evalCon K)).mp hq1'
    have h0 := hev 0
    have h1 := hev 1
    rw [PolyComp.eval_mul] at h0 h1
    simp only [PolyComp.eval, affPc, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, zero_add,
      show (1 : PolyComp K) = Polynomial.X from rfl] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  · intro ha
    refine isUnit_iff_exists.mpr
      ⟨(affPc a⁻¹ (-(a⁻¹ * b)) : PolyComp K), ?_, ?_⟩
    · rw [affine_quotient_mul]
      have hc : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
      have hd : a * (-(a⁻¹ * b)) + b = 0 := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
          neg_add_cancel]
      rw [hc, hd]
      exact affPc_one_zero
    · rw [affine_quotient_mul]
      have hc : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
      have hd : a⁻¹ * b + -(a⁻¹ * b) = 0 := add_neg_cancel _
      rw [hc, hd]
      exact affPc_one_zero

end

end Fugue
