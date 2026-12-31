/- **D = 2 精确摘要显式构造**——单项式族 `monomialFamily` 的
二维 `FiniteSegmentSummary`。

状态编码 `σ(x) = (finψ(x).eval 1, normExp(natDegree finψ(x)))`：
- 第一坐标直接读出系数 `c`（`eval 1`）；
- 第二坐标是**正规化指数** `normExp p a = if a = 0 then 0 else (a−1)%(p−1)+1`
  ——取值 `{0} ∪ {1..p−1}`，把「常数类 `a = 0`」与「指示类 `a ≡ 0`」
  分开：二者在 `mod p−1` 下不可分但 eval 不同
  （`t ↦ c` 与 `t ↦ c·t^{p−1}` 在 `t = 0` 处分歧）。

merge 是半直积律 `⟦C₂X^{a₂}⟧·⟦C₁X^{a₁}⟧ = ⟦C₂C₁^{a₂}·X^{a₂a₁}⟧`
的态实现：`merge (C₁,v₁) (C₂,v₂) = (C₂·C₁^{v₂}, normExp(v₂·v₁))`。
配合 `monomial_summary_dim_ge_two`（`p ≥ 3 ⟹ D ≥ 2`）给出
**单项式族精确摘要最小维数 `D_min = 2`**。 -/
import Fugue.Theorem.MonomialCardBound
import Fugue.Theorem.MonomialSpectrum

namespace Fugue

open Polynomial

section

variable {p : ℕ} [Fact p.Prime]

/-- 单项式族的 𝔽_p 实例化缩写。 -/
private noncomputable abbrev mFam : ZMod p × ℕ → Polynomial (ZMod p) :=
  monomialFamily (K := ZMod p)

/-- 正规化指数：`a ↦ 0`（当 `a = 0`）否则 `{1..p−1}` 中
`≡ a (mod p−1)` 的唯一代表。`0` 编码常数类，非零编码
`a ≡ r` 的非平凡指数类。 -/
private abbrev normExp (p a : ℕ) : ℕ :=
  if a = 0 then 0 else (a - 1) % (p - 1) + 1

omit [Fact (Nat.Prime p)] in
private lemma normExp_zero {a : ℕ} : normExp p a = 0 ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [normExp, ha]

private lemma normExp_lt {a : ℕ} : normExp p a < p := by
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  by_cases ha : a = 0
  · rw [normExp_zero.mpr ha]; omega
  · have hne : normExp p a = (a - 1) % (p - 1) + 1 := by simp [normExp, ha]
    rw [hne]
    have h : (a - 1) % (p - 1) + 1 ≤ p - 1 :=
      Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    omega

omit [Fact (Nat.Prime p)] in
private lemma normExp_modEq {a : ℕ} : normExp p a ≡ a [MOD p - 1] := by
  by_cases ha : a = 0
  · subst ha
    show (0 : ℕ) ≡ 0 [MOD p - 1]
    exact Nat.ModEq.refl _
  · have h : (a - 1) % (p - 1) + 1 ≡ a - 1 + 1 [MOD p - 1] :=
      (Nat.mod_modEq _ _).add_right 1
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)] at h
    simpa [normExp, ha] using h

private lemma pow_normExp (c : ZMod p) {a : ℕ} :
    c ^ normExp p a = c ^ a := by
  by_cases ha : a = 0
  · simp [normExp, ha]
  · have h : normExp p a = (a - 1) % (p - 1) + 1 := by simp [normExp, ha]
    rw [h, zmod_pow_period c a (Nat.pos_of_ne_zero ha)]

omit [Fact (Nat.Prime p)] in
/-- `normExp` 的相等判据：同余 + 零匹配（`0` 与 `p−1` 同余
但 `normExp` 区分——常数类与指示类的分离）。 -/
private lemma normExp_eq_iff {a b : ℕ} :
    normExp p a = normExp p b ↔ (a = 0 ↔ b = 0) ∧ a ≡ b [MOD p - 1] := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · constructor
      · intro ha
        have : normExp p b = 0 := h ▸ normExp_zero.mpr ha
        exact normExp_zero.mp this
      · intro hb
        have : normExp p a = 0 := h.symm ▸ normExp_zero.mpr hb
        exact normExp_zero.mp this
    · have hma : normExp p a ≡ a [MOD p - 1] := normExp_modEq
      have hmb : normExp p b ≡ b [MOD p - 1] := normExp_modEq
      rw [h] at hma
      exact hma.symm.trans hmb
  · rintro ⟨hz, hm⟩
    by_cases ha : a = 0
    · have hb : b = 0 := hz.mp ha
      simp [normExp, ha, hb]
    · have hb : b ≠ 0 := fun h => ha (hz.mpr h)
      have h1a : 1 ≤ a := Nat.pos_of_ne_zero ha
      have h1b : 1 ≤ b := Nat.pos_of_ne_zero hb
      have hsub : a - 1 ≡ b - 1 [MOD p - 1] :=
        hm.sub' (iff_of_true h1a h1b) (Nat.ModEq.refl _)
      have h' : (a - 1) % (p - 1) = (b - 1) % (p - 1) := hsub
      simp [normExp, ha, hb, h']

omit [Fact (Nat.Prime p)] in
private lemma normExp_mul_left (a b : ℕ) :
    normExp p (normExp p a * b) = normExp p (a * b) := by
  rw [normExp_eq_iff]
  refine ⟨?_, normExp_modEq.mul (Nat.ModEq.refl _)⟩
  constructor <;> intro h
  · exact Nat.mul_eq_zero.mpr ((Nat.mul_eq_zero.mp h).elim
      (fun h => Or.inl (normExp_zero.mp h)) Or.inr)
  · exact Nat.mul_eq_zero.mpr ((Nat.mul_eq_zero.mp h).elim
      (fun h => Or.inl (normExp_zero.mpr h)) Or.inr)

omit [Fact (Nat.Prime p)] in
private lemma normExp_mul_right (a b : ℕ) :
    normExp p (a * normExp p b) = normExp p (a * b) := by
  rw [normExp_eq_iff]
  refine ⟨?_, (Nat.ModEq.refl _).mul normExp_modEq⟩
  constructor <;> intro h
  · exact Nat.mul_eq_zero.mpr ((Nat.mul_eq_zero.mp h).elim Or.inl
      (fun h => Or.inr (normExp_zero.mp h)))
  · exact Nat.mul_eq_zero.mpr ((Nat.mul_eq_zero.mp h).elim Or.inl
      (fun h => Or.inr (normExp_zero.mpr h)))

/-- 单项式 list 的 `foldl` 复合仍是单项式。 -/
private lemma foldl_mono (l : List (Polynomial (ZMod p)))
    (hl : ∀ q ∈ l, ∃ a c, q = monomial a c)
    (acc : Polynomial (ZMod p)) (hacc : ∃ a c, acc = monomial a c) :
    ∃ a c, l.foldl (fun acc p => p.comp acc) acc = monomial a c := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons q l ih =>
    obtain ⟨aq, cq, hq⟩ := hl q List.mem_cons_self
    obtain ⟨aa, ca, ha⟩ := hacc
    simp only [List.foldl_cons]
    apply ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    refine ⟨aa * aq, cq * ca ^ aq, ?_⟩
    rw [hq, ha, monomial_comp, monomial_pow, C_mul_monomial]

/-- 单项式段的 `finψ` 总是单项式。 -/
private lemma finψ_mono {m : ℕ} (x : Fin m → ZMod p × ℕ) :
    ∃ a c, finψ mFam x = monomial a c := by
  show ∃ a c, (List.ofFn fun i => mFam (x i)).foldl
    (fun acc p => p.comp acc) X = monomial a c
  apply foldl_mono _ _ X ⟨1, 1, monomial_one_one_eq_X.symm⟩
  intro q hq
  rw [List.mem_ofFn] at hq
  obtain ⟨i, rfl⟩ := hq
  exact ⟨(x i).2, (x i).1, rfl⟩

/-- `foldl` 右复合引理（`QuotientRepForward` 同款）。 -/
private lemma foldl_comp_right (l : List (Polynomial (ZMod p)))
    (a : Polynomial (ZMod p)) :
    l.foldl (fun acc p => p.comp acc) a =
      (l.foldl (fun acc p => p.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (p.comp a), ih (p.comp X), comp_X, comp_assoc]

private lemma finψ_append {m n : ℕ} (x : Fin m → ZMod p × ℕ)
    (y : Fin n → ZMod p × ℕ) :
    finψ mFam (Fin.append x y) = (finψ mFam y).comp (finψ mFam x) := by
  show (List.ofFn fun i => mFam (Fin.append x y i)).foldl
    (fun acc p => p.comp acc) X = _
  have hof : (List.ofFn fun i => mFam (Fin.append x y i)) =
      (List.ofFn fun i => mFam (x i)) ++ (List.ofFn fun i => mFam (y i)) := by
    have hcomp : (fun i => mFam (Fin.append x y i)) =
        mFam ∘ Fin.append x y := rfl
    rw [hcomp, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
      List.ofFn_fin_append, List.map_append,
      ← List.ofFn_comp', ← List.ofFn_comp']
  rw [hof, List.foldl_append, foldl_comp_right]
  rfl

/-- 摘要状态：`finψ` 的系数坐标（`eval 1`）与正规化指数坐标。 -/
private noncomputable def σ2 {m : ℕ} (x : Fin m → ZMod p × ℕ) :
    Fin 2 → ZMod p :=
  ![ (finψ mFam x).eval 1,
    (normExp p (finψ mFam x).natDegree : ZMod p) ]

/-- 半直积 merge：`⟦C₂X^{a₂}⟧·⟦C₁X^{a₁}⟧` 的坐标实现。 -/
private noncomputable def merge2 (s₁ s₂ : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  ![ s₂ 0 * s₁ 0 ^ (s₂ 1).val,
    (normExp p ((s₂ 1).val * (s₁ 1).val) : ZMod p) ]

/-- 点求值 `Eval(C, v, t) = C·t^v`（`v = 0` 给常数 `C`）。 -/
private noncomputable def eval2 (s : Fin 2 → ZMod p) (t : ZMod p) : ZMod p :=
  s 0 * t ^ (s 1).val

private lemma val_normExp {a : ℕ} :
    ((normExp p a : ZMod p)).val = normExp p a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt normExp_lt]

private lemma merge2_assoc (s₁ s₂ s₃ : Fin 2 → ZMod p) :
    merge2 (merge2 s₁ s₂) s₃ = merge2 s₁ (merge2 s₂ s₃) := by
  funext i
  fin_cases i
  · -- C 坐标：C₃·(C₂C₁^{v₂})^{v₃} = (C₃C₂^{v₃})·C₁^{normExp(v₃v₂)}
    simp only [merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero', val_normExp]
    rw [mul_pow, ← pow_mul]
    have e1 : s₁ 0 ^ ((s₂ 1).val * (s₃ 1).val) =
        s₁ 0 ^ ((s₃ 1).val * (s₂ 1).val) := by rw [mul_comm]
    rw [e1, pow_normExp]
    ring
  · -- v 坐标：normExp(v₃·normExp(v₂v₁)) = normExp(normExp(v₃v₂)·v₁)
    simp only [merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero', Matrix.cons_val_succ', val_normExp]
    congr 1
    rw [normExp_mul_right, normExp_mul_left, mul_assoc]

private lemma σ2_concat {m n : ℕ} (x : Fin m → ZMod p × ℕ)
    (y : Fin n → ZMod p × ℕ) :
    σ2 (Fin.append x y) = merge2 (σ2 x) (σ2 y) := by
  obtain ⟨a₁, c₁, h₁⟩ := finψ_mono x
  obtain ⟨a₂, c₂, h₂⟩ := finψ_mono y
  have happ := finψ_append x y
  funext i
  fin_cases i
  · -- C 坐标：(ψy∘ψx)(1) = c₂·c₁^{a₂}
    simp only [σ2, merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero', val_normExp]
    rw [happ, eval_comp, h₁, h₂]
    simp only [eval_monomial, one_pow, mul_one]
    by_cases hc₂ : c₂ = 0
    · rw [hc₂]; simp [normExp]
    · rw [natDegree_monomial_eq _ hc₂, pow_normExp]
  · -- v 坐标：natDegree(ψy∘ψx) = a₂'·a₁'（natDegree_comp）
    simp only [σ2, merge2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero', Matrix.cons_val_succ', val_normExp]
    rw [happ, natDegree_comp]
    congr 1
    rw [normExp_mul_left, normExp_mul_right]

private lemma σ2_exact {m : ℕ} (x : Fin m → ZMod p × ℕ) (t : ZMod p) :
    eval2 (σ2 x) t = (finψ mFam x).eval t := by
  obtain ⟨a, c, h⟩ := finψ_mono x
  simp only [eval2, σ2, Matrix.cons_val_zero, Matrix.cons_val_one,
    val_normExp]
  rw [h]
  simp only [eval_monomial, one_pow, mul_one]
  by_cases hc : c = 0
  · rw [hc]; simp [normExp]
  · rw [natDegree_monomial_eq _ hc, pow_normExp]

omit [Fact (Nat.Prime p)] in
/-- `normExp` 在 `{0..p−1}` 上不动：`a < p ⟹ normExp a = a`
——σ 第二坐标（已正规化的态值）再过 `normExp` 不变。 -/
private lemma normExp_self {a : ℕ} (ha : a < p) : normExp p a = a := by
  by_cases h : a = 0
  · simp [normExp, h]
  · have hm : (a - 1) % (p - 1) = a - 1 := Nat.mod_eq_of_lt (by omega)
    simp only [normExp, h, ↓reduceIte, hm]
    omega

/-- **单项式族的 `D = 2` 精确摘要**：状态 `(C, v) ∈ 𝔽_p²`，
`merge` 为半直积律的态实现，`eval` 为 `C·t^v`。与
`monomial_summary_dim_ge_two` 合流：`p ≥ 3` 时最小维数
恰为 `D_min = 2`（界是紧的）。 -/
noncomputable def monomialSummary :
    FiniteSegmentSummary (monomialFamily (K := ZMod p)) 2 where
  merge := merge2
  merge_assoc := merge2_assoc
  eval := eval2
  σ := fun _ x => σ2 x
  concat := fun _ _ x y => σ2_concat x y
  exact := fun _ x t => σ2_exact x t

/-- **单位态左 merge 恒等**：`![1,1]`（恒等映射 `X` 的坐标
`C=1, v=1`）是 merge 的左单位：`merge(![1,1], s) = s`。
`evalFaithfulRep` 的循环向量候选：轨道 `q ↦ ρ(q)![1,1]`
即 `quotientState` 自身。 -/
theorem monomialSummary_merge_unit (s : Fin 2 → ZMod p) :
    monomialSummary.merge ![1, 1] s = s := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  funext i
  fin_cases i
  · show merge2 ![1, 1] s 0 = s 0
    simp only [merge2, Matrix.cons_val_zero, one_pow, mul_one]
  · show merge2 ![1, 1] s 1 = s 1
    simp only [merge2, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [ZMod.val_one, mul_one, normExp_self (ZMod.val_lt _)]
    exact ZMod.natCast_rightInverse _

/-- **`monomialSummary` 是 eval-忠实的**：eval 相等的段给出
相同的摘要态——`σ` 只读 `(eval 1, normExp∘natDegree)` 两个
eval-不变量。`finψ` 的正规形是单项式，eval-等价经
`ff_monomial_evalCon_iff` 给出系数相等 + 指数同余，
恰为 `normExp_eq_iff` 的判据。商版 ⟹
（`quotient_rep_of_eval_faithful`）的第二个实例。 -/
theorem monomialSummary_eval_faithful :
    (monomialSummary (p := p)).EvalFaithful := by
  intro m n x y hev
  obtain ⟨a₁, c₁, h₁⟩ := finψ_mono x
  obtain ⟨a₂, c₂, h₂⟩ := finψ_mono y
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hevc : evalCon (ZMod p) (monoFc a₁ c₁) (monoFc a₂ c₂) := by
    intro t
    show Polynomial.eval t (monomial a₁ c₁) =
      Polynomial.eval t (monomial a₂ c₂)
    rw [← h₁, ← h₂]
    exact hev t
  have hnd : normExp p (monomial a₁ c₁).natDegree =
      normExp p (monomial a₂ c₂).natDegree := by
    by_cases hc₁ : c₁ = 0
    · have hc₂ : c₂ = 0 := by
        have h1e := hevc 1
        rw [hc₁] at h1e
        simpa [PolyComp.eval, monoFc, eval_monomial] using h1e.symm
      rw [hc₁, show monomial a₁ (0 : ZMod p) = 0 from by simp,
        natDegree_zero, hc₂,
        show monomial a₂ (0 : ZMod p) = 0 from by simp, natDegree_zero]
    · by_cases ha₁ : a₁ = 0
      · have ha₂ : a₂ = 0 := by
          by_contra hne
          have h0 := hevc 0
          have ha2 : 1 ≤ a₂ := Nat.pos_of_ne_zero hne
          simp [PolyComp.eval, monoFc, eval_monomial, ha₁] at h0
          rw [zero_pow (by omega : a₂ ≠ 0), mul_zero] at h0
          exact hc₁ h0
        rw [ha₁, ha₂, natDegree_monomial_eq _ hc₁, monomial_zero_left,
          natDegree_C]
      · have ha₁' : 1 ≤ a₁ := Nat.pos_of_ne_zero ha₁
        have ha₂ : 1 ≤ a₂ := by
          by_contra hlt
          have hz : a₂ = 0 := by omega
          have h0 := hevc 0
          have h1e := hevc 1
          rw [hz] at h0 h1e
          simp [PolyComp.eval, monoFc, eval_monomial] at h0 h1e
          rw [zero_pow (by omega : a₁ ≠ 0), mul_zero] at h0
          exact hc₁ (h1e.trans h0.symm)
        have hc₂ : c₂ ≠ 0 := fun h => hc₁ (by
          have h1e := hevc 1
          rw [h] at h1e
          simpa [PolyComp.eval, monoFc, eval_monomial] using h1e)
        have hiff := (ff_monomial_evalCon_iff (K := ZMod p)
          ha₁' ha₂).mp hevc
        have hmod : a₁ ≡ a₂ [MOD p - 1] := by
          have hm := hiff.2 hc₁
          rwa [ZMod.card p] at hm
        rw [natDegree_monomial_eq _ hc₁, natDegree_monomial_eq _ hc₂,
          normExp_eq_iff]
        exact ⟨iff_of_false ha₁ (by omega), hmod⟩
  show σ2 x = σ2 y
  funext i; fin_cases i
  · simp only [σ2, Matrix.cons_val_zero']
    exact hev 1
  · simp only [σ2, Matrix.cons_val_zero', Matrix.cons_val_succ']
    rw [h₁, h₂]
    exact congrArg (fun n : ℕ => (n : ZMod p)) hnd

end

end Fugue
