/-
FFMonomialSemidirect：单项式商正指数部分的**半直积
结构同构**——`{⟦c·X^a⟧, c≠0, a≥1} ≅* Kˣ ⋉ Z/(N−1)`。

`ff_monomial_quotient_mul` 的闭式
`⟦cX^a⟧·⟦dX^b⟧ = ⟦c·d^a·X^{ab}⟧` 在坐标
`(c, α = a mod N−1)` 下读作半直积律
`(c,α)·(d,β) = (c·d^{α.val}, α·β)`——`Kˣ` 阶 `N−1` 使
`d ↦ d^a` 良定义于剩余类（Fermat 周期，`α.val` 取
代表元）。mathlib `SemidirectProduct` 只覆盖群
（`Z/(N−1)` 乘法侧只是幺半群），本文件手工打包。

正指数类对乘法封闭（`cd^a ≠ 0`、`ab ≥ 1`），构成
`EvalQuotient K` 的子半群 `monomialPosSub`——
`ff_monomial_quotient_card` 的 `N²−N+1` 分解中的
`(N−1)²` 乘法闭块。常数类 `⟦C c⟧` 与零类在闭块之外
（右乘常数把正指数类打回常数：`⟦dX^b⟧·⟦Cc⟧ =
⟦C(d·c^b)⟧`——商全体的乘法结构因此不是纯半直积，
半直积刻画的是其中的正指数块）。
-/

import Fugue.Theorem.FFMonomialSpectrum
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **半直积坐标载体**：`Kˣ` 系数 × `Z/(N−1)` 指数剩余类。
`structure`（非 `abbrev`/`def`）避免与 `Prod.instMul`
逐点乘实例冲突——本类型的乘法是半直积律。 -/
@[ext] structure MonomialSDProd (K : Type*) [Field K] [Fintype K] where
  /-- 系数分量（`Kˣ`） -/
  c : Kˣ
  /-- 指数分量（`Z/(N−1)` 剩余类） -/
  r : ZMod (Fintype.card K - 1)

/-- **半直积乘法**：`(c,α)·(d,β) = (c·d^{α.val}, α·β)`——
`d^{α.val}` 良定义：`α.val` 是剩余类的代表，
`d^{N−1} = 1`（`Kˣ` 阶 `N−1`）使幂只依赖剩余类。 -/
instance : Mul (MonomialSDProd K) :=
  ⟨fun x y => ⟨x.c * y.c ^ x.r.val, x.r * y.r⟩⟩

/-- **正指数类子半群**：`⟦c·X^a⟧`（`c ≠ 0`，`a ≥ 1`）——
闭式 `⟦cd^a X^{ab}⟧` 保持两个侧条件（`cd^a ≠ 0`、
`ab ≥ 1`）。`N²−N+1` 分解的 `(N−1)²` 乘法闭块。 -/
def monomialPosSub : Subsemigroup (EvalQuotient K) where
  carrier := {q | ∃ (a : ℕ) (c : K), 1 ≤ a ∧ c ≠ 0 ∧
    q = (monoFc a c : (evalCon K).Quotient)}
  mul_mem' := by
    rintro _ _ ⟨a, c, ha, hc, rfl⟩ ⟨b, d, hb, hd, rfl⟩
    refine ⟨a * b, c * d ^ a, Nat.mul_le_mul ha hb, ?_, ?_⟩
    · exact mul_ne_zero hc (pow_ne_zero a hd)
    · exact ff_monomial_quotient_mul

/-- 指数剩余类的**正代表**：`α ↦ α.val`（`α ≠ 0`）或
`N−1`（`α = 0`——`N−1 ≡ 0 mod N−1` 仍是 `α` 的类，
取 `N−1` 保持 `a ≥ 1` 使代表落在正指数闭块内）。 -/
private noncomputable def posExp (α : ZMod (Fintype.card K - 1)) : ℕ :=
  if α = 0 then Fintype.card K - 1 else α.val

private lemma posExp_ge_one (α : ZMod (Fintype.card K - 1)) :
    1 ≤ posExp α := by
  have hN : 2 ≤ Fintype.card K := Fintype.one_lt_card
  by_cases h : α = 0
  · simp only [posExp, h, ↓reduceIte]; omega
  · have hv : α.val ≠ 0 := fun e => h ((ZMod.val_eq_zero α).mp e)
    simp only [posExp, h, ↓reduceIte]
    exact Nat.pos_of_ne_zero hv

omit [Field K] in
/-- `posExp` 的代表性质：`posExp α ≡ α.val (mod N−1)`。 -/
private lemma posExp_modEq_val (α : ZMod (Fintype.card K - 1)) :
    posExp α ≡ α.val [MOD Fintype.card K - 1] := by
  by_cases h : α = 0
  · simp only [posExp, h, ↓reduceIte, ZMod.val_zero]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  · simp only [posExp, h, ↓reduceIte]
    exact Nat.ModEq.refl _

/-- `posExp α` cast 回 `Z/(N−1)` 回收 `α`：`↑(posExp α) = α`。 -/
private lemma posExp_cast (α : ZMod (Fintype.card K - 1)) :
    ((posExp α : ℕ) : ZMod (Fintype.card K - 1)) = α := by
  have : NeZero (Fintype.card K - 1) :=
    ⟨by have := Fintype.one_lt_card (α := K); omega⟩
  by_cases h : α = 0
  · rw [h]; simp only [posExp, ↓reduceIte, ZMod.natCast_self]
  · simp only [posExp, h, ↓reduceIte]
    exact ZMod.natCast_zmod_val α

/-- `posExp` 代表的单位幂：`d^{posExp α} = d^{α.val}`
（`α = 0` 时两侧同为 1——`d^{N−1} = 1` Fermat）。 -/
private lemma unit_pow_posExp (α : ZMod (Fintype.card K - 1)) (d : Kˣ) :
    (d : K) ^ posExp α = (d : K) ^ α.val := by
  by_cases h : α = 0
  · subst h
    simp only [posExp, ↓reduceIte, ZMod.val_zero, pow_zero]
    exact FiniteField.pow_card_sub_one_eq_one _ (Units.ne_zero d)
  · simp only [posExp, h, ↓reduceIte]

/-- 正指数类成员的见证打包：`∃` 成员证明经选择公理
取 `(a', c')`——`q.1 = ⟦c'·X^{a'}⟧`，`1 ≤ a'`，`c' ≠ 0`
（`monomialPosSub` 的 `∈` 不是语法 `∃`，ascription
桥接后再 `Classical.choose`）。 -/
private noncomputable def posWit (q : ↥(monomialPosSub (K := K))) :
    {w : ℕ × K // 1 ≤ w.1 ∧ w.2 ≠ 0 ∧
      q.1 = (monoFc w.1 w.2 : (evalCon K).Quotient)} :=
  let hq : ∃ (a : ℕ) (c : K), 1 ≤ a ∧ c ≠ 0 ∧
      q.1 = (monoFc a c : (evalCon K).Quotient) := q.2
  ⟨(Classical.choose hq, Classical.choose (Classical.choose_spec hq)),
    Classical.choose_spec (Classical.choose_spec hq)⟩

omit [Fintype K] in
private lemma posWit_spec (q : ↥(monomialPosSub (K := K))) :
    1 ≤ (posWit q).1.1 ∧ (posWit q).1.2 ≠ 0 ∧
    q.1 = (monoFc (posWit q).1.1 (posWit q).1.2 :
      (evalCon K).Quotient) :=
  (posWit q).2

/-- **坐标 → 商类**：`(c,α) ↦ ⟦c·X^{posExp α}⟧`——
`posExp` 保证指数 ≥ 1 且 cast 回收 `α`。 -/
private noncomputable def posMap (x : MonomialSDProd K) :
    ↥(monomialPosSub (K := K)) :=
  ⟨(monoFc (posExp x.r) (x.c : K) : (evalCon K).Quotient),
    show _ ∈ monomialPosSub from
      ⟨posExp x.r, (x.c : K), posExp_ge_one x.r, Units.ne_zero x.c, rfl⟩⟩

/-- **商类 → 坐标**：`posWit` 见证 `(a',c')` 读出
`(c', a' mod N−1)`——分类定理保证与见证选择无关。 -/
private noncomputable def posCoord (q : ↥(monomialPosSub (K := K))) :
    MonomialSDProd K :=
  ⟨Units.mk0 (posWit q).1.2 (posWit q).2.2.1,
    ((posWit q).1.1 : ZMod (Fintype.card K - 1))⟩

/-- **乘法保持**：`posMap` 把半直积律映为商类乘法——
系数分量经 `unit_pow_posExp` 归一到 `α.val` 幂，
指数分量经 `posExp_modEq_val` 同余链归一。 -/
private lemma posMap_mul (x y : MonomialSDProd K) :
    posMap (x * y) = posMap x * posMap y := by
  apply Subtype.ext
  show (monoFc (posExp (x.r * y.r)) ((x.c * y.c ^ x.r.val : Kˣ) : K) :
      (evalCon K).Quotient) =
    ((monoFc (posExp x.r) (x.c : K) : (evalCon K).Quotient)) *
      (monoFc (posExp y.r) (y.c : K) : (evalCon K).Quotient)
  rw [ff_monomial_quotient_mul]
  apply (ff_monomial_quotient_iff (posExp_ge_one _)
    (Nat.mul_le_mul (posExp_ge_one _) (posExp_ge_one _))).mpr
  refine ⟨?_, fun _ => ?_⟩
  · rw [Units.val_mul, Units.val_pow_eq_pow_val]
    congr 1
    exact (unit_pow_posExp x.r y.c).symm
  · have h1 := posExp_modEq_val (x.r * y.r)
    have h2 := (posExp_modEq_val x.r).mul (posExp_modEq_val y.r)
    have h3 : (x.r * y.r).val ≡ x.r.val * y.r.val
        [MOD Fintype.card K - 1] := by
      rw [ZMod.val_mul]
      exact Nat.mod_modEq _ _
    exact h1.trans (h3.trans h2.symm)

/-- **右逆**：`posMap (posCoord q) = q`——`posWit` 所选
`(a',c')` 满足 `q.1 = ⟦c'X^{a'}⟧`，`posExp ↑a' ≡ a'`
经分类定理收束。 -/
private lemma posMap_posCoord (q : ↥(monomialPosSub (K := K))) :
    posMap (posCoord q) = q := by
  obtain ⟨ha1, hc0, hval⟩ := posWit_spec q
  apply Subtype.ext
  rw [hval]
  apply (ff_monomial_quotient_iff (posExp_ge_one _) ha1).mpr
  refine ⟨?_, fun _ => ?_⟩
  · exact Units.val_mk0 hc0
  · have hcast : ((posExp ((posWit q).1.1 : ZMod (Fintype.card K - 1)) : ℕ) :
        ZMod (Fintype.card K - 1)) = ((posWit q).1.1 :
        ZMod (Fintype.card K - 1)) := posExp_cast _
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- **左逆**：`posCoord (posMap x) = x`——所选见证经分类
定理回 `x`：系数分量 `c' = ↑x.c`（`Units.ext`），指数
分量 `↑a' = ↑(posExp x.r) = x.r`（`posExp_cast`）。 -/
private lemma posCoord_posMap (x : MonomialSDProd K) :
    posCoord (posMap x) = x := by
  obtain ⟨ha1, hc0, hval⟩ := posWit_spec (posMap x)
  have hval' : (monoFc (posWit (posMap x)).1.1 (posWit (posMap x)).1.2 :
      (evalCon K).Quotient) =
      (monoFc (posExp x.r) (x.c : K) : (evalCon K).Quotient) := hval.symm
  obtain ⟨hc, hexp⟩ :=
    (ff_monomial_quotient_iff ha1 (posExp_ge_one _)).mp hval'
  simp only [posCoord]
  refine MonomialSDProd.ext_iff.mpr ⟨?_, ?_⟩
  · exact Units.ext hc
  · have hm := hexp hc0
    rw [← posExp_cast x.r, ZMod.natCast_eq_natCast_iff]
    exact hm

/-- `posMap`/`posCoord` 互逆的 `MulEquiv` 打包。 -/
private noncomputable def posEquiv :
    MonomialSDProd K ≃* ↥(monomialPosSub (K := K)) where
  toFun := posMap
  invFun := posCoord
  left_inv := posCoord_posMap
  right_inv := posMap_posCoord
  map_mul' := posMap_mul

/-- **单项式商正指数部分 ≅ 半直积**：`monomialPosSub`
（`⟦cX^a⟧, c≠0, a≥1` 的 `(N−1)²` 元乘法闭块）与
`MonomialSDProd K`（`Kˣ × Z/(N−1)`，乘法
`(c,α)·(d,β) = (c·d^{α.val}, α·β)`）乘法同构——
`ff_monomial_quotient_mul` 闭式的 `MulEquiv` 升格。
`α = 0` 块即指示类 `⟦c·X^{N−1}⟧`（`t ↦ c·[t≠0]`）。 -/
noncomputable def monomial_pos_part_semidirect :
    MonomialSDProd K ≃* ↥(monomialPosSub (K := K)) := posEquiv

end Fugue
