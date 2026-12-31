/-
# QuotientUnitization：生成幺半群的单位元分解

`compMonoid P` 只比 `compSemigroup P` 多一个可能的新元素：复合单位元
`X`。本文件把这个 unitization 事实写成可复用引理，并把它提升到
eval-商。该结果本身不消除 `quotientMonoid = quotientSemigroup` 的假设，
但精确说明了剩余障碍：商幺半群中的每个元素要么是单位类，要么已经
来自商半群。
-/

import Fugue.Def.QuotientRep
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [CommSemiring K] {U : Type*}
  (P : U → Polynomial K)

/-- `compMonoid P` 的每个元素要么是复合单位元，要么来自生成复合半群。 -/
theorem compMonoid_one_or_mem_compSemigroup
    {a : PolyComp K} (ha : a ∈ compMonoid P) :
    a = 1 ∨ a ∈ compSemigroup P := by
  induction ha using Submonoid.closure_induction with
  | mem a hgen =>
      obtain ⟨u, rfl⟩ := hgen
      exact Or.inr (Subsemigroup.subset_closure ⟨u, rfl⟩)
  | one =>
      exact Or.inl rfl
  | mul a b _ _ iha ihb =>
      rcases iha with rfl | ha
      · rcases ihb with rfl | hb
        · exact Or.inl (by simp)
        · exact Or.inr (by simpa only [one_mul] using hb)
      · rcases ihb with rfl | hb
        · exact Or.inr (by simpa only [mul_one] using ha)
        · exact Or.inr (mul_mem ha hb)

/-- `quotientMonoid P` 的每个元素要么是商单位元，要么来自
`quotientSemigroup P`。这是去掉 `hsub` 时必须处理的 unitization 分解。 -/
theorem quotientMonoid_one_or_mem_semigroup
    (q : quotientMonoid P) :
    q.1 = (1 : EvalQuotient K) ∨ q.1 ∈ quotientSemigroup P := by
  obtain ⟨a, ha, hmk⟩ := Submonoid.mem_map.mp q.2
  obtain rfl | haS := compMonoid_one_or_mem_compSemigroup P ha
  · left
    simpa using hmk.symm
  · right
    exact Subsemigroup.mem_map.mpr ⟨a, haS, hmk⟩

/-- 一旦单位类已经落在商半群中，单位化不会再新增商元；这是
`quotientMonoid = quotientSemigroup` 的一般判据。 -/
theorem quotientMonoid_eq_semigroup_of_one_mem
    (hone : (1 : EvalQuotient K) ∈ quotientSemigroup P) :
    (quotientMonoid P).toSubsemigroup = quotientSemigroup P := by
  apply le_antisymm
  · intro q hq
    let q' : quotientMonoid P := ⟨q, hq⟩
    rcases quotientMonoid_one_or_mem_semigroup P q' with h1 | hm
    · change q'.1 ∈ quotientSemigroup P
      rw [h1]
      exact hone
    · exact hm
  · intro q hq
    obtain ⟨a, ha, hmk⟩ := Subsemigroup.mem_map.mp hq
    have hsub : compSemigroup P ≤ (compMonoid P).toSubsemigroup :=
      Subsemigroup.closure_le.mpr fun _ hgen => Submonoid.subset_closure hgen
    exact Submonoid.mem_map.mpr ⟨a, hsub ha, hmk⟩

/-- 商幺半群与商半群同体的充要条件：只需检查单位类是否已经落在
商半群像中。这把原先桥接定理中的集合等式假设化成一个单点判据。 -/
theorem quotientMonoid_eq_semigroup_iff_one_mem :
    (quotientMonoid P).toSubsemigroup = quotientSemigroup P ↔
      (1 : EvalQuotient K) ∈ quotientSemigroup P := by
  constructor
  · intro hEq
    rw [← hEq]
    exact Submonoid.one_mem (quotientMonoid P)
  · exact quotientMonoid_eq_semigroup_of_one_mem P

end Fugue
