/-
# OrbitMergeClassification：对角等变 merge 的精确代数边界

忠实轨道上的反序乘法律与对角等变性，等价于左正规带恒等式
`(s*t)*s = s*t`。此处的左正规带是经典代数类；新增的是与仓内
merge 接口的必要充分桥，以及适用于任意幺半群的单侧兼容接口。
-/

import Fugue.Theorem.MergeObstruction

namespace Fugue

/-- 左正规带的恒等式；取 `t = 1` 已包含每个元的幂等性。 -/
def IsLeftRegularBand (M : Type*) [Monoid M] : Prop :=
  ∀ s t : M, (s * t) * s = s * t

/-- 即使等变性只在可达轨道上成立，也会迫使左正规带恒等式。 -/
theorem reachable_merge_forces_left_regular_identity
    {M X : Type*} [Monoid M]
    (act : M → X → X) (act_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (v₀ : X) (merge : X → X → X)
    (orbit_law : ∀ a b, merge (act a v₀) (act b v₀) = act (b * a) v₀)
    (reachable_equivariant : ∀ s a b,
      act s (merge (act a v₀) (act b v₀)) =
        merge (act s (act a v₀)) (act s (act b v₀))) :
    ∀ s t : M, act ((s * t) * s) v₀ = act (s * t) v₀ := by
  intro s t
  have h := reachable_equivariant s 1 t
  rw [orbit_law, mul_one, ← act_mul, ← act_mul,
    mul_one, orbit_law] at h
  exact h.symm

theorem orbit_merge_forces_left_regular_identity
    {M X : Type*} [Monoid M] (R : OrbitMergeWitness M X) :
    ∀ s t : M, R.act ((s * t) * s) R.v₀ = R.act (s * t) R.v₀ :=
  reachable_merge_forces_left_regular_identity R.act R.act_mul R.v₀ R.merge
    R.merge_orbit_law (fun s _ _ => R.merge_equivariant s _ _)

/-- 带单射循环轨道的对角等变 merge。 -/
structure FaithfulOrbitMergeWitness (M X : Type*) [Monoid M]
    extends OrbitMergeWitness M X where
  cyclic : Function.Injective (fun g => act g v₀)

theorem faithful_orbit_merge_forces_left_regular_band
    {M X : Type*} [Monoid M] (R : FaithfulOrbitMergeWitness M X) :
    IsLeftRegularBand M := by
  intro s t
  exact R.cyclic (orbit_merge_forces_left_regular_identity R.toOrbitMergeWitness s t)

/-- 左正规带上的正规左作用给出一个忠实的对角等变 merge。 -/
def leftRegularBandOrbitMerge {M : Type*} [Monoid M] (h : IsLeftRegularBand M) :
    FaithfulOrbitMergeWitness M M where
  act := (· * ·)
  act_one := one_mul
  act_mul := fun g k x => mul_assoc g k x
  v₀ := 1
  merge := fun x y => y * x
  merge_orbit_law := by intro a b; simp only [mul_one]
  merge_equivariant := by
    intro s x y
    rw [← mul_assoc, ← mul_assoc, h]
  cyclic := by
    intro a b hab
    simpa only [mul_one] using hab

/-- 任意状态空间的必要性与正规模型的充分性给出精确分类。 -/
theorem faithful_orbit_merge_exists_iff_left_regular_band
    {M : Type*} [Monoid M] :
    Nonempty (FaithfulOrbitMergeWitness M M) ↔ IsLeftRegularBand M :=
  ⟨fun ⟨R⟩ => faithful_orbit_merge_forces_left_regular_band R,
    fun h => ⟨leftRegularBandOrbitMerge h⟩⟩

theorem cyclic_merge_forces_left_regular_band
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} (R : CyclicMergeRep M K D) :
    IsLeftRegularBand M := by
  intro s t
  exact R.rep.cyclic
    (orbit_merge_forces_left_regular_identity R.toOrbitMergeWitness s t)

theorem cyclic_merge_absent_of_not_left_regular_band
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ} (h : ¬ IsLeftRegularBand M) :
    ¬ Nonempty (CyclicMergeRep M K D) :=
  fun ⟨R⟩ => h (cyclic_merge_forces_left_regular_band R)

/-! ## 幂等性并不充分：外添单位的右零带 -/

/-- `none` 是单位元，非单位元乘积取右侧元。 -/
def RightZeroWithOne (α : Type*) : Type _ := Option α

instance (α : Type*) : Monoid (RightZeroWithOne α) where
  one := none
  mul := fun a b => match b with
    | none => a
    | some x => some x
  mul_assoc := by intro a b c; cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; rfl

theorem right_zero_with_one_idempotent {α : Type*} :
    ∀ x : RightZeroWithOne α, x * x = x := by
  intro x
  cases x <;> rfl

/-- 三元幺半群的全部元素都幂等，却不满足对角 merge 所需的左正规带律。 -/
theorem right_zero_with_one_bool_not_left_regular_band :
    ¬ IsLeftRegularBand (RightZeroWithOne Bool) := by
  intro h
  have he := h (some false) (some true)
  change (some false : Option Bool) = some true at he
  cases he

/-! ## 顺序合并：与右输入作用单侧兼容 -/

/--
反序乘法语义的顺序合并接口。`act s` 追加在右输入上，因此要求单侧兼容；
不把同一 `s` 同时追加到两个输入。
-/
structure SequentialOrbitMergeWitness (M X : Type*) [Monoid M] where
  act : M → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  v₀ : X
  merge : X → X → X
  merge_assoc : ∀ x y z, merge (merge x y) z = merge x (merge y z)
  merge_left_unit : ∀ x, merge v₀ x = x
  merge_right_unit : ∀ x, merge x v₀ = x
  merge_orbit_law : ∀ a b, merge (act a v₀) (act b v₀) = act (b * a) v₀
  merge_right_compatible : ∀ s x y, act s (merge x y) = merge x (act s y)
  cyclic : Function.Injective (fun g => act g v₀)

/-- 每个幺半群都拥有忠实、结合且带单位元的单侧兼容顺序合并。 -/
def regularSequentialOrbitMerge (M : Type*) [Monoid M] :
    SequentialOrbitMergeWitness M M where
  act := (· * ·)
  act_one := one_mul
  act_mul := mul_assoc
  v₀ := 1
  merge := fun x y => y * x
  merge_assoc := fun x y z => (mul_assoc z y x).symm
  merge_left_unit := mul_one
  merge_right_unit := one_mul
  merge_orbit_law := by intro a b; simp only [mul_one]
  merge_right_compatible := fun s x y => (mul_assoc s y x).symm
  cyclic := by intro a b hab; simpa only [mul_one] using hab

theorem sequential_orbit_merge_exists (M : Type*) [Monoid M] :
    Nonempty (SequentialOrbitMergeWitness M M) := ⟨regularSequentialOrbitMerge M⟩

end Fugue
