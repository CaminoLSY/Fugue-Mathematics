/-
# AffineCyclicRep：仿射容量与线性容量的正式分层

一维平移摘要不是一维线性表示：它是仿射作用
`v ↦ A v + b`。本文件把仿射部分单独打包，避免把平移自由度误记为
线性维数，并把仿射作用忘却为普通有限状态循环表示。
-/

import Fugue.Theorem.LinearCyclicRep

namespace Fugue

/-- 仿射矩阵作用加一个可观测循环向量。

`linear` 记录线性部分，`offset` 记录平移部分；`injective` 针对
二元组 `(linear, offset)`，因为单独的线性部分可能完全相同而平移部分
仍携带全部可观测信息。 -/
structure AffineCyclicRep (M K : Type*) [Monoid M] [Semiring K] (D : ℕ) where
  linear : M → Matrix (Fin D) (Fin D) K
  offset : M → (Fin D → K)
  map_linear : ∀ g h, linear (g * h) = linear g * linear h
  map_offset : ∀ g h,
    offset (g * h) = Matrix.mulVec (linear g) (offset h) + offset g
  map_one_linear : linear 1 = 1
  map_one_offset : offset 1 = 0
  injective : Function.Injective (fun g => (linear g, offset g))
  v₀ : Fin D → K
  cyclic : Function.Injective (fun g =>
    Matrix.mulVec (linear g) v₀ + offset g)

/-- 忘掉仿射结构后得到普通有限状态循环表示。 -/
def AffineCyclicRep.toFiniteCyclicRep
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : AffineCyclicRep M K D) :
    FiniteCyclicRep M (Fin D → K) where
  toFun := fun g v => Matrix.mulVec (R.linear g) v + R.offset g
  map_mul := by
    intro g h
    funext v
    simp only [Function.comp_apply]
    calc
      Matrix.mulVec (R.linear (g * h)) v + R.offset (g * h) =
          Matrix.mulVec (R.linear g * R.linear h) v +
            (Matrix.mulVec (R.linear g) (R.offset h) + R.offset g) := by
        rw [R.map_linear, R.map_offset]
      _ = Matrix.mulVec (R.linear g)
            (Matrix.mulVec (R.linear h) v + R.offset h) + R.offset g := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
        simp only [add_assoc]
  injective := by
    intro g h e
    apply R.cyclic
    exact congrFun e R.v₀
  v₀ := R.v₀
  cyclic := R.cyclic

/-- 沿幺半群同构运输仿射循环表示。 -/
def AffineCyclicRep.transport
    {M N K : Type*} [Monoid M] [Monoid N] [Semiring K] {D : ℕ}
    (e : M ≃* N) (R : AffineCyclicRep M K D) :
    AffineCyclicRep N K D where
  linear := fun n => R.linear (e.symm n)
  offset := fun n => R.offset (e.symm n)
  map_linear := by
    intro g h
    simpa only [e.symm.map_mul] using R.map_linear (e.symm g) (e.symm h)
  map_offset := by
    intro g h
    simpa only [e.symm.map_mul] using R.map_offset (e.symm g) (e.symm h)
  map_one_linear := by
    simpa only [e.symm.map_one] using R.map_one_linear
  map_one_offset := by
    simpa only [e.symm.map_one] using R.map_one_offset
  injective := by
    intro g h egh
    apply e.symm.injective
    exact R.injective egh
  v₀ := R.v₀
  cyclic := by
    intro g h egh
    apply e.symm.injective
    exact R.cyclic egh

/-- `C_p` 的一维仿射循环表示：所有信息都在平移坐标中。
这正式实现 `d_aff(C_p) = 1` 的上界。 -/
theorem additive_zmod_affine_one
    {p : ℕ} [Fact p.Prime] :
    Nonempty (AffineCyclicRep (Multiplicative (ZMod p)) (ZMod p) 1) := by
  refine ⟨{
    linear := fun _ => 1
    offset := fun g => fun _ => Multiplicative.toAdd g
    map_linear := by
      intro g h
      simp
    map_offset := by
      intro g h
      funext i
      fin_cases i
      simp only [Matrix.one_mulVec, Pi.add_apply]
      simpa [add_comm]
    map_one_linear := by simp
    map_one_offset := by
      funext i
      fin_cases i
      rfl
    injective := by
      intro g h e
      have egh : Multiplicative.toAdd g = Multiplicative.toAdd h := by
        exact congrArg (fun f => f 0) (congrArg (fun z => z.2) e)
      exact Multiplicative.toAdd.injective egh
    v₀ := fun _ => 0
    cyclic := by
      intro g h e
      have egh : Multiplicative.toAdd g = Multiplicative.toAdd h := by
        have e0 := congrArg (fun f => f 0) e
        simpa using e0
      exact Multiplicative.toAdd.injective egh }⟩

theorem no_additive_zmod_affine_zero
    {p : ℕ} [Fact p.Prime]
    (R : AffineCyclicRep (Multiplicative (ZMod p)) (ZMod p) 0) :
    False := by
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h01' : Multiplicative.toAdd.symm (0 : ZMod p) ≠
      Multiplicative.toAdd.symm (1 : ZMod p) := by
    intro h
    apply h01
    exact congrArg Multiplicative.toAdd h
  apply h01'
  apply R.cyclic
  funext i
  exact Fin.elim0 i

theorem additive_zmod_affine_dimension_one
    {p : ℕ} [Fact p.Prime] :
    (¬ Nonempty (AffineCyclicRep (Multiplicative (ZMod p)) (ZMod p) 0)) ∧
      Nonempty (AffineCyclicRep (Multiplicative (ZMod p)) (ZMod p) 1) := by
  refine ⟨?_, additive_zmod_affine_one⟩
  intro h
  obtain ⟨R⟩ := h
  exact no_additive_zmod_affine_zero R

/-- 一维仿射表示的循环条件确实比一维线性矩阵表示宽：
同一个 `C_p` 在仿射范畴中一维可行，而在线性范畴中一维不可行。 -/
theorem additive_zmod_affine_linear_separation
    {p : ℕ} [Fact p.Prime] :
    Nonempty (AffineCyclicRep (Multiplicative (ZMod p)) (ZMod p) 1) ∧
      ¬ Nonempty (LinearCyclicRep (Multiplicative (ZMod p)) (ZMod p) 1) := by
  constructor
  · exact additive_zmod_affine_one
  · intro h
    obtain ⟨R⟩ := h
    exact additive_zmod_linear_dimension_two.2.1 ⟨R.rep⟩

end Fugue
