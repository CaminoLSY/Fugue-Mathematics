/-
# LinearCapacityBound：线性/矩阵状态范畴的第一条容量边界

任意函数变换范畴的容量定律是 `|M| ≤ p^D`。若状态更新被限制为
`D × D` 矩阵，则忠实表示只能落入矩阵单子，立刻得到更强但仅为必要的
`|M| ≤ p^(D²)`。本文件先固定这个坐标化边界；它不把计数上界误写成
线性表示的充分条件。
-/

import Mathlib
import Fugue.Theorem.FiniteCyclicRep

namespace Fugue

/-- 以 `D` 维坐标矩阵给出的忠实单子表示。矩阵作用等价于标准基下的
线性状态更新；后续可用 `LinearMap.toMatrix` 与一般线性表示互换。 -/
structure MatrixFaithfulRep (M K : Type*) [Monoid M] [Semiring K] (D : ℕ) where
  toFun : M → Matrix (Fin D) (Fin D) K
  map_mul : ∀ g h, toFun (g * h) = toFun g * toFun h
  map_one : toFun 1 = 1
  injective : Function.Injective toFun

def MatrixFaithfulRep.transport {M N K : Type*} [Monoid M] [Monoid N]
    [Semiring K] {D : ℕ} (e : M ≃* N) (R : MatrixFaithfulRep M K D) :
    MatrixFaithfulRep N K D where
  toFun := fun n => R.toFun (e.symm n)
  map_mul := by
    intro g h
    simpa only [e.symm.map_mul] using R.map_mul (e.symm g) (e.symm h)
  map_one := by
    simpa only [e.symm.map_one] using R.map_one
  injective := by
    intro g h egh
    apply e.symm.injective
    exact R.injective egh

private def additiveZmodUnipotent {p : ℕ} (g : Multiplicative (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then (g : ZMod p)
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- 忠实矩阵表示的有限基数下界：矩阵总数为 `|K|^(D²)`。 -/
theorem matrix_rep_card_bound
    {M K : Type*} [Monoid M] [Semiring K] [Fintype M] [Fintype K] {D : ℕ}
    (R : MatrixFaithfulRep M K D) :
    Fintype.card M ≤ Fintype.card K ^ (D * D) := by
  calc
    Fintype.card M ≤ Fintype.card (Matrix (Fin D) (Fin D) K) :=
      Fintype.card_le_of_injective _ R.injective
    _ = Fintype.card K ^ (D * D) := by
      change Fintype.card (Fin D → Fin D → K) = _
      rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, Fintype.card_fin]

/-- 有限素域的矩阵表示边界。它是必要条件，不声称充分性。 -/
theorem zmod_matrix_rep_card_bound
    {p : ℕ} [Fact p.Prime] {M : Type*} [Monoid M] [Fintype M]
    {D : ℕ} (R : MatrixFaithfulRep M (ZMod p) D) :
    Fintype.card M ≤ p ^ (D * D) := by
  simpa only [ZMod.card] using matrix_rep_card_bound R

private noncomputable def multiplicativeToUnits
    {p : ℕ} [Fact p.Prime]
    (φ : Multiplicative (ZMod p) →* ZMod p) :
    Multiplicative (ZMod p) →* (ZMod p)ˣ where
  toFun g := Units.mk0 (φ g) (by
    intro hz
    have hmul : φ g * φ g⁻¹ = 1 := by
      rw [← φ.map_mul]
      simp
    rw [hz, zero_mul] at hmul
    exact one_ne_zero hmul.symm)
  map_one' := by
    apply Units.ext
    simp
  map_mul' g h := by
    apply Units.ext
    change φ (g * h) = φ g * φ h
    exact φ.map_mul g h

/-- 一维线性状态无法忠实表示有限域加法群：任何标量值单子同态都把
所有元素送入非零标量，从而落入只有 `p-1` 个元素的单位群。 -/
theorem no_injective_additive_zmod_to_scalar
    {p : ℕ} [Fact p.Prime]
    (φ : Multiplicative (ZMod p) →* ZMod p) :
    ¬ Function.Injective φ := by
  intro hinj
  have hψ : Function.Injective (multiplicativeToUnits φ) := by
    intro g h e
    apply hinj
    exact congrArg Units.val e
  have hc := Fintype.card_le_of_injective (multiplicativeToUnits φ) hψ
  have hsource : Fintype.card (Multiplicative (ZMod p)) = p := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hsource, ZMod.card_units] at hc
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  omega

/-- `1 × 1` 矩阵表示就是标量表示，因此有限域加法群也不能忠实作用于
一维线性状态空间。 -/
theorem no_injective_additive_zmod_matrix_one
    {p : ℕ} [Fact p.Prime]
    (R : MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 1) :
    False := by
  let φ : Multiplicative (ZMod p) →* ZMod p := {
    toFun := fun g => R.toFun g 0 0
    map_one' := by
      simpa using congrFun (congrFun R.map_one 0) 0
    map_mul' := by
      intro g h
      rw [R.map_mul]
      simp [Matrix.mul_apply] }
  have hφ : Function.Injective φ := by
    intro g h e
    apply R.injective
    funext i j
    fin_cases i
    fin_cases j
    exact e
  exact no_injective_additive_zmod_to_scalar φ hφ

noncomputable def additive_zmod_matrix_two_rep {p : ℕ} [Fact p.Prime] :
    MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 2 := by
  exact {
    toFun := fun g => additiveZmodUnipotent g
    map_mul := by
      intro g h
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [additiveZmodUnipotent, Matrix.mul_apply, Fin.sum_univ_two]
      · change Multiplicative.toAdd g + Multiplicative.toAdd h =
          Multiplicative.toAdd h + Multiplicative.toAdd g * 1
        ring
    map_one := by
      funext i j
      fin_cases i <;> fin_cases j
      · simp [additiveZmodUnipotent]
      · change (0 : ZMod p) = 0
        rfl
      · simp [additiveZmodUnipotent]
      · simp [additiveZmodUnipotent]
    injective := by
      intro g h e
      have e01 := congrFun (congrFun e 0) 1
      change Multiplicative.toAdd g = Multiplicative.toAdd h at e01
      have : Multiplicative.toAdd g = Multiplicative.toAdd h := e01
      exact Multiplicative.toAdd.injective this
  }

/-- The standard homogeneous vector `![0,1]` is cyclic for the unipotent
representation: its orbit is `![g,1]`, so the first coordinate recovers `g`.
This is the extra condition needed when a matrix representation is used as a
summary state rather than merely as a faithful action on all vectors. -/
theorem additive_zmod_matrix_two_cyclic
    {p : ℕ} [Fact p.Prime] :
    Function.Injective (fun g : Multiplicative (ZMod p) =>
      Matrix.mulVec (additive_zmod_matrix_two_rep.toFun g)
        (![0, 1] : Fin 2 → ZMod p)) := by
  intro g h e
  have e0 := congrFun e 0
  simp [additive_zmod_matrix_two_rep, additiveZmodUnipotent,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0
  have egh : Multiplicative.toAdd g = Multiplicative.toAdd h := by
    calc
      Multiplicative.toAdd g = Multiplicative.toAdd g * 1 := (mul_one _).symm
      _ = Multiplicative.toAdd h * 1 := e0
      _ = Multiplicative.toAdd h := mul_one _
  exact Multiplicative.toAdd.injective egh

theorem no_injective_additive_zmod_matrix_zero
    {p : ℕ} [Fact p.Prime]
    (R : MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 0) :
    False := by
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h01' : Multiplicative.toAdd.symm (0 : ZMod p) ≠
      Multiplicative.toAdd.symm (1 : ZMod p) := by
    intro h
    apply h01
    exact congrArg Multiplicative.toAdd h
  apply h01'
  apply R.injective
  funext i j
  exact Fin.elim0 i

theorem no_additive_zmod_finite_cyclic_rep_zero
    {p : ℕ} [Fact p.Prime]
    (R : FiniteCyclicRep (Multiplicative (ZMod p)) (Fin 0 → ZMod p)) :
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

/-! 头条定理的第一版实例：在同一个一维状态预算上，任意变换可以容纳
`𝔽_p` 加法群，而一维线性矩阵范畴不行。 -/
theorem additive_zmod_set_one_but_linear_one_impossible
    {p : ℕ} [Fact p.Prime] :
    Nonempty (FiniteCyclicRep (Multiplicative (ZMod p)) (Fin 1 → ZMod p)) ∧
      ¬ Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 1) := by
  constructor
  · apply finiteCyclicRep_of_card_le 1
    simp [ZMod.card]
  · intro h
    obtain ⟨R⟩ := h
    exact no_injective_additive_zmod_matrix_one R

theorem additive_zmod_linear_dimension_two
    {p : ℕ} [Fact p.Prime] :
    (¬ Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 0)) ∧
      (¬ Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 1)) ∧
      Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 2) := by
  refine ⟨?_, ?_, ⟨additive_zmod_matrix_two_rep⟩⟩
  · intro h
    obtain ⟨R⟩ := h
    exact no_injective_additive_zmod_matrix_zero R
  · intro h
    obtain ⟨R⟩ := h
    exact no_injective_additive_zmod_matrix_one R

theorem additive_zmod_set_dimension_one
    {p : ℕ} [Fact p.Prime] :
    (¬ Nonempty (FiniteCyclicRep (Multiplicative (ZMod p)) (Fin 0 → ZMod p))) ∧
      Nonempty (FiniteCyclicRep (Multiplicative (ZMod p)) (Fin 1 → ZMod p)) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨R⟩ := h
    exact no_additive_zmod_finite_cyclic_rep_zero R
  · apply finiteCyclicRep_of_card_le 1
    simp [ZMod.card]

theorem additive_zmod_exact_capacity_gap
    {p : ℕ} [Fact p.Prime] :
    ((¬ Nonempty (FiniteCyclicRep (Multiplicative (ZMod p)) (Fin 0 → ZMod p))) ∧
      Nonempty (FiniteCyclicRep (Multiplicative (ZMod p)) (Fin 1 → ZMod p))) ∧
    ((¬ Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 0)) ∧
      (¬ Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 1)) ∧
      Nonempty (MatrixFaithfulRep (Multiplicative (ZMod p)) (ZMod p) 2)) := by
  exact ⟨additive_zmod_set_dimension_one, additive_zmod_linear_dimension_two⟩

end Fugue

