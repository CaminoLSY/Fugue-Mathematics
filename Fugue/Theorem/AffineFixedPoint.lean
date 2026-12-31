/-
# AffineFixedPoint：非模情形的仿射—线性相变

有限群仿射作用的平移项是一个一阶 cocycle。若群阶在系数域中可逆，
对零态轨道取平均就得到全局不动点；以该不动点为原点，仿射循环表示
可以在同一维度内重新中心化为线性循环表示。

因此 `+1` 间隙不是所有仿射作用的普遍代价：它只能出现在群阶在系数域
中不可逆的模情形。`PerfectPacking.lean` 中的 `F_p^n` 平移族正好落在
这个例外相区。
-/

import Fugue.Theorem.AffineToLinear

namespace Fugue

open scoped BigOperators

/-! ## 有限群平均给出仿射不动点 -/

/--
若有限群的阶在系数域 `K` 中非零，则任意仿射循环表示都有全局不动点。

显式不动点是零态轨道的平均：

\[
  w = |G|^{-1} \sum_{h\in G} b_h.
\]

左乘 `g` 只是重排有限和，而 cocycle 方程
`b_(g*h) = A_g b_h + b_g` 恰好说明该平均被每个仿射变换固定。
-/
theorem affine_fixed_point_of_card_ne_zero
    {G K : Type*} [Group G] [Fintype G] [Field K]
    {D : ℕ} (R : AffineCyclicRep G K D)
    (hcard : (Fintype.card G : K) ≠ 0) :
    ∃ w : Fin D → K, ∀ g : G,
      Matrix.mulVec (R.linear g) w + R.offset g = w := by
  let c : K := (Fintype.card G : K)⁻¹
  let w : Fin D → K := c • ∑ h : G, R.offset h
  refine ⟨w, ?_⟩
  intro g
  calc
    Matrix.mulVec (R.linear g) w + R.offset g =
        c • Matrix.mulVec (R.linear g) (∑ h : G, R.offset h) + R.offset g := by
      change Matrix.mulVec (R.linear g) (c • ∑ h : G, R.offset h) + R.offset g = _
      rw [Matrix.mulVec_smul]
    _ = c • (∑ h : G, Matrix.mulVec (R.linear g) (R.offset h)) + R.offset g := by
      rw [Matrix.mulVec_sum]
    _ = c • ((∑ h : G, Matrix.mulVec (R.linear g) (R.offset h)) +
        ∑ h : G, R.offset g) := by
      rw [Finset.sum_const]
      rw [smul_add]
      rw [← Nat.cast_smul_eq_nsmul K]
      rw [smul_smul]
      have hcn : c * (Fintype.card G : K) = 1 := by
        dsimp [c]
        exact inv_mul_cancel₀ hcard
      change c • (∑ h : G, Matrix.mulVec (R.linear g) (R.offset h)) +
        R.offset g =
        c • (∑ h : G, Matrix.mulVec (R.linear g) (R.offset h)) +
          (c * (Fintype.card G : K)) • R.offset g
      rw [hcn, one_smul]
    _ = c • (∑ h : G,
        (Matrix.mulVec (R.linear g) (R.offset h) + R.offset g)) := by
      rw [Finset.sum_add_distrib]
    _ = c • (∑ h : G, R.offset (g * h)) := by
      congr 2
      funext h
      exact (R.map_offset g h).symm
    _ = c • (∑ h : G, R.offset h) := by
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => R.offset h)
    _ = w := rfl

private lemma affine_orbit_shift
    {G K : Type*} [Monoid G] [Field K]
    {D : ℕ} (R : AffineCyclicRep G K D)
    (w : Fin D → K)
    (hw : ∀ g : G,
      Matrix.mulVec (R.linear g) w + R.offset g = w) (g : G) :
    Matrix.mulVec (R.linear g) (R.v₀ - w) =
      (Matrix.mulVec (R.linear g) R.v₀ + R.offset g) - w := by
  have hAw : Matrix.mulVec (R.linear g) w = w - R.offset g :=
    (eq_sub_iff_add_eq).2 (hw g)
  rw [Matrix.mulVec_sub, hAw]
  abel

/-! ## 不动点中心化与同维线性化 -/

/-- 有限群阶可逆时，仿射循环表示可在同一维度内中心化为线性表示。 -/
theorem affine_cyclic_to_linear_of_card_ne_zero
    {G K : Type*} [Group G] [Fintype G] [Field K]
    {D : ℕ} (R : AffineCyclicRep G K D)
    (hcard : (Fintype.card G : K) ≠ 0) :
    Nonempty (LinearCyclicRep G K D) := by
  obtain ⟨w, hw⟩ := affine_fixed_point_of_card_ne_zero R hcard
  refine ⟨{
    rep := {
      toFun := R.linear
      map_mul := R.map_linear
      map_one := R.map_one_linear
      injective := by
        intro g h egh
        apply R.injective
        apply Prod.ext egh
        have hfixed :
            Matrix.mulVec (R.linear g) w + R.offset g =
              Matrix.mulVec (R.linear h) w + R.offset h := by
          rw [hw g, hw h]
        rw [egh] at hfixed
        exact add_left_cancel hfixed }
    v₀ := R.v₀ - w
    cyclic := by
      intro g h egh
      apply R.cyclic
      change Matrix.mulVec (R.linear g) R.v₀ + R.offset g =
        Matrix.mulVec (R.linear h) R.v₀ + R.offset h
      change Matrix.mulVec (R.linear g) (R.v₀ - w) =
        Matrix.mulVec (R.linear h) (R.v₀ - w) at egh
      have eorbit :
          (Matrix.mulVec (R.linear g) R.v₀ + R.offset g) - w =
            (Matrix.mulVec (R.linear h) R.v₀ + R.offset h) - w := by
        rw [← affine_orbit_shift R w hw g,
          ← affine_orbit_shift R w hw h, egh]
      have eadd := congrArg (fun z : Fin D → K => z + w) eorbit
      simpa [sub_eq_add_neg] using eadd }⟩

/--
在群阶可逆的有限群/域情形，仿射循环表示与线性循环表示的存在性完全
相同。反向由零平移忘却给出，正向由有限群平均和不动点中心化给出。
-/
theorem affine_linear_nonempty_iff_of_card_ne_zero
    {G K : Type*} [Group G] [Fintype G] [Field K]
    {D : ℕ} (hcard : (Fintype.card G : K) ≠ 0) :
    Nonempty (AffineCyclicRep G K D) ↔
      Nonempty (LinearCyclicRep G K D) := by
  constructor
  · rintro ⟨R⟩
    exact affine_cyclic_to_linear_of_card_ne_zero R hcard
  · rintro ⟨R⟩
    exact ⟨linear_cyclic_to_affine R⟩

end Fugue
