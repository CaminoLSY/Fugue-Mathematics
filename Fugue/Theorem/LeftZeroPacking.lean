/-
# LeftZeroPacking：吸收态纤维带来的额外容量因子

若 `z*g=z` 且循环轨道 `ρ(z)v₀` 非零，则整个轨道位于同一个非零
线性纤维。把各轨道点沿 `v₀` 作标量平移，给出 `M×K` 到 `K^D`
的单射。因此线性循环容量满足 `|M|*|K| ≤ |K|^D`。
若另有 `t*z=t` 且 `t≠z`，轨道单射性自动保证该非零条件。
-/

import Fugue.Theorem.LinearCyclicRep

namespace Fugue

theorem linear_cyclic_left_zero_orbit_ne_zero
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : LinearCyclicRep M K D) (z t : M)
    (htz : t * z = t) (hne : t ≠ z) :
    Matrix.mulVec (R.rep.toFun z) R.v₀ ≠ 0 := by
  intro hz
  have ht : Matrix.mulVec (R.rep.toFun t) R.v₀ = 0 := by
    calc
      Matrix.mulVec (R.rep.toFun t) R.v₀ =
          Matrix.mulVec (R.rep.toFun (t * z)) R.v₀ := by rw [htz]
      _ = Matrix.mulVec (R.rep.toFun t)
          (Matrix.mulVec (R.rep.toFun z) R.v₀) := by
        rw [R.rep.map_mul]
        exact (Matrix.mulVec_mulVec R.v₀ (R.rep.toFun t) (R.rep.toFun z)).symm
      _ = 0 := by rw [hz, Matrix.mulVec_zero]
  exact hne (R.cyclic (ht.trans hz.symm))

theorem linear_cyclic_left_zero_fiber_bound
    {M K : Type*} [Monoid M] [Field K] [Fintype M] [Fintype K] {D : ℕ}
    (R : LinearCyclicRep M K D) (z : M) (hz : ∀ g, z * g = z)
    (hzero : Matrix.mulVec (R.rep.toFun z) R.v₀ ≠ 0) :
    Fintype.card M * Fintype.card K ≤ Fintype.card K ^ D := by
  classical
  let orbit := fun g => Matrix.mulVec (R.rep.toFun g) R.v₀
  let w := orbit z
  have hw : ∃ i, w i ≠ 0 := by
    by_contra h
    apply hzero
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hw
  have hcollapse : ∀ g, Matrix.mulVec (R.rep.toFun z) (orbit g) = w := by
    intro g
    change Matrix.mulVec (R.rep.toFun z)
      (Matrix.mulVec (R.rep.toFun g) R.v₀) = Matrix.mulVec (R.rep.toFun z) R.v₀
    rw [Matrix.mulVec_mulVec, ← R.rep.map_mul, hz]
  let f : M × K → (Fin D → K) := fun a => orbit a.1 + a.2 • R.v₀
  have hinj : Function.Injective f := by
    intro a b hab
    change orbit a.1 + a.2 • R.v₀ = orbit b.1 + b.2 • R.v₀ at hab
    have hlin := congrArg (fun v => Matrix.mulVec (R.rep.toFun z) v) hab
    change Matrix.mulVec (R.rep.toFun z) (orbit a.1 + a.2 • R.v₀) =
      Matrix.mulVec (R.rep.toFun z) (orbit b.1 + b.2 • R.v₀) at hlin
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hcollapse] at hlin
    have hscalar : a.2 • w = b.2 • w := add_left_cancel hlin
    have hc : a.2 = b.2 := by
      apply mul_right_cancel₀ hi
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hscalar i
    have horbit : orbit a.1 = orbit b.1 := by
      apply add_right_cancel (b := b.2 • R.v₀)
      simpa only [hc] using hab
    exact Prod.ext (R.cyclic horbit) hc
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

/-- 两个兼容的不同吸收元把非零条件从表示假设提升为单子的结构条件。 -/
theorem linear_cyclic_left_zero_pair_bound
    {M K : Type*} [Monoid M] [Field K] [Fintype M] [Fintype K] {D : ℕ}
    (R : LinearCyclicRep M K D) (z t : M)
    (hz : ∀ g, z * g = z) (htz : t * z = t) (hne : t ≠ z) :
    Fintype.card M * Fintype.card K ≤ Fintype.card K ^ D :=
  linear_cyclic_left_zero_fiber_bound R z hz
    (linear_cyclic_left_zero_orbit_ne_zero R z t htz hne)

/-- Distinct mutually absorbing orbit states are linearly independent. -/
theorem linear_cyclic_left_zero_pair_coefficients
    {M K : Type*} [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep M K D) (z t : M)
    (hzt : z * t = z) (htz : t * z = t) (hzz : z * z = z)
    (hne : t ≠ z) (a b : K)
    (h : a • Matrix.mulVec (R.rep.toFun z) R.v₀ +
      b • Matrix.mulVec (R.rep.toFun t) R.v₀ = 0) :
    a = 0 ∧ b = 0 := by
  let w := fun g => Matrix.mulVec (R.rep.toFun g) R.v₀
  have hact (g h : M) : Matrix.mulVec (R.rep.toFun g) (w h) = w (g * h) := by
    simp only [w, Matrix.mulVec_mulVec, R.rep.map_mul]
  have hw : w z ≠ 0 := linear_cyclic_left_zero_orbit_ne_zero R z t htz hne
  have hs := congrArg (fun v => Matrix.mulVec (R.rep.toFun z) v) h
  change Matrix.mulVec (R.rep.toFun z) (a • w z + b • w t) =
    Matrix.mulVec (R.rep.toFun z) 0 at hs
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hact, hzt, hzz,
    Matrix.mulVec_zero, ← add_smul] at hs
  have hab : a + b = 0 := (smul_eq_zero.mp hs).resolve_right hw
  have hb : b = -a := by linear_combination hab
  have hd : w z - w t ≠ 0 := by
    intro he
    exact hne (R.cyclic (sub_eq_zero.mp he)).symm
  have hh : a • (w z - w t) = 0 := by
    simpa [hb, smul_sub, sub_eq_add_neg, w] using h
  have ha : a = 0 := (smul_eq_zero.mp hh).resolve_right hd
  exact ⟨ha, by simpa [ha] using hb⟩

end Fugue
