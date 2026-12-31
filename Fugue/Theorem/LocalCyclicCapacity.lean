/-
# LocalCyclicCapacity：局部单位元与同维表示限制

Green H-类的群单位元可能是全幺半群中的幂等元，而不是全局单位元。
因此本文件允许仅保乘法的单射 `H →ₙ* M`。矩阵 `E = ρ(e(1))`
是投影；补上 `I-E` 可在同一维数把局部表示恢复为含单位表示，且
取循环态 `E v₀` 保持原有轨道单射性。
-/

import Fugue.Theorem.CyclicCapacity

namespace Fugue

/--
仅保乘法的单射也能同维限制循环线性表示。系数需要环以构造 `I-E`；
不要求源对象为群，也不要求源单位元映到目标单位元。
-/
def LinearCyclicRep.restrictMulHom
    {H M K : Type*} [Monoid H] [Monoid M] [Ring K] {D : ℕ}
    (R : LinearCyclicRep M K D) (e : H →ₙ* M) (he : Function.Injective e) :
    LinearCyclicRep H K D := by
  let B : H → Matrix (Fin D) (Fin D) K := fun g => R.rep.toFun (e g)
  let E := B 1
  let C := 1 - E
  have hmul : ∀ g h, B (g * h) = B g * B h := by
    intro g h
    dsimp only [B]
    rw [e.map_mul, R.rep.map_mul]
  have hBE : ∀ g, B g * E = B g := by
    intro g
    exact (hmul g 1).symm.trans (congrArg B (mul_one g))
  have hEB : ∀ g, E * B g = B g := by
    intro g
    exact (hmul 1 g).symm.trans (congrArg B (one_mul g))
  have hBC : ∀ g, B g * C = 0 := by
    intro g
    dsimp only [C]
    rw [mul_sub, mul_one, hBE, sub_self]
  have hCB : ∀ g, C * B g = 0 := by
    intro g
    dsimp only [C]
    rw [sub_mul, one_mul, hEB, sub_self]
  have hCE : C * E = 0 := hCB 1
  have hCC : C * C = C := by
    change C * (1 - E) = C
    rw [mul_sub, mul_one, hCE, sub_zero]
  have horbit : ∀ g, Matrix.mulVec (B g + C) (Matrix.mulVec E R.v₀) =
      Matrix.mulVec (R.rep.toFun (e g)) R.v₀ := by
    intro g
    calc
      Matrix.mulVec (B g + C) (Matrix.mulVec E R.v₀) =
          Matrix.mulVec ((B g + C) * E) R.v₀ :=
        Matrix.mulVec_mulVec R.v₀ (B g + C) E
      _ = Matrix.mulVec (R.rep.toFun (e g)) R.v₀ := by
        rw [add_mul, hBE, hCE, add_zero]
  exact {
    rep := {
      toFun := fun g => B g + C
      map_mul := by
        intro g h
        rw [hmul, add_mul, mul_add, mul_add, hBC, hCB, hCC, add_zero, zero_add]
      map_one := by
        change E + (1 - E) = 1
        abel
      injective := by
        intro g h hab
        apply he
        apply R.cyclic
        have hv := congrArg (fun A => Matrix.mulVec A (Matrix.mulVec E R.v₀)) hab
        exact (horbit g).symm.trans (hv.trans (horbit h)) }
    v₀ := Matrix.mulVec E R.v₀
    cyclic := by
      intro g h hab
      apply he
      apply R.cyclic
      exact (horbit g).symm.trans (hab.trans (horbit h)) }

/-- 局部幺半群的线性循环容量是整个幺半群容量的下界。 -/
theorem linear_dimension_le_of_injective_mulHom
    {H M K : Type*} [Monoid H] [Monoid M] [Ring K]
    (e : H →ₙ* M) (he : Function.Injective e) :
    linearCyclicDimension H K ≤ linearCyclicDimension M K :=
  minimumDimension_mono (fun _ h => h.map (fun R => R.restrictMulHom e he))

/-- 含秩 `n>0` 的局部 `F_p^n` 子群，线性循环维数至少是 `n+1`。 -/
theorem local_translation_linear_dimension_lower_bound
    {M : Type*} [Monoid M] {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (e : Multiplicative (Fin n → ZMod p) →ₙ* M) (he : Function.Injective e) :
    ((n + 1 : ℕ) : WithTop ℕ) ≤ linearCyclicDimension M (ZMod p) := by
  rw [← (vector_translation_numeric_gap (p := p) hn).2]
  exact linear_dimension_le_of_injective_mulHom e he

end Fugue
