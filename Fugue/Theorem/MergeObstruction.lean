/-
# MergeObstruction：轨道复合律的幂等性阻碍

如果一个 merge 只在循环轨道上编码反序乘法，并且与整个线性作用等变，
那么单位元轨道先给出 `merge v₀ v₀ = v₀`；再把该等式施加到任意元素的
作用上，就得到 `act s v₀ = act (s*s) v₀`。循环单射性于是迫使
`s*s = s`。

这说明“线性作用 + 一个等变二元 merge”对任何含非幂等元的商幺半群
都是空的；对非平凡群则更强，直接强迫群为平凡群。该阻碍与维数、域的
特征和具体多项式公式无关。
-/

import Fugue.Theorem.LinearCyclicRep

namespace Fugue

/-! ## 通用线性轨道 merge 接口 -/

/--
完全不预设线性结构的轨道 merge 接口。这个抽象层只记录作用的单位元律、
乘法律、一个基态、轨道上的反序复合律和全局等变性；因此下面的幂等化
结论实际上与矩阵、域和维数无关。
-/
structure OrbitMergeWitness (M X : Type*) [Monoid M] where
  act : M → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  v₀ : X
  merge : X → X → X
  merge_orbit_law : ∀ a b : M,
    merge (act a v₀) (act b v₀) = act (b * a) v₀
  merge_equivariant : ∀ (s : M) (x y : X),
    act s (merge x y) = merge (act s x) (act s y)

/-- 轨道 merge 在任意作用上都把每个元和它的平方识别起来。 -/
theorem orbit_merge_forces_idempotentization
    {M X : Type*} [Monoid M]
    (R : OrbitMergeWitness M X) :
    ∀ s : M, R.act s R.v₀ = R.act (s * s) R.v₀ := by
  intro s
  have hone : R.act (1 : M) R.v₀ = R.v₀ := R.act_one _
  have hol1 := R.merge_orbit_law (1 : M) (1 : M)
  rw [mul_one, hone] at hol1
  have hols := R.merge_orbit_law s s
  have heq := R.merge_equivariant s R.v₀ R.v₀
  rw [hol1, hols] at heq
  exact heq

/-- 线性循环作用在状态空间上的写法。 -/
def cyclicMergeAct {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : LinearCyclicRep M K D) (s : M) (v : Fin D → K) : Fin D → K :=
  Matrix.mulVec (R.rep.toFun s) v

/--
一个只要求轨道复合律和作用等变性的 merge 见证。

没有把结合律加入结构：幂等性阻碍只使用下面两个字段，因此结论对更宽
的 merge 候选类成立。
-/
structure CyclicMergeRep (M K : Type*) [Monoid M] [Semiring K] (D : ℕ) where
  rep : LinearCyclicRep M K D
  merge : (Fin D → K) → (Fin D → K) → (Fin D → K)
  merge_orbit_law : ∀ a b : M,
    merge (cyclicMergeAct rep a rep.v₀) (cyclicMergeAct rep b rep.v₀) =
      cyclicMergeAct rep (b * a) rep.v₀
  merge_equivariant : ∀ (s : M) (x y : Fin D → K),
    cyclicMergeAct rep s (merge x y) =
      merge (cyclicMergeAct rep s x) (cyclicMergeAct rep s y)

/-- 把线性 merge 见证忘却为任意状态作用上的见证。 -/
def CyclicMergeRep.toOrbitMergeWitness
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : CyclicMergeRep M K D) :
    OrbitMergeWitness M (Fin D → K) where
  act := cyclicMergeAct R.rep
  act_one := by
    intro x
    show Matrix.mulVec (R.rep.rep.toFun (1 : M)) x = x
    rw [R.rep.rep.map_one, Matrix.one_mulVec]
  act_mul := by
    intro g h x
    show Matrix.mulVec (R.rep.rep.toFun (g * h)) x =
      Matrix.mulVec (R.rep.rep.toFun g)
        (Matrix.mulVec (R.rep.rep.toFun h) x)
    rw [R.rep.rep.map_mul]
    exact (Matrix.mulVec_mulVec x (R.rep.rep.toFun g)
      (R.rep.rep.toFun h)).symm
  v₀ := R.rep.v₀
  merge := R.merge
  merge_orbit_law := R.merge_orbit_law
  merge_equivariant := R.merge_equivariant

/-! ## 幂等性与群阻碍 -/

/-- 轨道 merge 律 + 等变性迫使每个作用元幂等。 -/
theorem cyclic_merge_forces_idempotent
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (R : CyclicMergeRep M K D) :
    ∀ s : M, s * s = s := by
  intro s
  exact (R.rep.cyclic
    (orbit_merge_forces_idempotentization R.toOrbitMergeWitness s)).symm

/-- 含非幂等元的幺半群不可能拥有这种轨道 merge。 -/
theorem cyclic_merge_absent_of_nonidempotent
    {M K : Type*} [Monoid M] [Semiring K] {D : ℕ}
    (hbad : ∃ s : M, s * s ≠ s) :
    ¬ Nonempty (CyclicMergeRep M K D) := by
  rintro ⟨R⟩
  obtain ⟨s, hs⟩ := hbad
  exact hs (cyclic_merge_forces_idempotent R s)

/-- 对群而言，轨道 merge 见证会把整个群压成平凡群。 -/
theorem cyclic_merge_forces_subsingleton_group
    {G K : Type*} [Group G] [Semiring K] {D : ℕ}
    (R : CyclicMergeRep G K D) :
    Subsingleton G := by
  letI : Subsingleton G := ⟨fun a b => by
    have ha := cyclic_merge_forces_idempotent R a
    have hb := cyclic_merge_forces_idempotent R b
    have ha1 : a = 1 := by
      have h := congrArg (fun x => a⁻¹ * x) ha
      simpa [mul_assoc] using h
    have hb1 : b = 1 := by
      have h := congrArg (fun x => b⁻¹ * x) hb
      simpa [mul_assoc] using h
    exact ha1.trans hb1.symm⟩
  infer_instance

end Fugue
