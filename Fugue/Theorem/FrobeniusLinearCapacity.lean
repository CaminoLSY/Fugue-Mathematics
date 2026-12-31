/-
# FrobeniusLinearCapacity：Frobenius 可观测商的精确类别容量差

商幺半群与 `Multiplicative (ZMod p)` 构成幺半群等价。
沿此等价运输忠实循环集合表示和忠实矩阵表示，可将抽象容量差
`d_set = 1, d_lin = 2` 落到具体 Frobenius 多项式复合族。
-/

import Fugue.Theorem.FrobeniusUnitalQuotient
import Fugue.Theorem.AffineCyclicRep
import Fugue.Theorem.LinearCyclicRep
import Fugue.Theorem.LinearSummaryBridge

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime]

abbrev FrobeniusQuotient (p : ℕ) [Fact p.Prime] :=
  ↥(quotientMonoid (frobeniusP : ZMod p → Polynomial (ZMod p)))

private noncomputable def frobGenerator (s : ZMod p) : PolyComp (ZMod p) :=
  frobeniusP s

private lemma frobGenerator_mem (s : ZMod p) :
    frobGenerator s ∈ compMonoid (frobeniusP : ZMod p → Polynomial (ZMod p)) := by
  exact Submonoid.subset_closure ⟨s, rfl⟩

private noncomputable def frobCoord (s : Multiplicative (ZMod p)) : FrobeniusQuotient p :=
  ⟨((frobGenerator (Multiplicative.toAdd s) : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient),
    Submonoid.mem_map.mpr ⟨frobGenerator (Multiplicative.toAdd s),
      frobGenerator_mem _, rfl⟩⟩

private lemma frobGenerator_zero_eq_one :
    ((frobGenerator (0 : ZMod p) : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) =
      ((1 : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) := by
  apply (Con.eq (evalCon (ZMod p))).mpr
  intro x
  show Polynomial.eval x (X ^ p + C (0 : ZMod p)) = Polynomial.eval x X
  rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card]
  simp only [add_zero]

private lemma frobGenerator_eval (s x : ZMod p) :
    PolyComp.eval (frobGenerator s) x = x + s := by
  show Polynomial.eval x (X ^ p + C s) = x + s
  rw [eval_add, eval_pow, eval_X, eval_C, ZMod.pow_card]

private noncomputable def frobCoordHom :
    Multiplicative (ZMod p) →* FrobeniusQuotient p where
  toFun := frobCoord
  map_one' := by
    apply Subtype.ext
    change ((frobGenerator (Multiplicative.toAdd 1) : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) = _
    rw [show Multiplicative.toAdd (1 : Multiplicative (ZMod p)) = 0 by rfl]
    exact frobGenerator_zero_eq_one
  map_mul' := by
    intro s t
    apply Subtype.ext
    change ((frobGenerator (Multiplicative.toAdd (s * t)) : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) =
      ((frobGenerator (Multiplicative.toAdd s) : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) *
      ((frobGenerator (Multiplicative.toAdd t) : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient)
    rw [show Multiplicative.toAdd (s * t) =
      Multiplicative.toAdd s + Multiplicative.toAdd t by rfl]
    rw [← Con.coe_mul, Con.eq]
    intro x
    show Polynomial.eval x
      (X ^ p + C (Multiplicative.toAdd s + Multiplicative.toAdd t)) =
      PolyComp.eval (frobGenerator (Multiplicative.toAdd s) *
        frobGenerator (Multiplicative.toAdd t)) x
    rw [PolyComp.eval_mul, frobGenerator_eval, frobGenerator_eval]
    simp [add_comm, add_left_comm]

private lemma frobCoordHom_injective : Function.Injective (frobCoordHom (p := p)) := by
  intro s t h
  apply Multiplicative.toAdd.injective
  have hv := congrArg Subtype.val h
  have h0 := congrArg
    (fun q : (evalCon (ZMod p)).Quotient => evalClass q 0) hv
  change evalClass
      ((frobGenerator (Multiplicative.toAdd s) : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) 0 =
    evalClass
      ((frobGenerator (Multiplicative.toAdd t) : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) 0 at h0
  rw [evalClass_coe, evalClass_coe] at h0
  rw [frobGenerator_eval, frobGenerator_eval] at h0
  simpa using h0

private lemma frobCoordHom_surjective : Function.Surjective (frobCoordHom (p := p)) := by
  intro q
  have hqsem : (q : (evalCon (ZMod p)).Quotient) ∈
      quotientSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)) := by
    have hqmon : (q : (evalCon (ZMod p)).Quotient) ∈
        (quotientMonoid (frobeniusP : ZMod p → Polynomial (ZMod p))).toSubsemigroup :=
      q.property
    rw [frobenius_quotient_monoid_eq_semigroup] at hqmon
    exact hqmon
  obtain ⟨g, hg, hqg⟩ := Subsemigroup.mem_map.mp hqsem
  let g' : compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)) := ⟨g, hg⟩
  refine ⟨Multiplicative.toAdd.symm (FrobeniusRep.shift p g'), ?_⟩
  apply Subtype.ext
  exact (frobenius_quotient_eq_generator g').symm.trans hqg

/-- Frobenius 复合族的 eval 商幺半群与 `𝔽_p` 加法群同构。 -/
noncomputable def frobeniusQuotientMulEquiv :
    Multiplicative (ZMod p) ≃* FrobeniusQuotient p :=
  MulEquiv.ofBijective frobCoordHom
    ⟨frobCoordHom_injective, frobCoordHom_surjective⟩

private def FiniteCyclicRep.transport {M N V : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) (R : FiniteCyclicRep M V) : FiniteCyclicRep N V where
  toFun := fun n => R.toFun (e.symm n)
  map_mul := by
    intro g h
    simpa only [e.symm.map_mul] using R.map_mul (e.symm g) (e.symm h)
  injective := by
    intro g h egh
    apply e.symm.injective
    exact R.injective egh
  v₀ := R.v₀
  cyclic := by
    intro g h egh
    apply e.symm.injective
    exact R.cyclic egh

/-- 具体 Frobenius 商的集合变换容量为 1，矩阵线性容量为 2。 -/
theorem frobenius_exact_capacity_gap :
    ((¬ Nonempty (FiniteCyclicRep (FrobeniusQuotient p) (Fin 0 → ZMod p))) ∧
      Nonempty (FiniteCyclicRep (FrobeniusQuotient p) (Fin 1 → ZMod p))) ∧
    ((¬ Nonempty (MatrixFaithfulRep (FrobeniusQuotient p) (ZMod p) 0)) ∧
      (¬ Nonempty (MatrixFaithfulRep (FrobeniusQuotient p) (ZMod p) 1)) ∧
      Nonempty (MatrixFaithfulRep (FrobeniusQuotient p) (ZMod p) 2)) := by
  obtain ⟨⟨hset0, ⟨Rset⟩⟩, hlin0, hlin1, ⟨Rlin⟩⟩ :=
    additive_zmod_exact_capacity_gap (p := p)
  refine ⟨⟨?_, ⟨FiniteCyclicRep.transport frobeniusQuotientMulEquiv Rset⟩⟩,
    ?_, ?_, ⟨MatrixFaithfulRep.transport frobeniusQuotientMulEquiv Rlin⟩⟩
  · intro h
    obtain ⟨R⟩ := h
    apply hset0
    exact ⟨FiniteCyclicRep.transport frobeniusQuotientMulEquiv.symm R⟩
  · intro h
    obtain ⟨R⟩ := h
    apply hlin0
    exact ⟨MatrixFaithfulRep.transport frobeniusQuotientMulEquiv.symm R⟩
  · intro h
    obtain ⟨R⟩ := h
    apply hlin1
    exact ⟨MatrixFaithfulRep.transport frobeniusQuotientMulEquiv.symm R⟩

/-- 具体 Frobenius 商的线性**循环**容量也精确为 `2`：
矩阵忠实性之外显式保留了一个可观测循环向量。 -/
theorem frobenius_linear_cyclic_capacity_gap :
    (¬ Nonempty (LinearCyclicRep (FrobeniusQuotient p) (ZMod p) 0)) ∧
      (¬ Nonempty (LinearCyclicRep (FrobeniusQuotient p) (ZMod p) 1)) ∧
      Nonempty (LinearCyclicRep (FrobeniusQuotient p) (ZMod p) 2) := by
  obtain ⟨h0, h1, ⟨R2⟩⟩ :=
    additive_zmod_linear_cyclic_dimension_gap (p := p)
  refine ⟨?_, ?_, ⟨LinearCyclicRep.transport frobeniusQuotientMulEquiv R2⟩⟩
  · intro h
    obtain ⟨R⟩ := h
    apply h0
    exact ⟨LinearCyclicRep.transport frobeniusQuotientMulEquiv.symm R⟩
  · intro h
    obtain ⟨R⟩ := h
    apply h1
    exact ⟨LinearCyclicRep.transport frobeniusQuotientMulEquiv.symm R⟩

/-- Frobenius 商的仿射容量精确为 `1`：零维没有足够的循环轨道，
一维平移作用实现上界。 -/
theorem frobenius_affine_capacity_one :
    (¬ Nonempty (AffineCyclicRep (FrobeniusQuotient p) (ZMod p) 0)) ∧
      Nonempty (AffineCyclicRep (FrobeniusQuotient p) (ZMod p) 1) := by
  obtain ⟨h0, ⟨R1⟩⟩ := additive_zmod_affine_dimension_one (p := p)
  refine ⟨?_, ⟨AffineCyclicRep.transport frobeniusQuotientMulEquiv R1⟩⟩
  · intro h
    obtain ⟨R⟩ := h
    apply h0
    exact ⟨AffineCyclicRep.transport frobeniusQuotientMulEquiv.symm R⟩

/-- Frobenius 商的第一版容量阶梯：
任意变换和仿射范畴都在一维达到，真正的齐次线性范畴需要二维。 -/
theorem frobenius_capacity_ladder :
    ((¬ Nonempty (FiniteCyclicRep (FrobeniusQuotient p) (Fin 0 → ZMod p))) ∧
      Nonempty (FiniteCyclicRep (FrobeniusQuotient p) (Fin 1 → ZMod p))) ∧
    ((¬ Nonempty (AffineCyclicRep (FrobeniusQuotient p) (ZMod p) 0)) ∧
      Nonempty (AffineCyclicRep (FrobeniusQuotient p) (ZMod p) 1)) ∧
    ((¬ Nonempty (LinearCyclicRep (FrobeniusQuotient p) (ZMod p) 0)) ∧
      (¬ Nonempty (LinearCyclicRep (FrobeniusQuotient p) (ZMod p) 1)) ∧
      Nonempty (LinearCyclicRep (FrobeniusQuotient p) (ZMod p) 2)) := by
  exact ⟨frobenius_exact_capacity_gap.1,
    frobenius_affine_capacity_one, frobenius_linear_cyclic_capacity_gap⟩

/-- Frobenius 的二维线性循环见证可以直接回到残差摘要侧：
线性范畴的二维上界在同一维数给出一个 `FaithfulSummaryWitness`。
这只是表示到摘要的单向运输，不改变 `d_set = 1 < d_lin = 2` 的容量差。 -/
theorem frobenius_linear_summary_bridge :
    Nonempty (FaithfulSummaryWitness
      (frobeniusP : ZMod p → Polynomial (ZMod p)) 2) := by
  obtain ⟨R⟩ := (frobenius_linear_cyclic_capacity_gap (p := p)).2.2
  exact faithful_summary_of_linear_cyclic_rep
    (frobeniusP : ZMod p → Polynomial (ZMod p)) R

end Fugue
