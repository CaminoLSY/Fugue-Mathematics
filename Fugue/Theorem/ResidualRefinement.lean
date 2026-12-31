/-
# ResidualRefinement：观察加细的商映射与容量单调性

若 `fine` 的残差等价蕴含 `coarse` 的残差等价，则 `fine` 商自然满射到
`coarse` 商。因此观察越细，残差类只会变多；任何有限状态空间先能容纳
细商时，粗商的基数界自动成立。对带后缀作用的系统，这个满射还与商上的
作用交换，给出残差商的基本函子性。
-/

import Fugue.Theorem.ResidualQuotient
import Mathlib

namespace Fugue

/-! ## 观察细化与规范商映射 -/

/-- `fine` 比 `coarse` 至少保留同样多的观察区分能力。 -/
def ResidualRefines {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H) : Prop :=
  ∀ ⦃x y : S⦄, ResidualEquiv fine x y → ResidualEquiv coarse x y

/-- 细化是严格的：至少有一对状态被粗观察合并、却被细观察分开。 -/
def ResidualRefinementStrict {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H) : Prop :=
  ∃ x y : S, ResidualEquiv coarse x y ∧ ¬ ResidualEquiv fine x y

/-- 观察细化诱导的残差商满射。 -/
def residualRefinementMap {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse) :
    ResidualQuotient fine → ResidualQuotient coarse :=
  Quotient.map id (by
    intro x y hxy
    exact href hxy)

@[simp] theorem residualRefinementMap_mk {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse) (x : S) :
    residualRefinementMap fine coarse href
        (residualQuotientMk fine x) = residualQuotientMk coarse x := by
  exact Quotient.map_mk id _ x

/-- 每个粗残差类都有原始代表，故细商到粗商的规范映射是满射。 -/
theorem residualRefinementMap_surjective {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse) :
    Function.Surjective (residualRefinementMap fine coarse href) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨residualQuotientMk fine x,
    residualRefinementMap_mk fine coarse href x⟩

/-- 严格细化时，规范商满射不可能是单射。 -/
theorem residualRefinementMap_not_injective_of_strict {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse)
    (hstrict : ResidualRefinementStrict fine coarse) :
    ¬ Function.Injective (residualRefinementMap fine coarse href) := by
  rintro hinj
  obtain ⟨x, y, hcoarse, hfine⟩ := hstrict
  apply hfine
  have hq : residualQuotientMk fine x = residualQuotientMk fine y := by
    apply hinj
    rw [residualRefinementMap_mk, residualRefinementMap_mk]
    exact Quotient.sound hcoarse
  exact Quotient.exact hq

/-! ## 作用的自然性与基数单调性 -/

/-- 在同一状态/后缀作用下，细化商映射与残差商作用交换。 -/
theorem residualRefinementMap_act {S Y O H : Type*} [Monoid H]
    (fine coarse : ResidualActionSystem S Y O H)
    (href : ResidualRefines fine.toObservationSystem coarse.toObservationSystem)
    (hact : ∀ h x, fine.act h x = coarse.act h x)
    (h : H) (q : ResidualQuotient fine.toObservationSystem) :
    residualRefinementMap fine.toObservationSystem coarse.toObservationSystem href
        (residualQuotientAct fine h q) =
      residualQuotientAct coarse h
        (residualRefinementMap fine.toObservationSystem
          coarse.toObservationSystem href q) := by
  refine Quotient.inductionOn q ?_
  intro x
  change residualRefinementMap fine.toObservationSystem
      coarse.toObservationSystem href
      (residualQuotientAct fine h
        (residualQuotientMk fine.toObservationSystem x)) =
    residualQuotientAct coarse h
      (residualRefinementMap fine.toObservationSystem
        coarse.toObservationSystem href
        (residualQuotientMk fine.toObservationSystem x))
  rw [residualQuotientAct_mk,
    residualRefinementMap_mk,
    residualRefinementMap_mk,
    residualQuotientAct_mk,
    hact]

/-- 有限时，观察加细只会增大残差商基数。 -/
theorem residualQuotient_card_le_of_refines {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse)
    [Finite (ResidualQuotient fine)] :
    Nat.card (ResidualQuotient coarse) ≤ Nat.card (ResidualQuotient fine) := by
  exact Nat.card_le_card_of_surjective
    (residualRefinementMap fine coarse href)
    (residualRefinementMap_surjective fine coarse href)

/-- 严格细化且两商有限时，残差类基数严格增加。 -/
theorem residualQuotient_card_lt_of_strict {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse)
    (hstrict : ResidualRefinementStrict fine coarse)
    [Fintype (ResidualQuotient fine)]
    [Fintype (ResidualQuotient coarse)] :
    Nat.card (ResidualQuotient coarse) < Nat.card (ResidualQuotient fine) := by
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective
      (residualRefinementMap fine coarse href)
      (residualRefinementMap_surjective fine coarse href)
      (residualRefinementMap_not_injective_of_strict fine coarse href hstrict)

/-- 任意给细商的有限容量上界自动给出粗商的同一上界。 -/
theorem residual_capacity_bound_of_refines {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse)
    [Finite (ResidualQuotient fine)] {N : ℕ}
    (hbound : Nat.card (ResidualQuotient fine) ≤ N) :
    Nat.card (ResidualQuotient coarse) ≤ N := by
  exact (residualQuotient_card_le_of_refines fine coarse href).trans hbound

/-- 若粗观察本身超过容量预算，则任何细化也必然超过该预算。 -/
theorem residual_capacity_obstruction_of_refines {S Y O H : Type*}
    (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse)
    [Finite (ResidualQuotient fine)] {N : ℕ}
    (hbound : N < Nat.card (ResidualQuotient coarse)) :
    N < Nat.card (ResidualQuotient fine) := by
  exact lt_of_lt_of_le hbound
    (residualQuotient_card_le_of_refines fine coarse href)

end Fugue
