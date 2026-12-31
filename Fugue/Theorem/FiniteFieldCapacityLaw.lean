  
                                       

                                    
                                    
                        
  

import Fugue.Theorem.ObservableComposition
import Fugue.Theorem.QuotientCountBound
import Fugue.Theorem.EvalQuotientFinite
import Fugue.Theorem.QuotientUnitization
import Fugue.Theorem.FiniteCyclicRep
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- 对任意有限单子，任意变换表示的循环性给出基数下界；反向由正则作用构造。
这是“无限制状态变换”范畴里的精确容量判据。 -/
theorem finiteCyclicRep_iff_card_le
    {M K : Type*} [Monoid M] [Fintype M] [Fintype K] (D : ℕ) :
    Nonempty (FiniteCyclicRep M (Fin D → K)) ↔
      Fintype.card M ≤ Fintype.card (Fin D → K) := by
  constructor
  · rintro ⟨R⟩
    exact Fintype.card_le_of_injective
      (fun g => R.toFun g R.v₀) R.cyclic
  · intro h
    exact finiteCyclicRep_of_card_le D h

private noncomputable def quotientMonoidToSemigroup
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    (quotientMonoid P) ≃ quotientSemigroup P := by
  let f : (quotientMonoid P) → quotientSemigroup P := fun q =>
    ⟨q.1, by
      have hq : q.1 ∈ (quotientMonoid P).toSubsemigroup := q.2
      rw [hsub] at hq
      exact hq⟩
  let g : quotientSemigroup P → (quotientMonoid P) := fun q =>
    ⟨q.1, by
      have hq : q.1 ∈ (quotientMonoid P).toSubsemigroup := by
        rw [hsub]
        exact q.2
      exact hq⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · intro q
    apply Subtype.ext
    rfl
  · intro q
    apply Subtype.ext
    rfl

/-- **商侧精确容量定律（循环变换版本）**：
在单位已被商半群吸收时，`D` 维有限域状态空间存在忠实循环变换表示，
当且仅当可观测商的基数不超过 `p^D`。 -/
theorem quotient_cyclic_rep_iff_card_le
    {D : ℕ}
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    Nonempty (KFaithfulCyclicRep
      ((quotientMonoid P).toSubsemigroup) D) ↔
      Nat.card ↥(quotientSemigroup P) ≤ p ^ D := by
  letI : Finite (EvalQuotient (ZMod p)) := evalQuotient_finite_of_finite
  letI : Fintype (EvalQuotient (ZMod p)) := Fintype.ofFinite _
  letI : Fintype (quotientSemigroup P) := Fintype.ofFinite _
  letI : Fintype (quotientMonoid P) := Fintype.ofFinite _
  constructor
  · rintro ⟨R⟩
    have hcard : Nat.card ↥((quotientMonoid P).toSubsemigroup) ≤
        Nat.card (Fin D → ZMod p) :=
      Nat.card_le_card_of_injective _ R.cyclic
    calc
      Nat.card ↥(quotientSemigroup P) =
          Nat.card ↥((quotientMonoid P).toSubsemigroup) :=
        Nat.card_congr (Equiv.symm (quotientMonoidToSemigroup P hsub))
      _ ≤ Nat.card (Fin D → ZMod p) := hcard
      _ = p ^ D := by
        rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  · intro hcard
    have hcardM : Nat.card (quotientMonoid P) ≤
        Nat.card (Fin D → ZMod p) := by
      calc
        Nat.card (quotientMonoid P) =
            Nat.card ↥(quotientSemigroup P) :=
          Nat.card_congr (quotientMonoidToSemigroup P hsub)
        _ ≤ p ^ D := hcard
        _ = Nat.card (Fin D → ZMod p) := by
          rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
    have hcardM' : Fintype.card (quotientMonoid P) ≤
        Fintype.card (Fin D → ZMod p) := by
      simpa only [Nat.card_eq_fintype_card] using hcardM
    obtain ⟨R⟩ := finiteCyclicRep_of_card_le
      (M := quotientMonoid P) (K := ZMod p) D hcardM'
    let toM : (quotientMonoid P).toSubsemigroup → quotientMonoid P := fun q =>
      ⟨q.1, by
        exact q.2⟩
    have htoM_mul (g h : (quotientMonoid P).toSubsemigroup) :
        toM (g * h) = toM g * toM h := by
      apply Subtype.ext
      rfl
    refine ⟨{
      rep := {
        toFun := fun q v => R.toFun (toM q) v
        map_mul := ?_
        injective := ?_ }
      v₀ := R.v₀
      cyclic := ?_ }⟩
    · intro g h
      rw [htoM_mul]
      exact R.map_mul (toM g) (toM h)
    · intro g h e
      apply Subtype.ext
      have e' : R.toFun (toM g) = R.toFun (toM h) := by
        funext v
        exact congrFun e v
      have := R.injective e'
      exact congrArg Subtype.val this
    · intro g h e
      apply Subtype.ext
      have e' : R.toFun (toM g) R.v₀ = R.toFun (toM h) R.v₀ := e
      have := R.cyclic e'
      exact congrArg Subtype.val this

                                           
                                 
                       
theorem faithful_summary_iff_card_le
    {D : ℕ}
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    Nonempty (FaithfulSummaryWitness P D) ↔
      Nat.card ↥(quotientSemigroup P) ≤ p ^ D := by
  rw [faithful_summary_iff_cyclic_rep P hsub,
    quotient_cyclic_rep_iff_card_le P hsub]

/-- **普通摘要的有限变换容量定律**：强化见证的附加字段不会改变存在性
判据；它们只为表示桥接提供规范的 `EvalFaithful` 与循环态。 -/
theorem finite_summary_iff_card_le
    {D : ℕ}
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    Nonempty (FiniteSegmentSummary P D) ↔
      Nat.card ↥(quotientSemigroup P) ≤ p ^ D := by
  constructor
  · rintro ⟨S⟩
    exact quotient_count_bound P S
  · intro hcard
    obtain ⟨W⟩ := (faithful_summary_iff_card_le P hsub).mpr hcard
    exact ⟨W.summary⟩

end Fugue


