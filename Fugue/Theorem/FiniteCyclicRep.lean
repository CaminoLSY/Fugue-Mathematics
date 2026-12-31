  
                                     

                                     
                                     
                                        
                                   
                             
  

import Mathlib

namespace Fugue

open Function

/-- 有限单子的忠实循环变换表示。 -/
structure FiniteCyclicRep (M V : Type*) [Monoid M] where
  toFun : M → V → V
  map_mul : ∀ g h, toFun (g * h) = toFun g ∘ toFun h
  injective : Function.Injective toFun
  v₀ : V
  cyclic : Function.Injective (fun g => toFun g v₀)

private noncomputable def regularAction
    {M V : Type*} [Monoid M] (e : M ↪ V) (g : M) (v : V) : V :=
  by
    classical
    exact if hv : v ∈ Set.range e then e (g * Classical.choose hv) else v

private lemma regularAction_on_image
    {M V : Type*} [Monoid M] (e : M ↪ V) (g s : M) :
    regularAction e g (e s) = e (g * s) := by
  classical
  simp [regularAction]

/-- 若 `M` 可嵌入 `V`，则左正则作用（像外固定）给出忠实循环表示。 -/
theorem finiteCyclicRep_of_embedding
    {M V : Type*} [Monoid M] (e : M ↪ V) :
    Nonempty (FiniteCyclicRep M V) := by
  classical
  have hmul : ∀ g h : M,
      regularAction e (g * h) = regularAction e g ∘ regularAction e h := by
    intro g h
    funext v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨s, rfl⟩ := hv
      change regularAction e (g * h) (e s) =
        regularAction e g (regularAction e h (e s))
      rw [regularAction_on_image, regularAction_on_image,
        regularAction_on_image]
      simp [mul_assoc]
    · simp [regularAction, hv]
  have hinj : Function.Injective (regularAction e) := by
    intro g h he
    have he₁ := congrFun he (e 1)
    have : e g = e h := by
      simpa only [regularAction_on_image, mul_one] using he₁
    exact e.injective this
  refine ⟨{
    toFun := regularAction e
    map_mul := hmul
    injective := hinj
    v₀ := e 1
    cyclic := ?_ }⟩
  intro g h he
  apply e.injective
  have : e g = e h := by
    simpa only [regularAction_on_image, mul_one] using he
  exact this

/-- 若 `|M| ≤ |Fin D → K|`，则 `M` 有 `D` 维有限状态的忠实循环表示。 -/
theorem finiteCyclicRep_of_card_le
    {M K : Type*} [Monoid M] [Fintype M] [Fintype K] (D : ℕ)
    (hcard : Fintype.card M ≤ Fintype.card (Fin D → K)) :
    Nonempty (FiniteCyclicRep M (Fin D → K)) := by
  let e : M ↪ (Fin D → K) :=
    (Fintype.equivFin M).toEmbedding.trans
      ((Fin.castLEEmb hcard).trans
        (Fintype.equivFin (Fin D → K)).symm.toEmbedding)
  exact finiteCyclicRep_of_embedding e

end Fugue
