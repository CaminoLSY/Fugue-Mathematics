/-
# FullTransformationCubicCounterexample

A cubic parity module and a natural augmentation module give a six-dimensional
separating orbit for T₃ over F₃. The action on four odd monomials is closed under
arbitrary variable identification, including noninvertible transformations.
-/

import Fugue.Theorem.FullTransformationReconstruction
import Fugue.Theorem.FullTransformationTernaryThreshold

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Substitute three variables in a singleton or the triple parity monomial. -/
def ternaryOddMap (f : Function.End (Fin 3)) (j : Fin 4) : Fin 4 :=
  if h : j.val < 3 then (f ⟨j.val, h⟩).castSucc
  else if f 0 = f 1 then (f 2).castSucc
  else if f 0 = f 2 then (f 1).castSucc
  else if f 1 = f 2 then (f 0).castSucc
  else 3

theorem ternaryOddMap_one : ternaryOddMap 1 = id := by decide

theorem ternaryOddMap_mul (f g : Function.End (Fin 3)) :
    ternaryOddMap (f * g) = ternaryOddMap f ∘ ternaryOddMap g := by
  have h : ∀ a b c d e z : Fin 3,
      ternaryOddMap ((![a, b, c] : Fin 3 → Fin 3) ∘ ![d, e, z]) =
        ternaryOddMap ![a, b, c] ∘ ternaryOddMap ![d, e, z] := by decide
  have hf : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  have he := h (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  rw [← hf, ← hg] at he
  exact he

def ternaryOddMatrix (f : Function.End (Fin 3)) : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  fun i j => if ternaryOddMap f j = i then 1 else 0

def ternaryAugMatrix (f : Function.End (Fin 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  fun i j => (if f j.castSucc = i.castSucc then 1 else 0) -
    (if f 2 = i.castSucc then 1 else 0)

theorem ternaryOddMatrix_one : ternaryOddMatrix 1 = 1 := by decide

theorem ternaryOddMatrix_mul (f g : Function.End (Fin 3)) :
    ternaryOddMatrix (f * g) = ternaryOddMatrix f * ternaryOddMatrix g := by
  have h : ∀ a b c d e z : Fin 3,
      ternaryOddMatrix ((![a, b, c] : Fin 3 → Fin 3) ∘ ![d, e, z]) =
        ternaryOddMatrix ![a, b, c] * ternaryOddMatrix ![d, e, z] := by decide
  have hf : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  have he := h (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  rw [← hf, ← hg] at he
  exact he

theorem ternaryAugMatrix_one : ternaryAugMatrix 1 = 1 := by decide

theorem ternaryAugMatrix_mul (f g : Function.End (Fin 3)) :
    ternaryAugMatrix (f * g) = ternaryAugMatrix f * ternaryAugMatrix g := by
  have h : ∀ a b c d e z : Fin 3,
      ternaryAugMatrix ((![a, b, c] : Fin 3 → Fin 3) ∘ ![d, e, z]) =
        ternaryAugMatrix ![a, b, c] * ternaryAugMatrix ![d, e, z] := by decide
  have hf : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  have he := h (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  rw [← hf, ← hg] at he
  exact he

def ternaryCubicAction : Function.End (Fin 3) →*
    Module.End (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 2 → ZMod 3)) where
  toFun f := {
    toFun := fun v => ((ternaryOddMatrix f).mulVec v.1, (ternaryAugMatrix f).mulVec v.2)
    map_add' := by
      intro v w
      apply Prod.ext
      · change (ternaryOddMatrix f).mulVec (v.1 + w.1) =
          (ternaryOddMatrix f).mulVec v.1 + (ternaryOddMatrix f).mulVec w.1
        exact Matrix.mulVec_add _ _ _
      · change (ternaryAugMatrix f).mulVec (v.2 + w.2) =
          (ternaryAugMatrix f).mulVec v.2 + (ternaryAugMatrix f).mulVec w.2
        exact Matrix.mulVec_add _ _ _
    map_smul' := by
      intro c v
      apply Prod.ext
      · change (ternaryOddMatrix f).mulVec (c • v.1) = c • (ternaryOddMatrix f).mulVec v.1
        exact Matrix.mulVec_smul _ _ _
      · change (ternaryAugMatrix f).mulVec (c • v.2) = c • (ternaryAugMatrix f).mulVec v.2
        exact Matrix.mulVec_smul _ _ _ }
  map_one' := by
    apply LinearMap.ext
    intro v
    change ((ternaryOddMatrix 1).mulVec v.1, (ternaryAugMatrix 1).mulVec v.2) = v
    rw [ternaryOddMatrix_one, ternaryAugMatrix_one, Matrix.one_mulVec, Matrix.one_mulVec]
  map_mul' := by
    intro f g
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change (ternaryOddMatrix (f * g)).mulVec v.1 =
        (ternaryOddMatrix f).mulVec ((ternaryOddMatrix g).mulVec v.1)
      rw [ternaryOddMatrix_mul, Matrix.mulVec_mulVec]
    · change (ternaryAugMatrix (f * g)).mulVec v.2 =
        (ternaryAugMatrix f).mulVec ((ternaryAugMatrix g).mulVec v.2)
      rw [ternaryAugMatrix_mul, Matrix.mulVec_mulVec]

def ternaryCubicVector : (Fin 4 → ZMod 3) × (Fin 2 → ZMod 3) :=
  (![-1, 0, 1, 1], ![1, 1])

/-- Exact finite verification checks all 27 transformations and all pairs,
not a sampled collection of maps. -/
theorem ternaryCubicAction_orbit_injective :
    Function.Injective (fun f => ternaryCubicAction f ternaryCubicVector) := by
  have h : ∀ a b c d e z : Fin 3,
      ternaryCubicAction ![a, b, c] ternaryCubicVector =
        ternaryCubicAction ![d, e, z] ternaryCubicVector →
          (![a, b, c] : Function.End (Fin 3)) = ![d, e, z] := by decide
  intro f g hfg
  have hf : f = ![f 0, f 1, f 2] := by funext i; fin_cases i <;> rfl
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  have he := h (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  rw [← hf, ← hg] at he
  exact he hfg

theorem ternaryCubicAction_binaryDefect_value :
    TransformationCut.binaryDefect ternaryCubicAction (0 : Fin 2) Finset.univ
      ternaryCubicVector = (![-1, 1, 0, 0], ![0, 0]) := by decide

theorem ternaryCubicAction_binaryDefect_nonzero :
    TransformationCut.binaryDefect ternaryCubicAction (0 : Fin 2) Finset.univ ≠ 0 := by
  intro h
  have hv := congrArg (fun q => q ternaryCubicVector) h
  rw [ternaryCubicAction_binaryDefect_value] at hv
  have hc := congrArg (fun q : (Fin 4 → ZMod 3) × (Fin 2 → ZMod 3) => q.1 0) hv
  norm_num at hc

theorem ternaryCubicAction_flip_identity
    (v : (Fin 4 → ZMod 3) × (Fin 2 → ZMod 3)) :
    TransformationCut.localFlip ternaryCubicAction (0 : Fin 2) v =
      -TransformationCut.localIdempotent ternaryCubicAction (0 : Fin 2) v := by
  have h : ∀ a b c d e z : ZMod 3,
      TransformationCut.localFlip ternaryCubicAction (0 : Fin 2) (![a, b, c, d], ![e, z]) =
        -TransformationCut.localIdempotent ternaryCubicAction (0 : Fin 2)
          (![a, b, c, d], ![e, z]) := by decide
  have hv : v = (![v.1 0, v.1 1, v.1 2, v.1 3], ![v.2 0, v.2 1]) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have he := h (v.1 0) (v.1 1) (v.1 2) (v.1 3) (v.2 0) (v.2 1)
  rw [← hv] at he
  exact he

theorem ternaryCubicAction_local_dimension :
    Module.finrank (ZMod 3) (TransformationCut.localImage ternaryCubicAction (0 : Fin 2)) = 2 := by
  let d := Module.finrank (ZMod 3) (TransformationCut.localImage ternaryCubicAction (0 : Fin 2))
  have hz : ternaryCubicAction TransformationCut.zeroMap ternaryCubicVector ≠ 0 := by decide
  have hb := TransformationCut.signed_dimension_bound ternaryCubicAction (0 : Fin 2)
    ternaryCubicVector hz (by decide : (2 : ZMod 3) ≠ 0)
  have hc := TransformationCut.localImage_card_bound ternaryCubicAction (0 : Fin 2)
    ternaryCubicVector ternaryCubicAction_orbit_injective
  norm_num [Module.finrank_prod, Nat.choose_two_right, ZMod.card] at hb hc
  change 2 * d + Module.finrank (ZMod 3)
    (TransformationCut.positiveImage ternaryCubicAction (0 : Fin 2)) + 1 ≤ 6 at hb
  change 8 ≤ 3 ^ d at hc
  have hd2 : 2 ≤ d := by
    by_contra h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : d ≤ 1)
    norm_num at hp
    omega
  change d = 2
  omega

theorem full_transformation_three_ternary_cubic_exists :
    Nonempty (LinearCyclicRep (Function.End (Fin 3)) (ZMod 3) 6) := by
  have R := linearCyclicRepOfModule ternaryCubicAction ternaryCubicVector
    ternaryCubicAction_orbit_injective
  have hdim : Module.finrank (ZMod 3) ((Fin 4 → ZMod 3) × (Fin 2 → ZMod 3)) = 6 := by
    simp [Module.finrank_prod]
  rw [hdim] at R
  exact ⟨R⟩

/-- Ternary dissociation is ordinary prime-field linear independence. -/
theorem ternary_dissociated_rank_eq (n : ℕ) :
    dissociatedRank (ZMod 3) n = (n : WithTop ℕ) := by
  apply le_antisymm
  · exact dissociatedRank_le_n (ZMod 3) n
  · apply le_minimumDimension_of_feasible_bound
    intro d hd
    obtain ⟨w, hw⟩ := hd
    have hi := (ternary_distinct_subset_sums_iff_linearIndependent w).mp hw
    simpa using hi.fintype_card_le_finrank

theorem boolean_code_rank_three_three :
    booleanCodeRank (ZMod 3) 3 = (2 : WithTop ℕ) := by
  apply booleanCodeRank_eq_coe_of_card_bounds <;> norm_num [ZMod.card]

theorem full_transformation_three_ternary_dimension_lower_bound {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 3)) (ZMod 3) D) : 6 ≤ D := by
  have hl := full_transformation_pair_capacity_lower_bound (by decide : 2 ≤ 3)
    (by decide : (2 : ZMod 3) ≠ 0)
  rw [ternary_dissociated_rank_eq, boolean_code_rank_three_three] at hl
  norm_num [Nat.choose_two_right] at hl
  have hu : linearCyclicDimension (Function.End (Fin 3)) (ZMod 3) ≤ (D : WithTop ℕ) :=
    minimumDimension_le_of_feasible ⟨R⟩
  exact_mod_cast hl.trans hu

theorem full_transformation_three_ternary_linear_dimension_exact :
    linearCyclicDimension (Function.End (Fin 3)) (ZMod 3) = (6 : WithTop ℕ) := by
  apply le_antisymm
  · exact minimumDimension_le_of_feasible full_transformation_three_ternary_cubic_exists
  · apply le_minimumDimension_of_feasible_bound
    intro D hR
    obtain ⟨R⟩ := hR
    exact full_transformation_three_ternary_dimension_lower_bound R

theorem full_transformation_three_ternary_affine_dimension_exact :
    affineCyclicDimension (Function.End (Fin 3)) (ZMod 3) = (5 : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := ZMod 3) (by decide : 2 ≤ 3)
  apply (WithTop.add_right_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp
  calc
    affineCyclicDimension (Function.End (Fin 3)) (ZMod 3) + 1 =
        linearCyclicDimension (Function.End (Fin 3)) (ZMod 3) := hgap.symm
    _ = 6 := full_transformation_three_ternary_linear_dimension_exact
    _ = (5 : WithTop ℕ) + 1 := by norm_num

/-- The universal additive-rank equality fails in odd characteristic. -/
theorem full_transformation_capacity_lt_dissociated_bound :
    linearCyclicDimension (Function.End (Fin 3)) (ZMod 3) <
      ((3 - 1 : ℕ) : WithTop ℕ) * dissociatedRank (ZMod 3) 3 + 1 := by
  rw [full_transformation_three_ternary_linear_dimension_exact, ternary_dissociated_rank_eq]
  norm_num

end Fugue

