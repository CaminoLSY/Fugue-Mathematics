/-
# LinearStreamCoverGap: history redundancy can reduce the optimum

An explicit finite diagnostic over F5, using two fixed letters. The semantic
monoid is the image of a three-dimensional conjugation action. The classical
covering-group mechanism is used only to refute universal normalization; this
example asserts no new bound for full transformation monoids and no priority.
-/

import Fugue.Theorem.ExactLinearStream

namespace Fugue.LinearStreamCoverGap

open Matrix

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev K := ZMod 5
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) K

private def qi : Mat 2 := !![0, 1; 4, 0]
private def qj : Mat 2 := !![2, 0; 0, 3]
private def qt : Mat 2 := !![3, 2; 1, 1]

/-- Coordinates of conjugation on `[[x,y],[z,-x]]`, for a determinant-one
matrix. Only the two displayed generators and their finite normal forms are
needed below; no general classification theorem is assumed. -/
private def adjoint (A : Mat 2) : Mat 3 :=
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  !![a*d+b*c, -a*c, b*d;
     -2*a*b, a*a, -b*b;
     2*c*d, -c*c, d*d]

private def letter2 : Fin 2 → Mat 2 := ![qi, qt]
private def letter3 (a : Fin 2) : Mat 3 := adjoint (letter2 a)
private def word3 : FreeMonoid (Fin 2) →* Mat 3 := FreeMonoid.lift letter3

/-- The same fixed semantic interpretation is used by both stream models. -/
abbrev Meaning := ↥(MonoidHom.mrange word3)

def interpretation : FreeMonoid (Fin 2) →* Meaning := word3.mrangeRestrict

theorem interpretation_surjective : Function.Surjective interpretation :=
  word3.mrangeRestrict_surjective

private abbrev Index := Fin 2 × Fin 2 × Fin 2 × Fin 3

private def normal2 (g : Index) : Mat 2 :=
  ((-1 : K) ^ g.1.val) • (qi ^ g.2.1.val * qj ^ g.2.2.1.val * qt ^ g.2.2.2.val)

private def normal3 (g : Index) : Mat 3 := adjoint (normal2 g)
private def initial2 : Fin 2 → K := ![1, 0]
private def initial3 : Fin 3 → K := ![0, 1, 0]

private def decoder (v : Fin 2 → K) : Mat 3 :=
  ∑ g : Index, if normal2 g *ᵥ initial2 = v then normal3 g else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem decoder_initial : decoder initial2 = 1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem decoder_step : ∀ (a : Fin 2) (v : Fin 2 → K),
    decoder (letter2 a *ᵥ v) = letter3 a * decoder v := by decide

private theorem decoder_all_words (w : FreeMonoid (Fin 2)) :
    decoder ((FreeMonoid.lift (fun a => (letter2 a).mulVecLin)) w initial2) =
      word3 w := by
  induction w using FreeMonoid.recOn with
  | one => simpa using decoder_initial
  | of_mul a w ih =>
      rw [map_mul, Module.End.mul_apply, FreeMonoid.lift_eval_of]
      change decoder (letter2 a *ᵥ _) = _
      rw [decoder_step, ih, word3, map_mul, FreeMonoid.lift_eval_of]

/-- Exact for unbounded input words; the finite checks prove an invariant
under each letter, rather than checking words up to a length cutoff. -/
def twoDimensionalStream :
    ExactLinearStream (Fin 2) Meaning K (Mat 3) interpretation Subtype.val 2 where
  initial := initial2
  step a := (letter2 a).mulVecLin
  decode := decoder
  exact_observation := decoder_all_words

private def sampleWord : Fin 6 → FreeMonoid (Fin 2) :=
  ![1, FreeMonoid.ofList [0], FreeMonoid.ofList [1,1,0,1],
    FreeMonoid.ofList [0,1,1,0,1], FreeMonoid.ofList [1], FreeMonoid.ofList [1,1]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem sample_distinct : Function.Injective (fun i => word3 (sampleWord i)) := by
  decide

theorem stream_dimension_lower_bound {D : ℕ}
    (S : ExactLinearStream (Fin 2) Meaning K (Mat 3) interpretation Subtype.val D) :
    2 ≤ D := by
  have hcard := S.card_bound_of_words sampleWord sample_distinct
  simp only [Fintype.card_fin, ZMod.card] at hcard
  by_contra h
  have hD : D = 0 ∨ D = 1 := by omega
  rcases hD with rfl | rfl <;> norm_num at hcard

theorem exact_dimension :
    exactLinearStreamDimension (Fin 2) Meaning K (Mat 3) interpretation Subtype.val =
      (2 : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  refine ⟨⟨twoDimensionalStream⟩, ?_⟩
  intro D hD ⟨S⟩
  exact (Nat.not_le_of_lt hD) (stream_dimension_lower_bound S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem normal3_step : ∀ (a : Fin 2) (g : Index),
    ∃ h : Index, letter3 a * normal3 g = normal3 h := by decide

private theorem word3_normal (w : FreeMonoid (Fin 2)) :
    ∃ g : Index, word3 w = normal3 g := by
  induction w using FreeMonoid.recOn with
  | one => exact ⟨(0,0,0,0), by decide⟩
  | of_mul a w ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨h, hh⟩ := normal3_step a g
      refine ⟨h, ?_⟩
      rw [word3, map_mul, FreeMonoid.lift_eval_of]
      exact (congrArg (fun B => letter3 a * B) hg).trans hh

private theorem meaning_normal (m : Meaning) : ∃ g : Index, m.val = normal3 g := by
  obtain ⟨w, hw⟩ := m.property
  obtain ⟨g, hg⟩ := word3_normal w
  exact ⟨g, hw.symm.trans hg⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem normal3_orbit : ∀ (g h : Index),
    normal3 g *ᵥ initial3 = normal3 h *ᵥ initial3 → normal3 g = normal3 h := by decide

def threeDimensionalRep : LinearCyclicRep Meaning K 3 where
  rep := {
    toFun := Subtype.val
    map_mul := fun _ _ => rfl
    map_one := rfl
    injective := Subtype.val_injective }
  v₀ := initial3
  cyclic := by
    intro m n hmn
    obtain ⟨g, hg⟩ := meaning_normal m
    obtain ⟨h, hh⟩ := meaning_normal n
    apply Subtype.ext
    exact (hg.trans (normal3_orbit g h (by simpa only [hg, hh] using hmn))).trans hh.symm

private def ma : Meaning := interpretation (FreeMonoid.ofList [0])
private def mb : Meaning := interpretation (FreeMonoid.ofList [1,1,0,1])
private def mc : Meaning := interpretation (FreeMonoid.ofList [0,1,1,0,1])
private def mt : Meaning := interpretation (FreeMonoid.ofList [1])
private def mti : Meaning := interpretation (FreeMonoid.ofList [1,1])

private theorem semantic_relations :
    ma * ma = 1 ∧ mb * mb = 1 ∧ ma * mb = mc ∧
      mt * ma = mc * mt ∧ mt * mc = mb * mt ∧ mt * mti = 1 ∧
      ma ≠ 1 ∧ mb ≠ 1 ∧ ma ≠ mb := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem det_one_involution : ∀ A : Mat 2,
    A * A = 1 → A.det = 1 → A ≠ 1 → A = -1 := by decide

/-- The three conjugate involutions cannot be distinguished by any faithful
two-dimensional representation. This quantifies over all such maps. -/
theorem no_faithful_two : ¬ Nonempty (MatrixFaithfulRep Meaning K 2) := by
  rintro ⟨R⟩
  obtain ⟨haa, hbb, hab, hta, htc, htt, ha1, hb1, habne⟩ := semantic_relations
  have hA2 : R.toFun ma * R.toFun ma = 1 := by
    rw [← R.map_mul, haa, R.map_one]
  have hB2 : R.toFun mb * R.toFun mb = 1 := by
    rw [← R.map_mul, hbb, R.map_one]
  have hTT : R.toFun mt * R.toFun mti = 1 := by
    rw [← R.map_mul, htt, R.map_one]
  have hTA : R.toFun mt * R.toFun ma = R.toFun mc * R.toFun mt := by
    rw [← R.map_mul, ← R.map_mul, hta]
  have hTC : R.toFun mt * R.toFun mc = R.toFun mb * R.toFun mt := by
    rw [← R.map_mul, ← R.map_mul, htc]
  have hAB : R.toFun ma * R.toFun mb = R.toFun mc := by
    rw [← R.map_mul, hab]
  have hdetT : (R.toFun mt).det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hTT
    simp [Matrix.det_mul, hz] at h
  have hdetA : (R.toFun ma).det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hA2
    simp [Matrix.det_mul, hz] at h
  have hAC : (R.toFun ma).det = (R.toFun mc).det := by
    apply mul_left_cancel₀ hdetT
    simpa only [Matrix.det_mul, mul_comm] using congrArg Matrix.det hTA
  have hCB : (R.toFun mc).det = (R.toFun mb).det := by
    apply mul_left_cancel₀ hdetT
    simpa only [Matrix.det_mul, mul_comm] using congrArg Matrix.det hTC
  have hdetAB := hAC.trans hCB
  have hdetA1 : (R.toFun ma).det = 1 := by
    apply mul_left_cancel₀ hdetA
    have h := congrArg Matrix.det hAB
    simpa only [Matrix.det_mul, ← hdetAB, ← hAC, mul_one] using h
  have hdetB1 : (R.toFun mb).det = 1 := hdetAB.symm.trans hdetA1
  have hAn : R.toFun ma ≠ 1 := by
    intro h
    exact ha1 (R.injective (h.trans R.map_one.symm))
  have hBn : R.toFun mb ≠ 1 := by
    intro h
    exact hb1 (R.injective (h.trans R.map_one.symm))
  exact habne (R.injective ((det_one_involution _ hA2 hdetA1 hAn).trans
    (det_one_involution _ hB2 hdetB1 hBn).symm))

theorem linear_dimension_lower_bound {D : ℕ} (R : LinearCyclicRep Meaning K D) :
    3 ≤ D := by
  have h2 := stream_dimension_lower_bound
    (((R.toCanonicalLinearSummary Subtype.val).toCanonicalLinearStream
      interpretation).toExactLinearStream)
  by_contra h
  have hD : D = 2 := by omega
  subst D
  exact no_faithful_two ⟨R.rep⟩

theorem linear_dimension : linearCyclicDimension Meaning K = (3 : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  refine ⟨⟨threeDimensionalRep⟩, ?_⟩
  intro D hD ⟨R⟩
  exact (Nat.not_le_of_lt hD) (linear_dimension_lower_bound R)

theorem canonical_dimension :
    canonicalLinearStreamDimension (Fin 2) Meaning K (Mat 3) interpretation Subtype.val =
      (3 : WithTop ℕ) :=
  (canonical_linear_stream_dimension_eq interpretation_surjective Subtype.val_injective).trans
    linear_dimension

/-- Even a completely different canonical implementation cannot match the
dimension of the unrestricted witness for this same interpretation. -/
theorem no_canonical_at_most_two {D : ℕ} (hD : D ≤ 2) :
    ¬ Nonempty (CanonicalLinearStream (Fin 2) Meaning K (Mat 3)
      interpretation Subtype.val D) := by
  rintro ⟨S⟩
  have h := (S.toCanonicalLinearSummary interpretation_surjective).linear_dimension_le
    Subtype.val_injective
  rw [linear_dimension] at h
  have : 3 ≤ D := WithTop.coe_le_coe.mp h
  omega

theorem strict_dimension_gap :
    exactLinearStreamDimension (Fin 2) Meaning K (Mat 3) interpretation Subtype.val <
      canonicalLinearStreamDimension (Fin 2) Meaning K (Mat 3) interpretation Subtype.val := by
  rw [exact_dimension, canonical_dimension]
  decide

theorem normalization_fails :
    Nonempty (ExactLinearStream (Fin 2) Meaning K (Mat 3)
      interpretation Subtype.val 2) ∧
      ∀ D ≤ 2, ¬ Nonempty (CanonicalLinearStream (Fin 2) Meaning K (Mat 3)
        interpretation Subtype.val D) :=
  ⟨⟨twoDimensionalStream⟩, fun _ hD => no_canonical_at_most_two hD⟩

end Fugue.LinearStreamCoverGap
