import Fugue.Theorem.ExactLinearStream
import Fugue.Theorem.FullTransformationTernaryExact

open Matrix

namespace Fugue

/-- Generators of T_2: letter 0 is the transposition sigma = (1 0), letter 1
is the merge c0 = (0 0). Over F_3 they generate all four maps of {0,1}. -/
private def t2Interpret : FreeMonoid (Fin 2) →* Function.End (Fin 2) :=
  FreeMonoid.lift fun a : Fin 2 =>
    if a = 0 then (fun x : Fin 2 => 1 - x) else (fun _ => 0)

private def t2Mat0 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 0]
private def t2Mat1 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 0; 1, 2]

private def t2Mat : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3)
  | ⟨0, _⟩ => t2Mat0
  | ⟨1, _⟩ => t2Mat1

private def t2Init : Fin 2 → ZMod 3 := ![1, 2]

private def t2Good (v : Fin 2 → ZMod 3) : Prop :=
  (v 0 = 1 ∧ v 1 = 2) ∨ (v 0 = 2 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 2) ∨
    (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 2 ∧ v 1 = 0) ∨ (v 0 = 1 ∧ v 1 = 0)

private def t2Decode (v : Fin 2 → ZMod 3) : Function.End (Fin 2) :=
  if v 0 = 1 ∧ v 1 = 2 then (fun x => x)
  else if v 0 = 2 ∧ v 1 = 1 then (fun x => 1 - x)
  else if (v 0 = 0 ∧ v 1 = 2) ∨ (v 0 = 0 ∧ v 1 = 1) then (fun _ => 0)
  else if (v 0 = 2 ∧ v 1 = 0) ∨ (v 0 = 1 ∧ v 1 = 0) then (fun _ => 1)
  else (fun _ => 0)

private theorem t2_mv0 (v : Fin 2 → ZMod 3) : (t2Mat0 *ᵥ v) 0 = v 1 := by
  simp [t2Mat0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem t2_mv1 (v : Fin 2 → ZMod 3) : (t2Mat0 *ᵥ v) 1 = v 0 := by
  simp [t2Mat0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem t2_mw0 (v : Fin 2 → ZMod 3) : (t2Mat1 *ᵥ v) 0 = 0 := by
  simp [t2Mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem t2_mw1 (v : Fin 2 → ZMod 3) : (t2Mat1 *ᵥ v) 1 = v 0 + 2 * v 1 := by
  simp [t2Mat1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem t2_step_good : ∀ (a : Fin 2) (v : Fin 2 → ZMod 3),
    t2Good v → t2Good (t2Mat a *ᵥ v) := by
  intro a v hv
  fin_cases a
  · change t2Good (t2Mat0 *ᵥ v)
    unfold t2Good
    rw [t2_mv0, t2_mv1]
    rcases hv with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      simp only [e0, e1] <;> decide
  · change t2Good (t2Mat1 *ᵥ v)
    unfold t2Good
    rw [t2_mw0, t2_mw1]
    rcases hv with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rw [e0, e1] <;> decide

private theorem t2_decode_step : ∀ (a : Fin 2) (v : Fin 2 → ZMod 3),
    t2Good v → t2Decode (t2Mat a *ᵥ v) = t2Interpret (FreeMonoid.of a) * t2Decode v := by
  intro a v hv
  fin_cases a
  · change t2Decode (t2Mat0 *ᵥ v) = t2Interpret (FreeMonoid.of 0) * t2Decode v
    rcases hv with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      simp only [t2Decode, e0, e1, t2_mv0, t2_mv1] <;>
      (funext x; fin_cases x <;> decide)
  · change t2Decode (t2Mat1 *ᵥ v) = t2Interpret (FreeMonoid.of 1) * t2Decode v
    rcases hv with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      simp only [t2Decode, e0, e1, t2_mw0, t2_mw1] <;>
      (funext x; fin_cases x <;> decide)

private theorem t2_decode_init : t2Decode t2Init = t2Interpret 1 := by
  have h : t2Decode t2Init = (fun x : Fin 2 => x) := by
    unfold t2Decode
    exact ite_eq_left ⟨rfl, rfl⟩
  rw [h]
  funext x
  fin_cases x <;> decide

private theorem t2_state_good (w : FreeMonoid (Fin 2)) :
    t2Good ((FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) w t2Init) := by
  induction w using FreeMonoid.recOn with
  | one =>
      change t2Good t2Init
      simp only [t2Good, t2Init, Matrix.cons_val_zero, Matrix.cons_val_one]
      decide
  | of_mul a w ih =>
      rw [map_mul, FreeMonoid.lift_eval_of]
      change t2Good (t2Mat a *ᵥ _)
      exact t2_step_good a _ ih

private theorem t2_exact_aux (w : FreeMonoid (Fin 2)) :
    t2Decode ((FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) w t2Init) =
      t2Interpret w := by
  induction w using FreeMonoid.recOn with
  | one =>
      change t2Decode t2Init = t2Interpret 1
      exact t2_decode_init
  | of_mul a w ih =>
      have hL : (FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) (FreeMonoid.of a * w)
          = (t2Mat a).mulVecLin * (FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) w := by
        rw [map_mul, FreeMonoid.lift_eval_of]
      have hI : t2Interpret (FreeMonoid.of a * w) = t2Interpret (FreeMonoid.of a) * t2Interpret w := by
        rw [map_mul]
      rw [hL, hI]
      change t2Decode (((t2Mat a).mulVecLin * (FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) w) t2Init) =
        t2Interpret (FreeMonoid.of a) * t2Interpret w
      have hMul : ((t2Mat a).mulVecLin * (FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) w) t2Init
          = t2Mat a *ᵥ ((FreeMonoid.lift (fun a => (t2Mat a).mulVecLin)) w t2Init) := by
        rw [Module.End.mul_apply]
        rfl
      rw [hMul, t2_decode_step a _ (t2_state_good w), ih]

/-- A non-canonical 2-dimensional exact linear stream for the full
transformation monoid T_2 over F_3. The canonical linear cyclic dimension is
(n-1)*n+1 = 3 for n = 2. -/
def t2f3TwoDimStream :
    ExactLinearStream (Fin 2) (Function.End (Fin 2)) (ZMod 3) (Fin 2 → Fin 2) t2Interpret id 2 where
  initial := t2Init
  step a := (t2Mat a).mulVecLin
  decode := t2Decode
  exact_observation := t2_exact_aux

/-- Upper bound: a 2-dimensional exact stream exists for T_2 over F_3. -/
theorem t2f3_exact_dimension_le_two :
    exactLinearStreamDimension (Fin 2) (Function.End (Fin 2)) (ZMod 3) (Fin 2 → Fin 2)
      t2Interpret id ≤ (2 : WithTop ℕ) :=
  minimumDimension_le_of_feasible ⟨t2f3TwoDimStream⟩


/-- The four words realize the four distinct maps on two points. -/
private def t2SampleWord : Fin 4 → FreeMonoid (Fin 2) :=
  ![1, FreeMonoid.of 0, FreeMonoid.of 1, FreeMonoid.of 0 * FreeMonoid.of 1]

private theorem t2SampleWord_distinct :
    Function.Injective (fun i => t2Interpret (t2SampleWord i)) := by
  intro i j hij
  have eval0 : ∀ k : Fin 4, t2Interpret (t2SampleWord k) 0 =
      (if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 0 else 1) := by
    intro k; fin_cases k <;> decide
  have eval1 : ∀ k : Fin 4, t2Interpret (t2SampleWord k) 1 =
      (if k = 0 then 1 else if k = 1 then 0 else if k = 2 then 0 else 1) := by
    intro k; fin_cases k <;> decide
  have e0 : t2Interpret (t2SampleWord i) 0 = t2Interpret (t2SampleWord j) 0 :=
    congrFun hij 0
  have e1 : t2Interpret (t2SampleWord i) 1 = t2Interpret (t2SampleWord j) 1 :=
    congrFun hij 1
  rw [eval0, eval0] at e0
  rw [eval1, eval1] at e1
  fin_cases i <;> fin_cases j <;> simp_all

/-- Counting lower bound: the four semantic transformations of T_2 need four
distinguishable states, 3^1 = 3 < 4, so dimension at least 2. -/
theorem t2f3_exact_dimension_eq_two :
    exactLinearStreamDimension (Fin 2) (Function.End (Fin 2)) (ZMod 3) (Fin 2 → Fin 2)
      t2Interpret id = (2 : WithTop ℕ) := by
  apply le_antisymm t2f3_exact_dimension_le_two
  change (2 : WithTop ℕ) ≤ minimumDimension (fun D =>
    Nonempty (ExactLinearStream (Fin 2) (Function.End (Fin 2)) (ZMod 3) (Fin 2 → Fin 2)
      t2Interpret id D))
  apply le_minimumDimension_of_feasible_bound
  intro D hD
  obtain ⟨S⟩ := hD
  show 2 ≤ D
  by_contra hD2
  have hD1 : D ≤ 1 := by omega
  have hcard := S.card_bound_of_words t2SampleWord t2SampleWord_distinct
  have hK3 : Fintype.card (ZMod 3) = 3 := by simp
  rw [Fintype.card_fin, hK3] at hcard
  interval_cases D <;> norm_num at hcard

/-- Canonical (linear cyclic) dimension of T_2 over F_3 is 3. -/
theorem t2f3_linear_cyclic_dimension :
    linearCyclicDimension (Function.End (Fin 2)) (ZMod 3) = (3 : WithTop ℕ) :=
  full_transformation_ternary_linear_dimension_exact (n := 2) (by decide)

/-- Strict gap at T_2/F_3: general-history optimum 2 < canonical 3. -/
theorem t2f3_strict_gap :
    exactLinearStreamDimension (Fin 2) (Function.End (Fin 2)) (ZMod 3) (Fin 2 → Fin 2)
      t2Interpret id < linearCyclicDimension (Function.End (Fin 2)) (ZMod 3) := by
  rw [t2f3_exact_dimension_eq_two, t2f3_linear_cyclic_dimension]
  decide

end Fugue
