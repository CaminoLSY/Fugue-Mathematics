/-
# FullTransformationBinarySpectrum: category gaps on one fixed monoid

The complete binary formula gives a quadratic linear capacity, while arbitrary
state transformations need only the information-theoretic state count.
-/

import Fugue.Theorem.FullTransformationBinaryExact

namespace Fugue

private noncomputable instance {I : Type*} [Fintype I] : Fintype (Function.End I) := by
  classical
  exact inferInstanceAs (Fintype (I → I))

theorem full_transformation_card (n : ℕ) :
    Fintype.card (Function.End (Fin n)) = n ^ n := by
  let e : Function.End (Fin n) ≃ (Fin n → Fin n) :=
    { toFun := fun f i => f i
      invFun := fun f i => f i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

theorem full_transformation_set_capacity_iff
    {K : Type*} [Fintype K] (n D : ℕ) :
    Nonempty (FiniteCyclicRep (Function.End (Fin n)) (Fin D → K)) ↔
      n ^ n ≤ Fintype.card K ^ D := by
  rw [finite_cyclic_rep_iff_card_le, full_transformation_card]

theorem full_transformation_power_two_binary_set_dimension {s : ℕ} :
    setCyclicDimension (Function.End (Fin (2 ^ s))) (ZMod 2) =
      ((s * 2 ^ s : ℕ) : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · apply (full_transformation_set_capacity_iff _ _).mpr
    simp only [ZMod.card, pow_mul]
    exact le_rfl
  · intro D hD hR
    have h := (full_transformation_set_capacity_iff _ _).mp hR
    have hp : 2 ^ (s * 2 ^ s) ≤ 2 ^ D := by
      simpa only [ZMod.card, pow_mul] using h
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    omega

theorem full_transformation_diagonal_merge_dimension_top
    (K : Type*) [Semiring K] {n : ℕ} (hn : 2 ≤ n) :
    diagonalMergeDimension (Function.End (Fin n)) K = ⊤ := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let f : Function.End (Fin n) := fun i => Equiv.swap a b i
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv
  have hbad : ∃ g : Function.End (Fin n), g * g ≠ g := by
    refine ⟨f, ?_⟩
    intro he
    have h := congrFun he a
    change Equiv.swap a b (Equiv.swap a b a) = Equiv.swap a b a at h
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    exact hab h
  apply minimumDimension_eq_top_iff.mpr
  rintro ⟨D, hD⟩
  exact cyclic_merge_absent_of_nonidempotent hbad hD

theorem full_transformation_power_two_binary_capacity_spectrum
    {s : ℕ} (hs : 0 < s) :
    setCyclicDimension (Function.End (Fin (2 ^ s))) (ZMod 2) =
        ((s * 2 ^ s : ℕ) : WithTop ℕ) ∧
      affineCyclicDimension (Function.End (Fin (2 ^ s))) (ZMod 2) =
        (((2 ^ s - 1) * 2 ^ s : ℕ) : WithTop ℕ) ∧
      linearCyclicDimension (Function.End (Fin (2 ^ s))) (ZMod 2) =
        (((2 ^ s - 1) * 2 ^ s + 1 : ℕ) : WithTop ℕ) ∧
      diagonalMergeDimension (Function.End (Fin (2 ^ s))) (ZMod 2) = ⊤ := by
  have hn : 2 ≤ 2 ^ s := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ s)
    simpa using h
  exact ⟨full_transformation_power_two_binary_set_dimension,
    full_transformation_binary_affine_dimension hn,
    full_transformation_binary_linear_dimension hn,
    full_transformation_diagonal_merge_dimension_top _ hn⟩

theorem full_transformation_eight_binary_capacity_spectrum :
    setCyclicDimension (Function.End (Fin 8)) (ZMod 2) = 24 ∧
      affineCyclicDimension (Function.End (Fin 8)) (ZMod 2) = 56 ∧
      linearCyclicDimension (Function.End (Fin 8)) (ZMod 2) = 57 ∧
      diagonalMergeDimension (Function.End (Fin 8)) (ZMod 2) = ⊤ := by
  exact full_transformation_power_two_binary_capacity_spectrum (s := 3) (by decide)

end Fugue
