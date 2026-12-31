/-
# FullTransformationBlockCapacity

A scalar dissociation block gives a vector-weight upper bound over any field.
A strict rank-two cardinal comparison certifies when this bound is exact.
-/

import Fugue.Theorem.FullTransformationBinaryExact
import Fugue.Theorem.FullTransformationTernaryThreshold

namespace Fugue

open scoped BigOperators

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem distinct_subset_sums_comp
    {I J V : Type*} [AddCommMonoid V] (w : J → V)
    (hw : HasDistinctSubsetSums w) (f : I → J) (hf : Function.Injective f) :
    HasDistinctSubsetSums (w ∘ f) := by
  classical
  intro s t hst
  let e : I ↪ J := ⟨f, hf⟩
  have he : s.map e = t.map e := hw (by simpa [e, Function.comp_def] using hst)
  exact Finset.map_injective e he

theorem distinct_subset_sums_coordinate_blocks
    {K : Type*} [Field K] {m t : ℕ} (a : Fin t → K)
    (ha : HasDistinctSubsetSums a) :
    HasDistinctSubsetSums (fun x : Fin m × Fin t =>
      (Pi.single x.1 (a x.2) : Fin m → K)) := by
  classical
  have hsum (s : Finset (Fin m × Fin t)) (i : Fin m) :
      (∑ x ∈ s, (Pi.single x.1 (a x.2) : Fin m → K)) i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin t => (i, j) ∈ s), a j := by
    have hs : Finset.univ.filter (fun x : Fin m × Fin t => x ∈ s) = s := by
      ext x
      simp
    calc
      (∑ x ∈ s, (Pi.single x.1 (a x.2) : Fin m → K)) i =
          (∑ x ∈ Finset.univ.filter (fun x : Fin m × Fin t => x ∈ s),
            (Pi.single x.1 (a x.2) : Fin m → K)) i := by rw [hs]
      _ = _ := by
        simp only [Finset.sum_filter, Finset.sum_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Pi.single_apply]
        apply Finset.sum_congr rfl
        intro j _
        calc
          (∑ x : Fin m, if (x, j) ∈ s then (if i = x then a j else 0) else 0) =
              ∑ x : Fin m, if x = i then (if (i, j) ∈ s then a j else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x = i
            · subst x; simp
            · simp [hx, Ne.symm hx]
          _ = _ := by simp
  intro s u hsu
  have hf (i : Fin m) :
      Finset.univ.filter (fun j : Fin t => (i, j) ∈ s) =
        Finset.univ.filter (fun j : Fin t => (i, j) ∈ u) := by
    apply ha
    have hi := congrFun hsu i
    dsimp only at hi
    rwa [hsum, hsum] at hi
  apply Finset.ext
  intro x
  have hi := congrArg (fun v : Finset (Fin t) => x.2 ∈ v) (hf x.1)
  simpa using hi

theorem full_transformation_scalar_block_cyclic_exists
    {K : Type*} [Field K] {n m t : ℕ} (hn : 2 ≤ n)
    (a : Fin t → K) (ha : HasDistinctSubsetSums a) (hfit : n ≤ m * t) :
    Nonempty (LinearCyclicRep (Function.End (Fin n)) K ((n - 1) * m + 1)) := by
  have ht : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    simp [ht0] at hfit
    omega
  let f : Fin n → Fin m × Fin t := fun i =>
    (⟨i.val / t, (Nat.div_lt_iff_lt_mul ht).mpr (Nat.lt_of_lt_of_le i.isLt hfit)⟩,
      ⟨i.val % t, Nat.mod_lt _ ht⟩)
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hd := congrArg (fun x : Fin m × Fin t => x.1.val) he
    have hr := congrArg (fun x : Fin m × Fin t => x.2.val) he
    change i.val / t = j.val / t at hd
    change i.val % t = j.val % t at hr
    calc
      i.val = i.val % t + t * (i.val / t) := (Nat.mod_add_div _ _).symm
      _ = j.val % t + t * (j.val / t) := by rw [hd, hr]
      _ = j.val := Nat.mod_add_div _ _
  let w : Fin m × Fin t → (Fin m → K) := fun x => Pi.single x.1 (a x.2)
  exact full_transformation_vector_weight_cyclic_exists hn (w ∘ f)
    (distinct_subset_sums_comp w (distinct_subset_sums_coordinate_blocks a ha) f hf)

/-- This certificate applies to arbitrary finite fields, not only binary extensions. -/
theorem full_transformation_scalar_block_linear_dimension
    {K : Type*} [Field K] [Fintype K] {n m t : ℕ} (hn : 2 ≤ n)
    (a : Fin t → K) (ha : HasDistinctSubsetSums a) (hfit : n ≤ m * t)
    (hstrict : Fintype.card K ^ (m - 1) < 2 ^ n) :
    linearCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * m + 1 : ℕ) : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · exact full_transformation_scalar_block_cyclic_exists hn a ha hfit
  · rintro D hD ⟨R⟩
    obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound hn R
    have hmd : m ≤ d := by
      by_contra h
      have hdm : d ≤ m - 1 := by omega
      have hp := Nat.pow_le_pow_right (Fintype.card_pos : 0 < Fintype.card K) hdm
      exact (Nat.not_le_of_lt hstrict) (hd.trans hp)
    have hb := (Nat.add_le_add_right (Nat.mul_le_mul_left (n - 1) hmd) 1).trans hdim
    omega

theorem full_transformation_five_linear_dimension
    {n : ℕ} (hn : 2 ≤ n) (hsmall : n ≤ 8) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 5) =
      (((n - 1) * (n ⌈/⌉ 2) + 1 : ℕ) : WithTop ℕ) := by
  apply full_transformation_scalar_block_linear_dimension hn
    (![1, 2] : Fin 2 → ZMod 5) five_scalar_dissociation_not_independence.1
  · simpa [Nat.mul_comm] using le_smul_ceilDiv (by decide : 0 < 2) (b := n)
  · interval_cases n <;> norm_num [Nat.ceilDiv_eq_add_pred_div, ZMod.card]

theorem full_transformation_scalar_block_affine_dimension
    {K : Type*} [Field K] [Fintype K] {n m t : ℕ} (hn : 2 ≤ n)
    (a : Fin t → K) (ha : HasDistinctSubsetSums a) (hfit : n ≤ m * t)
    (hstrict : Fintype.card K ^ (m - 1) < 2 ^ n) :
    affineCyclicDimension (Function.End (Fin n)) K =
      (((n - 1) * m : ℕ) : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap (K := K) hn
  rw [full_transformation_scalar_block_linear_dimension hn a ha hfit hstrict] at hgap
  have hfinite : affineCyclicDimension (Function.End (Fin n)) K ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at hgap
    exact WithTop.coe_ne_top hgap
  lift affineCyclicDimension (Function.End (Fin n)) K to ℕ using hfinite with d hd
  have he : (n - 1) * m + 1 = d + 1 := by
    have hdcoe : (d : WithTop ℕ) + 1 = ((d + 1 : ℕ) : WithTop ℕ) :=
      (WithTop.coe_add d 1).symm
    exact WithTop.coe_injective (hgap.trans hdcoe)
  have hD : d = (n - 1) * m := by omega
  exact congrArg (fun a : ℕ => (a : WithTop ℕ)) hD

theorem seventeen_scalar_block_dissociated :
    HasDistinctSubsetSums (![1, 2, 4, 8] : Fin 4 → ZMod 17) := by
  change Function.Injective (fun s : Finset (Fin 4) =>
    ∑ i ∈ s, (![1, 2, 4, 8] : Fin 4 → ZMod 17) i)
  decide

theorem full_transformation_eight_odd_prime_capacities :
    linearCyclicDimension (Function.End (Fin 8)) (ZMod 5) = 29 ∧
      linearCyclicDimension (Function.End (Fin 8)) (ZMod 17) = 15 := by
  constructor
  · simpa [Nat.ceilDiv_eq_add_pred_div] using
      full_transformation_five_linear_dimension (by decide : 2 ≤ 8) le_rfl
  · have h := full_transformation_scalar_block_linear_dimension (n := 8) (m := 2)
      (by decide : 2 ≤ 8) (![1, 2, 4, 8] : Fin 4 → ZMod 17)
      seventeen_scalar_block_dissociated (by decide : 8 ≤ 2 * 4)
      (by norm_num [ZMod.card])
    simpa using h

end Fugue
