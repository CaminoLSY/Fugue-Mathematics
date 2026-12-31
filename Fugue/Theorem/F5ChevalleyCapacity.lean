/-
# F5ChevalleyCapacity

Chevalley--Warning gives the exact dissociated-weight obstruction in the
additive group of `F₅`: `n` weights in `F₅^m` can have all subset sums
distinct only when `n ≤ 2m`.  This is the formal version of the five-gon
barrier used in the finite-field capacity frontier.
-/

import Fugue.Theorem.DissociatedRankCapacity
import Fugue.Theorem.FullTransformationBlockCapacity
import Mathlib.FieldTheory.ChevalleyWarning

namespace Fugue

open scoped BigOperators
open MvPolynomial

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma five_square_sign (x : ZMod 5) :
    x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = -1 := by
  fin_cases x <;> decide

theorem five_dissociated_card_bound {n m : ℕ}
    (w : Fin n → (Fin m → ZMod 5))
    (hw : HasDistinctSubsetSums w) : n ≤ 2 * m := by
  classical
  by_contra hnm
  have h2m : 2 * m < n := by omega
  let f : Fin m → MvPolynomial (Fin n) (ZMod 5) := fun j =>
    ∑ i, C (w i j) * (X i) ^ 2
  have hterm (i : Fin n) (j : Fin m) :
      (C (w i j) * (X i) ^ 2 : MvPolynomial (Fin n) (ZMod 5)).totalDegree ≤ 2 := by
    calc
      (C (w i j) * (X i) ^ 2 : MvPolynomial (Fin n) (ZMod 5)).totalDegree ≤
          (C (w i j) : MvPolynomial (Fin n) (ZMod 5)).totalDegree +
            ((X i) ^ 2 : MvPolynomial (Fin n) (ZMod 5)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = 2 := by simp [MvPolynomial.totalDegree_X_pow]
  have hfdeg (j : Fin m) : (f j).totalDegree ≤ 2 := by
    dsimp [f]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    exact hterm i j
  have hdeg : (∑ j, (f j).totalDegree) < Fintype.card (Fin n) := by
    calc
      (∑ j, (f j).totalDegree) ≤ ∑ _j : Fin m, 2 :=
        Finset.sum_le_sum (fun j hj => hfdeg j)
      _ = 2 * m := by simp [Nat.mul_comm]
      _ < n := h2m
      _ = Fintype.card (Fin n) := by simp
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt
    (K := ZMod 5) (σ := Fin n) (ι := Fin m) 5 hdeg
  have hzero : ∀ (x : Fin n → ZMod 5),
      (∀ j, eval x (f j) = 0) → x = 0 := by
    intro x hx
    let s : Finset (Fin n) := Finset.univ.filter (fun i => x i ^ 2 = 1)
    let t : Finset (Fin n) := Finset.univ.filter (fun i => x i ^ 2 = -1)
    have hcoeff (i : Fin n) : x i ^ 2 =
        if i ∈ s then 1 else if i ∈ t then -1 else 0 := by
      rcases five_square_sign (x i) with hi | hi | hi
      · have h01 : (0 : ZMod 5) ≠ 1 := by decide
        have h0m : (0 : ZMod 5) ≠ -1 := by decide
        simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and,
          hi, h01, h0m, ↓reduceIte]
      · have h10 : (1 : ZMod 5) ≠ 0 := by decide
        have h1m : (1 : ZMod 5) ≠ -1 := by decide
        simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and,
          hi, h10, h1m, ↓reduceIte]
      · have hm0 : (-1 : ZMod 5) ≠ 0 := by decide
        have hm1 : (-1 : ZMod 5) ≠ 1 := by decide
        simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and,
          hi, hm0, hm1, ↓reduceIte]
    have hsum (j : Fin m) : (∑ i ∈ s, w i j) = ∑ i ∈ t, w i j := by
      have hj := hx j
      simp only [f, eval_sum, eval_mul, eval_C, eval_pow, eval_X] at hj
      have hdisj : Disjoint s t := by
        rw [Finset.disjoint_left]
        intro i his hit
        have hi1 : x i ^ 2 = 1 := (Finset.mem_filter.mp his).2
        have him : x i ^ 2 = -1 := (Finset.mem_filter.mp hit).2
        exact (by decide : (1 : ZMod 5) ≠ -1) (hi1.symm.trans him)
      have hfilter : (Finset.univ.filter (fun i : Fin n => i ∉ s)).filter
          (fun i => i ∈ t) = t := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          exact hi.2
        · intro hit
          refine ⟨?_, hit⟩
          intro his
          exact (Finset.disjoint_left.mp hdisj his) hit
      have hrewrite : (∑ i, w i j * (x i) ^ 2) =
          (∑ i ∈ s, w i j) - ∑ i ∈ t, w i j := by
        calc
          (∑ i, w i j * (x i) ^ 2) =
              ∑ i, w i j * (if i ∈ s then 1 else if i ∈ t then -1 else 0) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [hcoeff i]
          _ = (∑ i ∈ s, w i j) - ∑ i ∈ t, w i j := by
            simp only [mul_ite, mul_one, mul_neg, mul_zero]
            rw [Finset.sum_ite, Finset.sum_ite]
            rw [hfilter]
            simp [Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [hrewrite] at hj
      exact sub_eq_zero.mp hj
    have hst : s = t := by
      apply hw
      funext j
      simpa using hsum j
    funext i
    have hi : x i ^ 2 = 0 := by
      rcases five_square_sign (x i) with hi | hi | hi
      · exact hi
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hst] at his
        have hit := (Finset.mem_filter.mp his).2
        have hbad : (1 : ZMod 5) = -1 := hi.symm.trans hit
        exact False.elim ((by decide : (1 : ZMod 5) ≠ -1) hbad)
      · have hit : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [← hst] at hit
        have his := (Finset.mem_filter.mp hit).2
        have hbad : (-1 : ZMod 5) = 1 := hi.symm.trans his
        exact False.elim ((by decide : (-1 : ZMod 5) ≠ 1) hbad)
    exact (sq_eq_zero_iff).mp hi
  -- Match the common-solution enumeration used by Chevalley--Warning;
  -- the specialized `Fin` decision procedure gives a different instance.
  let solFintype : Fintype {x : Fin n → ZMod 5 // ∀ j, eval x (f j) = 0} :=
    @Subtype.fintype (Fin n → ZMod 5) (fun x => ∀ j, eval x (f j) = 0)
      (fun a => Fintype.decidableForallFintype) inferInstance
  letI := solFintype
  have hcard : Fintype.card {x : Fin n → ZMod 5 // ∀ j, eval x (f j) = 0} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, ?_⟩, ?_⟩
    · intro j
      simp [f]
    · intro y
      apply Subtype.ext
      exact hzero y.1 y.2
  rw [hcard] at hdvd
  norm_num at hdvd

theorem five_dissociated_scalar_card_bound {n : ℕ}
    (w : Fin n → ZMod 5) (hw : HasDistinctSubsetSums w) : n ≤ 2 := by
  let W : Fin n → (Fin 1 → ZMod 5) := fun i => fun _ => w i
  have hW : HasDistinctSubsetSums W := by
    intro s t hst
    apply hw
    simpa [W] using congrFun hst (⟨0, by decide⟩ : Fin 1)
  have h := five_dissociated_card_bound W hW
  simpa using h

theorem five_dissociated_rank_lower_bound (n : ℕ) :
    ((n ⌈/⌉ 2 : ℕ) : WithTop ℕ) ≤ dissociatedRank (ZMod 5) n := by
  unfold dissociatedRank
  apply le_minimumDimension_of_feasible_bound
  intro d hd
  obtain ⟨w, hw⟩ := hd
  have hbound := five_dissociated_card_bound w hw
  exact (ceilDiv_le_iff_le_mul (by decide : 0 < 2)).mpr
    (by simpa [Nat.mul_comm] using hbound)

private theorem five_dissociated_vector_family {n m : ℕ}
    (hfit : n ≤ m * 2) :
    ∃ w : Fin n → (Fin m → ZMod 5), HasDistinctSubsetSums w := by
  let a : Fin 2 → ZMod 5 := ![1, 2]
  have ha : HasDistinctSubsetSums a := by
    change Function.Injective (fun s : Finset (Fin 2) =>
      ∑ i ∈ s, (![1, 2] : Fin 2 → ZMod 5) i)
    decide
  let v : Fin m × Fin 2 → (Fin m → ZMod 5) :=
    fun x => Pi.single x.1 (a x.2)
  have hv : HasDistinctSubsetSums v :=
    distinct_subset_sums_coordinate_blocks a ha
  let f : Fin n → Fin m × Fin 2 := fun i =>
    (⟨i.val / 2, by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (Nat.lt_of_lt_of_le i.isLt (by simpa [Nat.mul_comm] using hfit))⟩,
      ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hd := congrArg (fun x : Fin m × Fin 2 => x.1.val) he
    have hr := congrArg (fun x : Fin m × Fin 2 => x.2.val) he
    change i.val / 2 = j.val / 2 at hd
    change i.val % 2 = j.val % 2 at hr
    calc
      i.val = i.val % 2 + 2 * (i.val / 2) := (Nat.mod_add_div _ _).symm
      _ = j.val % 2 + 2 * (j.val / 2) := by rw [hd, hr]
      _ = j.val := Nat.mod_add_div _ _
  exact ⟨v ∘ f, distinct_subset_sums_comp v hv f hf⟩

theorem five_dissociated_rank_upper_bound (n : ℕ) :
    dissociatedRank (ZMod 5) n ≤ ((n ⌈/⌉ 2 : ℕ) : WithTop ℕ) := by
  unfold dissociatedRank
  let m := n ⌈/⌉ 2
  refine minimumDimension_le_of_feasible (d := m) ?_
  have hceil : n ⌈/⌉ 2 ≤ n ⌈/⌉ 2 := le_rfl
  have hfit : n ≤ 2 * (n ⌈/⌉ 2) :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < 2)).mp hceil
  exact five_dissociated_vector_family (by simpa [Nat.mul_comm] using hfit)

theorem five_dissociated_rank_eq_ceilDiv_two (n : ℕ) :
    dissociatedRank (ZMod 5) n = ((n ⌈/⌉ 2 : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · exact five_dissociated_rank_upper_bound n
  · exact five_dissociated_rank_lower_bound n

/-!
The first genuinely non-additive checkpoint is `n = 9, m = 4`: nine vectors
cannot have distinct subset sums in four coordinates over `𝔽₅`.  Keeping this
as a named theorem makes the additive obstruction available independently of
the closed capacity cases below.
-/
theorem five_no_dissociated_rank_four :
    ¬ ∃ w : Fin 9 → (Fin 4 → ZMod 5), HasDistinctSubsetSums w := by
  rintro ⟨w, hw⟩
  have h := five_dissociated_card_bound w hw
  norm_num at h

/-- In the already closed range `2 ≤ n ≤ 8`, the cardinal Boolean rank and
the additive dissociated rank coincide.  The proof is only the two adjacent
finite-field cardinal inequalities, exposed through the generic threshold
lemma in `DissociatedRankCapacity`. -/
theorem boolean_code_rank_five_eq_ceilDiv_two {n : ℕ}
    (hn : 2 ≤ n) (hsmall : n ≤ 8) :
    booleanCodeRank (ZMod 5) n = ((n ⌈/⌉ 2 : ℕ) : WithTop ℕ) := by
  apply booleanCodeRank_eq_coe_of_card_bounds
  · interval_cases n <;> norm_num [Nat.ceilDiv_eq_add_pred_div, ZMod.card]
  · interval_cases n <;> norm_num [Nat.ceilDiv_eq_add_pred_div, ZMod.card]

/-- The finite `𝔽₅` capacity checkpoint factors through the generic
β=μ collapse theorem, rather than requiring a separate capacity argument. -/
theorem full_transformation_five_capacity_via_rank_collapse {n : ℕ}
    (hn : 2 ≤ n) (hsmall : n ≤ 8) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 5) =
      (((n - 1) * (n ⌈/⌉ 2) + 1 : ℕ) : WithTop ℕ) := by
  have hEq : booleanCodeRank (ZMod 5) n = dissociatedRank (ZMod 5) n := by
    rw [boolean_code_rank_five_eq_ceilDiv_two hn hsmall,
      five_dissociated_rank_eq_ceilDiv_two]
  have h := full_transformation_capacity_eq_of_booleanCodeRank_eq_dissociatedRank
    (K := ZMod 5) hn hEq
  rw [five_dissociated_rank_eq_ceilDiv_two] at h
  simpa [Nat.cast_add, Nat.cast_mul, add_comm] using h

private theorem five_extension_vector_family
    {K : Type*} [Field K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n m : ℕ}
    (hfit : n ≤ 2 * Module.finrank (ZMod 5) K * m) :
    ∃ w : Fin n → (Fin m → K), HasDistinctSubsetSums w := by
  let V := Fin m → K
  let B := Module.finBasis (ZMod 5) V
  have hdim : Module.finrank (ZMod 5) V = Module.finrank (ZMod 5) K * m := by
    simp [V, Module.finrank_pi_fintype, Nat.mul_comm]
  obtain ⟨u, hu⟩ := five_dissociated_vector_family (m := Module.finrank (ZMod 5) V)
    (by simpa [hdim, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hfit)
  let w : Fin n → V := fun i => B.equivFun.symm (u i)
  have hwu : HasDistinctSubsetSums w := by
    intro s t hst
    apply hu
    have hmap := congrArg B.equivFun hst
    simpa only [map_sum, w, LinearEquiv.apply_symm_apply] using hmap
  exact ⟨w, hwu⟩

theorem dissociated_rank_five_extension_eq_ceilDiv
    {K : Type*} [Field K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] (n : ℕ) :
    dissociatedRank K n =
      ((n ⌈/⌉ (2 * Module.finrank (ZMod 5) K) : ℕ) : WithTop ℕ) := by
  let r := Module.finrank (ZMod 5) K
  have hr : 0 < 2 * r := by
    exact Nat.mul_pos (by decide) (Module.finrank_pos (R := ZMod 5) (M := K))
  unfold dissociatedRank
  apply le_antisymm
  · refine minimumDimension_le_of_feasible (d := n ⌈/⌉ (2 * r)) ?_
    have hceil : n ≤ (2 * r) * (n ⌈/⌉ (2 * r)) :=
      (ceilDiv_le_iff_le_mul hr).mp le_rfl
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      five_extension_vector_family (K := K) (m := n ⌈/⌉ (2 * r))
        (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hceil)
  · apply le_minimumDimension_of_feasible_bound
    intro m hm
    obtain ⟨w, hw⟩ := hm
    let B := Module.finBasis (ZMod 5) (Fin m → K)
    let c : Fin n → (Fin (Module.finrank (ZMod 5) (Fin m → K)) → ZMod 5) :=
      fun i => B.equivFun (w i)
    have hc : HasDistinctSubsetSums c := by
      intro s t hst
      apply hw
      apply B.equivFun.injective
      simpa only [map_sum, c] using hst
    have hbound := five_dissociated_card_bound c hc
    have hbound' : n ≤ 2 * r * m := by
      simpa [r, Module.finrank_pi_fintype, Nat.mul_comm, Nat.mul_left_comm,
        Nat.mul_assoc] using hbound
    exact (ceilDiv_le_iff_le_mul hr).mpr
      (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hbound')

theorem full_transformation_five_linear_dimension_eq_n_iff
    {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) (ZMod 5) = (n : WithTop ℕ) ↔
      n ≤ 2 := by
  rw [full_transformation_linear_dimension_eq_n_iff hn]
  constructor
  · rintro ⟨w, hw⟩
    exact five_dissociated_scalar_card_bound w hw
  · intro hn2
    have hn_eq : n = 2 := by omega
    subst n
    refine ⟨![1, 2], ?_⟩
    change Function.Injective (fun s : Finset (Fin 2) =>
      ∑ i ∈ s, (![1, 2] : Fin 2 → ZMod 5) i)
    decide

private theorem five_extension_dissociated_family
    {K : Type*} [Field K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ}
    (hfit : n ≤ 2 * Module.finrank (ZMod 5) K) :
    ∃ w : Fin n → K, HasDistinctSubsetSums w := by
  let B := Module.finBasis (ZMod 5) K
  let a : Fin 2 → ZMod 5 := ![1, 2]
  have ha : HasDistinctSubsetSums a := by
    change Function.Injective (fun s : Finset (Fin 2) =>
      ∑ i ∈ s, (![1, 2] : Fin 2 → ZMod 5) i)
    decide
  let v : Fin (Module.finrank (ZMod 5) K) × Fin 2 →
      (Fin (Module.finrank (ZMod 5) K) → ZMod 5) :=
    fun x => Pi.single x.1 (a x.2)
  have hv : HasDistinctSubsetSums v :=
    distinct_subset_sums_coordinate_blocks a ha
  let wfull : Fin (Module.finrank (ZMod 5) K) × Fin 2 → K :=
    fun x => B.equivFun.symm (v x)
  have hvmap (x : Fin (Module.finrank (ZMod 5) K) × Fin 2) :
      B.equivFun (wfull x) = v x := by
    change B.equivFun (B.equivFun.symm (v x)) = v x
    exact B.equivFun.apply_symm_apply (v x)
  have hwfull : HasDistinctSubsetSums wfull := by
    intro s t hst
    apply hv
    simpa only [map_sum, hvmap] using congrArg B.equivFun hst
  let f : Fin n → Fin (Module.finrank (ZMod 5) K) × Fin 2 := fun i =>
    (⟨i.val / 2, by
      have hpos : 0 < (2 : ℕ) := by decide
      exact (Nat.div_lt_iff_lt_mul hpos).mpr
        (Nat.lt_of_lt_of_le i.isLt (by simpa [Nat.mul_comm] using hfit))⟩,
      ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hd := congrArg (fun x : Fin (Module.finrank (ZMod 5) K) × Fin 2 => x.1.val) he
    have hr := congrArg (fun x : Fin (Module.finrank (ZMod 5) K) × Fin 2 => x.2.val) he
    change i.val / 2 = j.val / 2 at hd
    change i.val % 2 = j.val % 2 at hr
    calc
      i.val = i.val % 2 + 2 * (i.val / 2) := (Nat.mod_add_div _ _).symm
      _ = j.val % 2 + 2 * (j.val / 2) := by rw [hd, hr]
      _ = j.val := Nat.mod_add_div _ _
  exact ⟨wfull ∘ f, distinct_subset_sums_comp wfull hwfull f hf⟩

theorem full_transformation_five_extension_dimension_eq_n_iff
    {K : Type*} [Field K] [Algebra (ZMod 5) K]
    [FiniteDimensional (ZMod 5) K] {n : ℕ} (hn : 2 ≤ n) :
    linearCyclicDimension (Function.End (Fin n)) K = (n : WithTop ℕ) ↔
      n ≤ 2 * Module.finrank (ZMod 5) K := by
  rw [full_transformation_linear_dimension_eq_n_iff hn]
  constructor
  · rintro ⟨w, hw⟩
    let B := Module.finBasis (ZMod 5) K
    let c : Fin n → (Fin (Module.finrank (ZMod 5) K) → ZMod 5) :=
      fun i => B.equivFun (w i)
    have hc : HasDistinctSubsetSums c := by
      intro s t hst
      apply hw
      apply B.equivFun.injective
      simpa only [map_sum, c] using hst
    exact five_dissociated_card_bound c hc
  · intro hfit
    exact five_extension_dissociated_family hfit

theorem full_transformation_five_galois_dimension_eq_n_iff
    {n r : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    linearCyclicDimension (Function.End (Fin n)) (GaloisField 5 r) =
      (n : WithTop ℕ) ↔ n ≤ 2 * r := by
  simpa only [GaloisField.finrank 5 hr] using
    full_transformation_five_extension_dimension_eq_n_iff
      (K := GaloisField 5 r) hn

/-!
The first unresolved F₅ instance is now exposed as a single certified interval.
The upper endpoint is the five-coordinate `(1,2)` block construction; the lower
endpoint is the representation-independent rank-two Boolean obstruction.  Keeping
both sides in one theorem prevents the written frontier from silently treating the
additive construction as an arbitrary-representation lower bound.
-/
theorem full_transformation_five_nine_dimension_bounds :
    (33 : WithTop ℕ) ≤
        linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) ∧
      linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D hD
    obtain ⟨R⟩ := hD
    obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound
      (K := ZMod 5) (by decide : 2 ≤ 9) R
    have hd4 : 4 ≤ d := by
      have hcard : Fintype.card (ZMod 5) = 5 := by simp
      rw [hcard] at hd
      by_contra h
      have hd3 : d ≤ 3 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 5) hd3
      omega
    have hbase : 33 ≤ (9 - 1) * d + 1 := by
      norm_num
      omega
    exact_mod_cast hbase.trans hdim
  · obtain ⟨w, hw⟩ := five_dissociated_vector_family
      (n := 9) (m := 5) (by decide : 9 ≤ 5 * 2)
    have h := full_transformation_linear_dimension_le_of_dissociated_weights
      (K := ZMod 5) (n := 9) (d := 5) (by decide : 2 ≤ 9) w hw
    simpa using h

/-!
At the lower endpoint `D = 33`, the rank-two certificate has no slack: its
coefficient dimension is forced to be exactly four.  Together with
`five_no_dissociated_rank_four`, this isolates the unresolved endpoint as a
strictly non-additive Boolean-coding question.
-/
theorem full_transformation_five_nine_critical_rank_two_core
    {D : ℕ} (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D)
    (hD : D = 33) :
    ∃ d : ℕ, d = 4 ∧ 2 ^ 9 ≤ 5 ^ d ∧ 8 * d + 1 ≤ D := by
  obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound
    (K := ZMod 5) (n := 9) (D := D) (by decide : 2 ≤ 9) R
  have hd' : 512 ≤ 5 ^ d := by
    simpa [ZMod.card] using hd
  have hd_le : d ≤ 4 := by
    rw [hD] at hdim
    omega
  have hd_ge : 4 ≤ d := by
    by_contra h
    have hd3 : d ≤ 3 := by omega
    have hp : 5 ^ d ≤ 5 ^ 3 :=
      Nat.pow_le_pow_right (by decide : 0 < 5) hd3
    omega
  refine ⟨d, by omega, ?_, ?_⟩
  · exact hd'
  · simpa [Nat.mul_comm] using hdim

/-!
The same arithmetic leaves no new rank-two dimension for any putative
representation of dimension at most forty: the next Boolean coordinate would
already cost `8 * 5 + 1 = 41`.  Hence every point in the certified gap
`33 ≤ D ≤ 40` has the same four-coordinate, non-additive core.
-/
theorem full_transformation_five_nine_low_dimension_rank_two_core
    {D : ℕ} (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D)
    (hD : D ≤ 40) :
    ∃ d : ℕ, d = 4 ∧ 2 ^ 9 ≤ 5 ^ d ∧ 8 * d + 1 ≤ D := by
  obtain ⟨d, hd, hdim⟩ := full_transformation_rank_two_capacity_bound
    (K := ZMod 5) (n := 9) (D := D) (by decide : 2 ≤ 9) R
  have hd' : 512 ≤ 5 ^ d := by
    simpa [ZMod.card] using hd
  have hd_le : d ≤ 4 := by omega
  have hd_ge : 4 ≤ d := by
    by_contra h
    have hd3 : d ≤ 3 := by omega
    have hp : 5 ^ d ≤ 5 ^ 3 :=
      Nat.pow_le_pow_right (by decide : 0 < 5) hd3
    omega
  refine ⟨d, by omega, ?_, ?_⟩
  · exact hd'
  · simpa [Nat.mul_comm] using hdim

end Fugue
