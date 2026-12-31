import Fugue.Theorem.F5ChevalleyCapacity
import Fugue.Theorem.DissociatedExtension
import Mathlib.Combinatorics.Pigeonhole

namespace Fugue

open scoped BigOperators

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-!
If `2m` weights in `𝔽₅^m` have distinct subset sums, every vector is a
difference of two subset sums.  The proof is the equality case of the
Chevalley--Warning capacity bound: if one vector were missing from the
difference set, adjoining it would give `2m+1` dissociated weights in `m`
coordinates, contradicting `n ≤ 2m`.
-/
theorem five_dissociated_maximal_difference_cover {k m : ℕ}
    (hk : k = 2 * m) (w : Fin k → (Fin m → ZMod 5))
    (hw : HasDistinctSubsetSums w) :
    ∀ y : (Fin m → ZMod 5),
      ∃ s t : Finset (Fin k),
        y = (∑ i ∈ s, w i) - ∑ i ∈ t, w i := by
  intro y
  by_contra h
  push_neg at h
  have hW := dissociated_append_of_not_difference w hw y h
  have hbound := five_dissociated_card_bound
    (Fin.lastCases y w : Fin (k + 1) → (Fin m → ZMod 5)) hW
  omega

theorem five_dissociated_maximal_sum_cover {k m : ℕ}
    (hk : k = 2 * m) (w : Fin k → (Fin m → ZMod 5))
    (hw : HasDistinctSubsetSums w) :
    ∀ y : (Fin m → ZMod 5),
      ∃ s t : Finset (Fin k),
        y = (∑ i ∈ s, w i) + ∑ i ∈ t, w i := by
  intro y
  obtain ⟨s, t, hst⟩ := five_dissociated_maximal_difference_cover hk w hw
    (y - ∑ i, w i)
  have hcomp : (∑ i ∈ tᶜ, w i) = (∑ i, w i) - ∑ i ∈ t, w i := by
    apply eq_sub_of_add_eq
    simpa [add_comm] using Finset.sum_add_sum_compl t w
  refine ⟨s, tᶜ, ?_⟩
  calc
    y = (y - ∑ i, w i) + ∑ i, w i := by abel
    _ = ((∑ i ∈ s, w i) - ∑ i ∈ t, w i) + ∑ i, w i := by rw [hst]
    _ = (∑ i ∈ s, w i) + ((∑ i, w i) - ∑ i ∈ t, w i) := by abel
    _ = (∑ i ∈ s, w i) + ∑ i ∈ tᶜ, w i := by rw [hcomp]

/-- The Chevalley--Warning weight bound in an arbitrary coefficient space. -/
theorem five_dissociated_card_bound_of_finrank
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [FiniteDimensional (ZMod 5) V] {k : ℕ}
    (w : Fin k → V) (hw : HasDistinctSubsetSums w) :
    k ≤ 2 * Module.finrank (ZMod 5) V := by
  let B := Module.finBasis (ZMod 5) V
  let coord := fun i => B.equivFun (w i)
  have hcoord : HasDistinctSubsetSums coord := by
    intro s t hst
    apply hw
    apply B.equivFun.injective
    simpa [coord, map_sum] using hst
  exact five_dissociated_card_bound coord hcoord

/-- Maximum-size dissociated families have a two-subset-sum cover. -/
theorem five_dissociated_maximal_sum_cover_of_finrank
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [FiniteDimensional (ZMod 5) V] {k : ℕ}
    (hk : k = 2 * Module.finrank (ZMod 5) V)
    (w : Fin k → V) (hw : HasDistinctSubsetSums w) :
    ∀ y : V, ∃ s t : Finset (Fin k),
      y = (∑ i ∈ s, w i) + ∑ i ∈ t, w i := by
  intro y
  let B := Module.finBasis (ZMod 5) V
  let coord := fun i => B.equivFun (w i)
  have hcoord : HasDistinctSubsetSums coord := by
    intro s t hst
    apply hw
    apply B.equivFun.injective
    simpa [coord, map_sum] using hst
  obtain ⟨s, t, hst⟩ :=
    five_dissociated_maximal_sum_cover hk coord hcoord (B.equivFun y)
  refine ⟨s, t, B.equivFun.injective ?_⟩
  simpa [coord, map_sum, map_add] using hst

theorem five_dissociated_eight_difference_cover
    (w : Fin 8 → (Fin 4 → ZMod 5))
    (hw : HasDistinctSubsetSums w) :
    ∀ y : (Fin 4 → ZMod 5), ∃ s t : Finset (Fin 8),
      y = (∑ i ∈ s, w i) - ∑ i ∈ t, w i :=
  five_dissociated_maximal_difference_cover (by decide) w hw

theorem five_dissociated_eight_sum_cover
    (w : Fin 8 → (Fin 4 → ZMod 5))
    (hw : HasDistinctSubsetSums w) :
    ∀ y : (Fin 4 → ZMod 5), ∃ s t : Finset (Fin 8),
      y = (∑ i ∈ s, w i) + ∑ i ∈ t, w i :=
  five_dissociated_maximal_sum_cover (by decide) w hw

theorem five_dissociated_eight_identity_separation_impossible
    (w : Fin 8 → (Fin 4 → ZMod 5))
    (hw : HasDistinctSubsetSums w)
    (δ : Fin 4 → ZMod 5) :
    ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then w i else 0) ≠
        δ + ∑ i, if v i then w i else 0) := by
  intro hsep
  obtain ⟨s, t, hδ⟩ := five_dissociated_eight_difference_cover w hw δ
  let u : Fin 8 → Bool := fun i => i ∈ s
  let v : Fin 8 → Bool := fun i => i ∈ t
  have hsum_u : (∑ i, if u i then w i else 0) = ∑ i ∈ s, w i := by
    simp [u, Finset.sum_filter]
  have hsum_v : (∑ i, if v i then w i else 0) = ∑ i ∈ t, w i := by
    simp [v, Finset.sum_filter]
  apply hsep u v
  rw [hsum_u, hsum_v]
  exact (eq_sub_iff_add_eq.mp hδ).symm

theorem five_dissociated_eight_negation_separation_impossible
    (w : Fin 8 → (Fin 4 → ZMod 5))
    (hw : HasDistinctSubsetSums w)
    (δ : Fin 4 → ZMod 5) :
    ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then w i else 0) ≠
        δ + ∑ i, if v i then - w i else 0) := by
  intro hsep
  obtain ⟨s, t, hδ⟩ := five_dissociated_eight_sum_cover w hw δ
  let u : Fin 8 → Bool := fun i => i ∈ s
  let v : Fin 8 → Bool := fun i => i ∈ t
  have hsum_u : (∑ i, if u i then w i else 0) = ∑ i ∈ s, w i := by
    simp [u, Finset.sum_filter]
  have hsum_v : (∑ i, if v i then - w i else 0) = - ∑ i ∈ t, w i := by
    simp [v, Finset.sum_filter, Finset.sum_neg_distrib]
  apply hsep u v
  rw [hsum_u, hsum_v]
  rw [hδ]
  abel

/-!
The next lemma is the small finite geometry fact behind the rank-(3,1)
mixed-involution obstruction.  For three distinct points in a five-element
additive group, the reflection `x ↦ δ - x` cannot avoid all three points:
otherwise a three-point set and its reflected image would be disjoint subsets
of a five-point universe, which is impossible.
-/
private lemma three_sum_pair_card_five
    (δ a b c : ZMod 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * a = δ ∨ 2 * b = δ ∨ 2 * c = δ ∨
      a + b = δ ∨ a + c = δ ∨ b + c = δ := by
  classical
  by_contra h
  push_neg at h
  let A : Finset (ZMod 5) := {a, b, c}
  let f : ZMod 5 → ZMod 5 := fun x => δ - x
  have hA : A.card = 3 := by
    simp [A, hab, hac, hbc]
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    exact sub_right_injective hxy
  have hAf : (A.image f).card = 3 := by
    rw [Finset.card_image_of_injective A hinj, hA]
  have hdis : Disjoint A (A.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxAf
    rcases Finset.mem_image.mp hxAf with ⟨y, hyA, hxy⟩
    have hrel : x + y = δ := by
      rw [← hxy]
      simp [f]
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA hyA
    rcases hxA with rfl | rfl | rfl <;>
      rcases hyA with rfl | rfl | rfl
    all_goals simp_all [two_mul, add_comm, add_left_comm, add_assoc]
  have hU : (A ∪ A.image f).card = 6 := by
    rw [Finset.card_union_of_disjoint hdis, hA, hAf]
  have hle : (A ∪ A.image f).card ≤ Fintype.card (ZMod 5) :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [hU, ZMod.card] at hle
  omega

def fiveRankThreeFlip (z : Fin 4 → ZMod 5) : Fin 4 → ZMod 5 :=
  fun j => if j = Fin.last 3 then - z j else z j

/-!
Canonical rank-(3,1) mixed involutions are impossible.  The proof projects
all subset sums to the three-dimensional fixed eigenspace.  A fiber contains
three subsets by pigeonhole; their anti-fixed coordinates are distinct by
dissociation, and `three_sum_pair_card_five` supplies the forbidden reflected
pair (allowing the diagonal case `2*b = δ`).
-/
theorem five_dissociated_eight_rank_three_flip_separation_impossible
    (w : Fin 8 → (Fin 4 → ZMod 5))
    (hw : HasDistinctSubsetSums w) (δ : Fin 4 → ZMod 5)
    (hδ : ∀ j : Fin 4, j ≠ Fin.last 3 → δ j = 0) :
    ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then w i else 0) ≠
        δ + ∑ i, if v i then fiveRankThreeFlip (w i) else 0) := by
  classical
  intro hsep
  let p : Finset (Fin 8) → (Fin 3 → ZMod 5) := fun s j =>
    ∑ i ∈ s, w i (Fin.castSucc j)
  obtain ⟨q, hq⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card
      (f := p) (n := 2) (by norm_num)
  let fiber := {s : Finset (Fin 8) // p s = q}
  have hfiber : 2 < Fintype.card fiber := by
    simpa [fiber, Fintype.card_subtype] using hq
  have hcard : 3 ≤ Fintype.card fiber := by omega
  let e := Fintype.equivFin fiber
  let s0 : fiber := e.symm ⟨0, by omega⟩
  let s1 : fiber := e.symm ⟨1, by omega⟩
  let s2 : fiber := e.symm ⟨2, by omega⟩
  have hs01 : s0 ≠ s1 := by
    intro h
    have hv := congrArg e h
    simp [s0, s1] at hv
  have hs02 : s0 ≠ s2 := by
    intro h
    have hv := congrArg e h
    simp [s0, s2] at hv
  have hs12 : s1 ≠ s2 := by
    intro h
    have hv := congrArg e h
    simp [s1, s2] at hv
  let b0 : ZMod 5 := ∑ i ∈ s0.1, w i (Fin.last 3)
  let b1 : ZMod 5 := ∑ i ∈ s1.1, w i (Fin.last 3)
  let b2 : ZMod 5 := ∑ i ∈ s2.1, w i (Fin.last 3)
  have hfull (s t : fiber)
      (hb : (∑ i ∈ s.1, w i (Fin.last 3)) =
        ∑ i ∈ t.1, w i (Fin.last 3)) :
      (∑ i ∈ s.1, w i) = ∑ i ∈ t.1, w i := by
    have hp : p s.1 = p t.1 := s.2.trans t.2.symm
    funext j
    fin_cases j
    · simpa [p] using congrArg (fun f : Fin 3 → ZMod 5 => f 0) hp
    · simpa [p] using congrArg (fun f : Fin 3 → ZMod 5 => f 1) hp
    · simpa [p] using congrArg (fun f : Fin 3 → ZMod 5 => f 2) hp
    · simpa [Finset.sum_apply] using hb
  have hb01 : b0 ≠ b1 := by
    intro hab
    apply hs01
    apply Subtype.ext
    exact hw (hfull s0 s1 hab)
  have hb02 : b0 ≠ b2 := by
    intro hac
    apply hs02
    apply Subtype.ext
    exact hw (hfull s0 s2 hac)
  have hb12 : b1 ≠ b2 := by
    intro hbc
    apply hs12
    apply Subtype.ext
    exact hw (hfull s1 s2 hbc)
  let δ₃ : ZMod 5 := δ (Fin.last 3)
  have hvector (s t : fiber)
      (hrel : (∑ i ∈ s.1, w i (Fin.last 3)) +
        ∑ i ∈ t.1, w i (Fin.last 3) = δ₃) :
      (∑ i ∈ s.1, w i) = δ + ∑ i ∈ t.1, fiveRankThreeFlip (w i) := by
    funext j
    fin_cases j
    · have hp : p s.1 = p t.1 := s.2.trans t.2.symm
      have hj := congrArg (fun f : Fin 3 → ZMod 5 => f 0) hp
      simpa [p, fiveRankThreeFlip, hδ] using hj
    · have hp : p s.1 = p t.1 := s.2.trans t.2.symm
      have hj := congrArg (fun f : Fin 3 → ZMod 5 => f 1) hp
      simpa [p, fiveRankThreeFlip, hδ] using hj
    · have hp : p s.1 = p t.1 := s.2.trans t.2.symm
      have hj := congrArg (fun f : Fin 3 → ZMod 5 => f 2) hp
      simpa [p, fiveRankThreeFlip, hδ] using hj
    · have hsub : (∑ i ∈ s.1, w i (Fin.last 3)) =
          δ₃ - ∑ i ∈ t.1, w i (Fin.last 3) :=
        eq_sub_iff_add_eq'.2 (by simpa [add_comm] using hrel)
      simpa [δ₃, fiveRankThreeFlip, Finset.sum_apply, Finset.sum_neg_distrib,
        sub_eq_add_neg] using hsub
  obtain hcase | hcase | hcase | hcase | hcase | hcase :=
    three_sum_pair_card_five δ₃ b0 b1 b2 hb01 hb02 hb12
  · have hrel : b0 + b0 = δ₃ := by simpa [b0, two_mul] using hcase
    let u : Fin 8 → Bool := fun i => i ∈ s0.1
    let v : Fin 8 → Bool := fun i => i ∈ s0.1
    apply hsep u v
    simpa [u, v, Finset.sum_filter] using hvector s0 s0 hrel
  · have hrel : b1 + b1 = δ₃ := by simpa [b1, two_mul] using hcase
    let u : Fin 8 → Bool := fun i => i ∈ s1.1
    let v : Fin 8 → Bool := fun i => i ∈ s1.1
    apply hsep u v
    simpa [u, v, Finset.sum_filter] using hvector s1 s1 hrel
  · have hrel : b2 + b2 = δ₃ := by simpa [b2, two_mul] using hcase
    let u : Fin 8 → Bool := fun i => i ∈ s2.1
    let v : Fin 8 → Bool := fun i => i ∈ s2.1
    apply hsep u v
    simpa [u, v, Finset.sum_filter] using hvector s2 s2 hrel
  · have hrel : b0 + b1 = δ₃ := by simpa [b0, b1] using hcase
    let u : Fin 8 → Bool := fun i => i ∈ s0.1
    let v : Fin 8 → Bool := fun i => i ∈ s1.1
    apply hsep u v
    simpa [u, v, Finset.sum_filter] using hvector s0 s1 hrel
  · have hrel : b0 + b2 = δ₃ := by simpa [b0, b2] using hcase
    let u : Fin 8 → Bool := fun i => i ∈ s0.1
    let v : Fin 8 → Bool := fun i => i ∈ s2.1
    apply hsep u v
    simpa [u, v, Finset.sum_filter] using hvector s0 s2 hrel
  · have hrel : b1 + b2 = δ₃ := by simpa [b1, b2] using hcase
    let u : Fin 8 → Bool := fun i => i ∈ s1.1
    let v : Fin 8 → Bool := fun i => i ∈ s2.1
    apply hsep u v
    simpa [u, v, Finset.sum_filter] using hvector s1 s2 hrel

/-!
The canonical obstruction is invariant under a change of coefficient-space
coordinates.  This interface is the form needed by the endpoint theorem once
the restriction of its involution is put into an eigenspace-adapted basis.
-/
theorem five_dissociated_eight_rank_three_flip_separation_impossible_of_linear_equiv
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    (e : (Fin 4 → ZMod 5) ≃ₗ[ZMod 5] V)
    (w : Fin 8 → V) (hw : HasDistinctSubsetSums w)
    (H : Module.End (ZMod 5) V) (δ : V)
    (δc : Fin 4 → ZMod 5)
    (hδ : ∀ j : Fin 4, j ≠ Fin.last 3 → δc j = 0)
    (hδV : e δc = δ)
    (hH : ∀ z : Fin 4 → ZMod 5,
      H (e z) = e (fiveRankThreeFlip z)) :
    ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then w i else 0) ≠
        δ + ∑ i, if v i then H (w i) else 0) := by
  classical
  let wc : Fin 8 → (Fin 4 → ZMod 5) := fun i => e.symm (w i)
  have hwc : HasDistinctSubsetSums wc := by
    intro s t hst
    apply hw
    simpa [wc, map_sum] using congrArg e hst
  have hcanon : ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then wc i else 0) ≠
        δc + ∑ i, if v i then fiveRankThreeFlip (wc i) else 0) :=
    five_dissociated_eight_rank_three_flip_separation_impossible wc hwc δc hδ
  intro hsep
  apply hcanon
  intro u v heq
  have hm := congrArg e heq
  have hwi (i : Fin 8) : e (wc i) = w i := by
    simp [wc]
  have hflip (i : Fin 8) : e (fiveRankThreeFlip (wc i)) = H (w i) := by
    calc
      e (fiveRankThreeFlip (wc i)) = H (e (wc i)) := (hH (wc i)).symm
      _ = H (w i) := by rw [hwi]
  have hmap_u : e (∑ i, if u i then wc i else 0) =
      ∑ i, if u i then w i else 0 := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hui : u i <;> simp [hui, hwi]
  have hmap_v : e (∑ i, if v i then fiveRankThreeFlip (wc i) else 0) =
      ∑ i, if v i then H (w i) else 0 := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hvi : v i <;> simp [hvi, hflip]
  apply hsep u v
  calc
    (∑ i, if u i then w i else 0) =
        e (∑ i, if u i then wc i else 0) := hmap_u.symm
    _ = e (δc + ∑ i, if v i then fiveRankThreeFlip (wc i) else 0) := hm
    _ = e δc + e (∑ i, if v i then fiveRankThreeFlip (wc i) else 0) := by
      rw [map_add]
    _ = δ + ∑ i, if v i then H (w i) else 0 := by rw [hδV, hmap_v]

/-!
The coordinate cover transports through any four-dimensional coefficient
space.  Keeping this transport explicit lets endpoint arguments work directly
with the local submodule `U`, rather than exposing an arbitrary choice of
coordinates in their theorem statements.
-/
theorem five_dissociated_eight_difference_cover_of_finrank_four
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [FiniteDimensional (ZMod 5) V]
    (hV : Module.finrank (ZMod 5) V = 4)
    (w : Fin 8 → V) (hw : HasDistinctSubsetSums w) :
    ∀ y : V,
      ∃ s t : Finset (Fin 8),
        y = (∑ i ∈ s, w i) - ∑ i ∈ t, w i := by
  intro y
  let B := Module.finBasis (ZMod 5) V
  let coord : Fin 8 → (Fin 4 → ZMod 5) := fun i j =>
    B.equivFun (w i) (Fin.cast hV.symm j)
  have hcoord : HasDistinctSubsetSums coord := by
    intro s t hst
    apply hw
    apply B.equivFun.injective
    funext j
    have hj := congrArg (fun q : Fin 4 → ZMod 5 => q (Fin.cast hV j)) hst
    simpa [coord, Finset.sum_apply] using hj
  let ycoord : Fin 4 → ZMod 5 := fun j =>
    B.equivFun y (Fin.cast hV.symm j)
  obtain ⟨s, t, hst⟩ := five_dissociated_eight_difference_cover coord hcoord ycoord
  refine ⟨s, t, ?_⟩
  apply B.equivFun.injective
  funext j
  have hj := congrArg (fun q : Fin 4 → ZMod 5 => q (Fin.cast hV j)) hst
  simpa [coord, ycoord, Finset.sum_apply] using hj

theorem five_dissociated_eight_sum_cover_of_finrank_four
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [FiniteDimensional (ZMod 5) V]
    (hV : Module.finrank (ZMod 5) V = 4)
    (w : Fin 8 → V) (hw : HasDistinctSubsetSums w) :
    ∀ y : V,
      ∃ s t : Finset (Fin 8),
        y = (∑ i ∈ s, w i) + ∑ i ∈ t, w i := by
  intro y
  let B := Module.finBasis (ZMod 5) V
  let coord : Fin 8 → (Fin 4 → ZMod 5) := fun i j =>
    B.equivFun (w i) (Fin.cast hV.symm j)
  have hcoord : HasDistinctSubsetSums coord := by
    intro s t hst
    apply hw
    apply B.equivFun.injective
    funext j
    have hj := congrArg (fun q : Fin 4 → ZMod 5 => q (Fin.cast hV j)) hst
    simpa [coord, Finset.sum_apply] using hj
  let ycoord : Fin 4 → ZMod 5 := fun j =>
    B.equivFun y (Fin.cast hV.symm j)
  obtain ⟨s, t, hst⟩ := five_dissociated_eight_sum_cover coord hcoord ycoord
  refine ⟨s, t, ?_⟩
  apply B.equivFun.injective
  funext j
  have hj := congrArg (fun q : Fin 4 → ZMod 5 => q (Fin.cast hV j)) hst
  simpa [coord, ycoord, Finset.sum_apply] using hj

theorem five_dissociated_eight_identity_separation_impossible_of_finrank_four
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [FiniteDimensional (ZMod 5) V]
    (hV : Module.finrank (ZMod 5) V = 4)
    (w : Fin 8 → V) (hw : HasDistinctSubsetSums w) (δ : V) :
    ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then w i else 0) ≠
        δ + ∑ i, if v i then w i else 0) := by
  intro hsep
  obtain ⟨s, t, hst⟩ :=
    five_dissociated_eight_difference_cover_of_finrank_four hV w hw δ
  let u : Fin 8 → Bool := fun i => i ∈ s
  let v : Fin 8 → Bool := fun i => i ∈ t
  apply hsep u v
  let B := Module.finBasis (ZMod 5) V
  apply B.equivFun.injective
  have hst' := (eq_sub_iff_add_eq.mp hst).symm
  funext j
  have hj := congrArg
    (fun q : V => (B.equivFun q) j)
    hst'
  simpa [B, u, v, Finset.sum_apply] using hj

theorem five_dissociated_eight_negation_separation_impossible_of_finrank_four
    {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    [FiniteDimensional (ZMod 5) V]
    (hV : Module.finrank (ZMod 5) V = 4)
    (w : Fin 8 → V) (hw : HasDistinctSubsetSums w) (δ : V) :
    ¬ (∀ u v : Fin 8 → Bool,
      (∑ i, if u i then w i else 0) ≠
        δ + ∑ i, if v i then - w i else 0) := by
  intro hsep
  obtain ⟨s, t, hst⟩ :=
    five_dissociated_eight_sum_cover_of_finrank_four hV w hw δ
  let u : Fin 8 → Bool := fun i => i ∈ s
  let v : Fin 8 → Bool := fun i => i ∈ t
  apply hsep u v
  let B := Module.finBasis (ZMod 5) V
  apply B.equivFun.injective
  have hst' : (∑ i ∈ s, w i) = δ - ∑ i ∈ t, w i := by
    rw [hst]
    abel
  funext j
  have hj := congrArg
    (fun q : V => (B.equivFun q) j)
    hst'
  simpa [B, u, v, Finset.sum_apply, map_neg, sub_eq_add_neg] using hj

end Fugue



