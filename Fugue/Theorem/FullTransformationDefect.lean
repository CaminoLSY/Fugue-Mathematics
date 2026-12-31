/-
# FullTransformationDefect

Binary cut additivity has a dimension cost: one minimal nonzero defect can
be transported into independent copies indexed by all unordered point pairs.
-/

import Fugue.Theorem.FullTransformationSigned
import Fugue.Theorem.FullTransformationTight

namespace Fugue

open scoped BigOperators

set_option maxHeartbeats 1500000

namespace TransformationCut

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def maskMap (s : Finset (Fin n)) : Function.End (Fin (n + 1)) :=
  fun x => if x ∈ s.image Fin.succ then x else 0

noncomputable def probe
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n) :
    Module.End K V := A (probeMap o i) - A zeroMap

noncomputable def transport
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n) :
    Module.End K V := A (transportMap o i) - A zeroMap

noncomputable def binaryCut
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) : Module.End K V := A (cutMap o s) - A zeroMap

noncomputable def binaryDefect
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) : Module.End K V := binaryCut A o s - ∑ i ∈ s, probe A o i

noncomputable def defectCore
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) (v : V) : V :=
  A (maskMap s) v - (∑ i ∈ s, transport A o i (probe A o i v)) - A zeroMap v

@[simp] theorem cutMap_zero (o : Fin n) (s : Finset (Fin n)) : cutMap o s 0 = 0 := by
  classical
  simp [cutMap, Finset.mem_image]

@[simp] theorem cutMap_succ (o i : Fin n) (s : Finset (Fin n)) :
    cutMap o s i.succ = if i ∈ s then o.succ else 0 := by
  classical
  simp [cutMap, Fin.succ_inj]

@[simp] theorem maskMap_zero (s : Finset (Fin n)) : maskMap s 0 = 0 := by
  classical
  simp [maskMap, Finset.mem_image]

@[simp] theorem maskMap_succ (i : Fin n) (s : Finset (Fin n)) :
    maskMap s i.succ = if i ∈ s then i.succ else 0 := by
  classical
  simp [maskMap, Fin.succ_inj]

theorem cutMap_empty (o : Fin n) : cutMap o ∅ = zeroMap := by
  classical
  funext x
  simp [cutMap, zeroMap, transformationConstant]

theorem cutMap_singleton (o i : Fin n) : cutMap o {i} = probeMap o i := by
  classical
  funext x
  simp [cutMap, probeMap]

theorem cutMap_maskMap (o : Fin n) (s t : Finset (Fin n)) :
    cutMap o s * maskMap t = cutMap o (s ∩ t) := by
  classical
  funext x
  change cutMap o s (maskMap t x) = cutMap o (s ∩ t) x
  refine Fin.cases ?_ (fun i => ?_) x
  · simp
  · by_cases hi : i ∈ t <;> simp [hi]

theorem binaryDefect_empty
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) :
    binaryDefect A o ∅ = 0 := by
  classical
  simp [binaryDefect, binaryCut, cutMap_empty]

theorem binaryDefect_singleton
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n) :
    binaryDefect A o {i} = 0 := by
  classical
  simp [binaryDefect, binaryCut, probe, cutMap_singleton]

theorem binaryCut_mem_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) (v : V) : binaryCut A o s v ∈ localImage A o := by
  classical
  have hec : localMap o * cutMap o s = cutMap o s := by
    funext x
    change localMap o (cutMap o s x) = cutMap o s x
    by_cases hx : x ∈ s.image Fin.succ <;>
      simp [localMap, cutMap, hx, Ne.symm (Fin.succ_ne_zero o)]
  have hez : localMap o * zeroMap = zeroMap := by
    funext x
    change localMap o 0 = 0
    simp [localMap, Ne.symm (Fin.succ_ne_zero o)]
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  have hm (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  refine ⟨binaryCut A o s v, ?_⟩
  change (localIdempotent A o * binaryCut A o s) v = binaryCut A o s v
  have he : localIdempotent A o * binaryCut A o s = binaryCut A o s := by
    dsimp [localIdempotent, binaryCut]
    rw [sub_mul, mul_sub, mul_sub, hm, hm, hm, hm, hec, hez, hz, hz]
    abel
  rw [he]

theorem probe_mem_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n) (v : V) :
    probe A o i v ∈ localImage A o := by
  simpa [binaryCut, cutMap_singleton, probe] using binaryCut_mem_image A o {i} v

theorem binaryCut_transport
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n)
    (s : Finset (Fin n)) :
    binaryCut A o s * transport A o i =
      if i ∈ s then localIdempotent A o else 0 := by
  classical
  have hct : cutMap o s * transportMap o i = if i ∈ s then localMap o else zeroMap := by
    funext x
    change cutMap o s (transportMap o i x) = _
    by_cases hx : x = o.succ <;> by_cases hi : i ∈ s <;>
      simp [transportMap, localMap, zeroMap, transformationConstant, hx, hi]
  have hcz : cutMap o s * zeroMap = zeroMap := by
    funext x
    change cutMap o s 0 = 0
    simp
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  have hm (f g : Function.End (Fin (n + 1))) : A f * A g = A (f * g) :=
    (A.map_mul f g).symm
  dsimp [binaryCut, transport]
  rw [sub_mul, mul_sub, mul_sub, hm, hm, hm, hm, hct, hcz, hz, hz]
  by_cases hi : i ∈ s <;> simp [hi, localIdempotent]

theorem probe_transport
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i j : Fin n) :
    probe A o i * transport A o j = if i = j then localIdempotent A o else 0 := by
  classical
  simpa [binaryCut, probe, cutMap_singleton, eq_comm] using binaryCut_transport A o j {i}

theorem zero_transport
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n) :
    A zeroMap * transport A o i = 0 := by
  have hz (f : Function.End (Fin (n + 1))) : zeroMap * f = zeroMap := rfl
  dsimp [transport]
  rw [mul_sub, ← A.map_mul, ← A.map_mul, hz, hz, sub_self]

theorem binaryCut_zero
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) : binaryCut A o s * A zeroMap = 0 := by
  have hcz : cutMap o s * zeroMap = zeroMap := by
    funext x
    change cutMap o s 0 = 0
    simp
  have hzz : zeroMap * zeroMap = (zeroMap : Function.End (Fin (n + 1))) := rfl
  dsimp [binaryCut]
  rw [sub_mul, ← A.map_mul, ← A.map_mul, hcz, hzz, sub_self]

theorem binaryCut_maskMap
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s t : Finset (Fin n)) : binaryCut A o s * A (maskMap t) = binaryCut A o (s ∩ t) := by
  have hz : zeroMap * maskMap t = (zeroMap : Function.End (Fin (n + 1))) := rfl
  dsimp [binaryCut]
  rw [sub_mul, ← A.map_mul, ← A.map_mul, cutMap_maskMap, hz]

theorem binaryDefect_transport
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n)
    (s : Finset (Fin n)) : binaryDefect A o s * transport A o i = 0 := by
  classical
  simp only [binaryDefect, sub_mul, Finset.sum_mul, binaryCut_transport, probe_transport]
  simp [eq_comm]

theorem binaryDefect_zero
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) : binaryDefect A o s * A zeroMap = 0 := by
  classical
  have hp (i : Fin n) : probe A o i * A zeroMap = 0 := by
    simpa [binaryCut, probe, cutMap_singleton] using binaryCut_zero A o {i}
  simp [binaryDefect, sub_mul, Finset.sum_mul, binaryCut_zero, hp]

theorem binaryCut_defectCore
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s t : Finset (Fin n)) (v : V) :
    binaryCut A o t (defectCore A o s v) = binaryDefect A o (t ∩ s) v := by
  classical
  have hbt (i : Fin n) : binaryCut A o t (transport A o i (probe A o i v)) =
      if i ∈ t then probe A o i v else 0 := by
    have he := congrArg (fun f : Module.End K V => f (probe A o i v))
      (binaryCut_transport A o i t)
    by_cases hi : i ∈ t <;>
      simpa [hi, localIdempotent_on_image A o _ (probe_mem_image A o i v)] using he
  have hmask : binaryCut A o t (A (maskMap s) v) = binaryCut A o (t ∩ s) v :=
    congrArg (fun f : Module.End K V => f v) (binaryCut_maskMap A o t s)
  have hz : binaryCut A o t (A zeroMap v) = 0 :=
    congrArg (fun f : Module.End K V => f v) (binaryCut_zero A o t)
  have hsum : (∑ i ∈ s, if i ∈ t then probe A o i v else 0) =
      ∑ i ∈ t ∩ s, probe A o i v := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [and_comm]
  simp only [defectCore, map_sub, map_sum, hmask, hbt, hz, sub_zero, hsum,
    binaryDefect, LinearMap.sub_apply, LinearMap.sum_apply]

theorem zero_defectCore
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (s : Finset (Fin n)) (v : V) : A zeroMap (defectCore A o s v) = 0 := by
  have hm : zeroMap * maskMap s = (zeroMap : Function.End (Fin (n + 1))) := rfl
  have hzz : zeroMap * zeroMap = (zeroMap : Function.End (Fin (n + 1))) := rfl
  have ht (i : Fin n) : A zeroMap (transport A o i (probe A o i v)) = 0 :=
    congrArg (fun f : Module.End K V => f (probe A o i v)) (zero_transport A o i)
  simp only [defectCore, map_sub, map_sum, ht, Finset.sum_const_zero, sub_zero]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← A.map_mul, ← A.map_mul, hm, hzz]
  simp

theorem probe_defectCore
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o i : Fin n)
    (s : Finset (Fin n)) (v : V) : probe A o i (defectCore A o s v) = 0 := by
  have he := binaryCut_defectCore A o s {i} v
  have hi : {i} ∩ s = if i ∈ s then {i} else ∅ := by
    classical
    by_cases h : i ∈ s <;> ext j <;> simp [h]
  rw [hi] at he
  classical
  by_cases h : i ∈ s <;>
    simpa [h, binaryCut, probe, cutMap_singleton, binaryDefect_singleton,
      binaryDefect_empty] using he

/-- Minimal nonadditivity can be extracted into a single conjunction. -/
theorem binaryDefect_extract_conjunction
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (hex : ∃ s : Finset (Fin n), binaryDefect A o s ≠ 0) :
    ∃ (s : Finset (Fin n)) (w c : V), 2 ≤ s.card ∧ c ≠ 0 ∧ A zeroMap w = 0 ∧
      ∀ t : Finset (Fin n), binaryCut A o t w = if s ⊆ t then c else 0 := by
  classical
  have hm : ∃ m : ℕ, ∃ s : Finset (Fin n), s.card = m ∧ binaryDefect A o s ≠ 0 := by
    obtain ⟨s, hs⟩ := hex
    exact ⟨s.card, s, rfl, hs⟩
  obtain ⟨s, hcard, hs⟩ := Nat.find_spec hm
  have hmin (t : Finset (Fin n)) (ht : t.card < s.card) : binaryDefect A o t = 0 := by
    by_contra hd
    exact Nat.find_min hm (by simpa [hcard] using ht) ⟨t, rfl, hd⟩
  have h2 : 2 ≤ s.card := by
    by_contra hn
    have hc : s.card = 0 ∨ s.card = 1 := by omega
    rcases hc with hc | hc
    · have he : s = ∅ := Finset.card_eq_zero.mp hc
      exact hs (by rw [he, binaryDefect_empty])
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      exact hs (by rw [hi, binaryDefect_singleton])
  have hv : ∃ v : V, binaryDefect A o s v ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hs
    ext v
    exact hn v
  obtain ⟨v, hv⟩ := hv
  refine ⟨s, defectCore A o s v, binaryDefect A o s v, h2, hv,
    zero_defectCore A o s v, ?_⟩
  intro t
  rw [binaryCut_defectCore]
  by_cases hst : s ⊆ t
  · have he : t ∩ s = s := Finset.inter_eq_right.mpr hst
    simp [hst, he]
  · have hne : t ∩ s ≠ s := by
      intro he
      apply hst
      rw [← he]
      exact Finset.inter_subset_left
    have hlt : (t ∩ s).card < s.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩)
    simp [hst, hmin (t ∩ s) hlt]

def pullbackSubset (g : Function.End (Fin (n + 1))) (s : Finset (Fin n)) :
    Finset (Fin n) := Finset.univ.filter (fun i => g i.succ ∈ s.image Fin.succ)

theorem cutMap_precompose (o : Fin n) (g : Function.End (Fin (n + 1)))
    (hg : g 0 = 0) (s : Finset (Fin n)) :
    cutMap o s * g = cutMap o (pullbackSubset g s) := by
  classical
  funext x
  change cutMap o s (g x) = cutMap o (pullbackSubset g s) x
  refine Fin.cases ?_ (fun i => ?_) x
  · simp [hg]
  · rw [cutMap_succ]
    simp [cutMap, pullbackSubset]

theorem binaryCut_precompose
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (g : Function.End (Fin (n + 1))) (hg : g 0 = 0) (s : Finset (Fin n)) :
    binaryCut A o s * A g = binaryCut A o (pullbackSubset g s) := by
  have hz : zeroMap * g = (zeroMap : Function.End (Fin (n + 1))) := rfl
  dsimp [binaryCut]
  rw [sub_mul, ← A.map_mul, ← A.map_mul, cutMap_precompose o g hg, hz]

/-- One conjunction of degree at least two forces one independent scalar
block for every unordered pair, on top of all rank-two local blocks. -/
theorem conjunctive_defect_dimension_bound [FiniteDimensional K V]
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hw₀ : A zeroMap v₀ ≠ 0)
    (s : Finset (Fin n)) (w c : V) (hs : 2 ≤ s.card) (hc : c ≠ 0)
    (hzw : A zeroMap w = 0)
    (hconj : ∀ t : Finset (Fin n), binaryCut A o t w = if s ⊆ t then c else 0) :
    n * Module.finrank K (localImage A o) + n.choose 2 + 1 ≤ Module.finrank K V := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  let ends : Edge n → Fin n × Fin n := fun r =>
    ⟨Classical.choose (Finset.card_eq_two.mp r.property),
      Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp r.property))⟩
  have hends (r : Edge n) : (ends r).1 ≠ (ends r).2 ∧
      r.val = {(ends r).1, (ends r).2} :=
    Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp r.property))
  let g : Edge n → Function.End (Fin (n + 1)) := fun r x =>
    if x = u.succ then (ends r).1.succ else
      if x ∈ s.image Fin.succ then (ends r).2.succ else 0
  have hg0 (r : Edge n) : g r 0 = 0 := by
    simp [g, Finset.mem_image, Ne.symm (Fin.succ_ne_zero u)]
  have hsub (r : Edge n) (t : Finset (Fin n)) :
      s ⊆ pullbackSubset (g r) t ↔ r.val ⊆ t := by
    constructor
    · intro h
      have hi := h hu
      have hj := h hv
      have hi' : (ends r).1 ∈ t := by
        simpa [pullbackSubset, g, Fin.succ_inj] using hi
      have hj' : (ends r).2 ∈ t := by
        simpa [pullbackSubset, g, Fin.succ_inj, Ne.symm huv, hv] using hj
      rw [(hends r).2]
      exact Finset.insert_subset_iff.mpr ⟨hi', Finset.singleton_subset_iff.mpr hj'⟩
    · intro h
      have hi : (ends r).1 ∈ t := h (by rw [(hends r).2]; simp)
      have hj : (ends r).2 ∈ t := h (by rw [(hends r).2]; simp)
      intro i his
      by_cases hui : i = u <;>
        simp [pullbackSubset, g, Fin.succ_inj, his, hui, hi, hj]
  let z := A zeroMap
  let w₀ := A zeroMap v₀
  let U := localImage A o
  let W : Submodule K V := K ∙ c
  let C : K ≃ₗ[K] W := LinearEquiv.toSpanNonzeroSingleton K V c hc
  let S : Edge n → W →ₗ[K] V := fun r =>
    (LinearMap.toSpanSingleton K V (A (g r) w)).comp C.symm.toLinearMap
  have hSy (r : Edge n) (y : W) : S r y = C.symm y • A (g r) w := rfl
  have hzv (r : Edge n) : z (A (g r) w) = 0 := by
    have he : zeroMap * g r = (zeroMap : Function.End (Fin (n + 1))) := rfl
    change (A zeroMap * A (g r)) w = 0
    rw [← A.map_mul, he]
    exact hzw
  have hbv (r : Edge n) (t : Finset (Fin n)) :
      binaryCut A o t (A (g r) w) = if r.val ⊆ t then c else 0 := by
    rw [← Module.End.mul_apply, binaryCut_precompose A o (g r) (hg0 r), hconj]
    simp only [hsub r t]
  have hpv (i : Fin n) (r : Edge n) : probe A o i (A (g r) w) = 0 := by
    have hn : ¬ r.val ⊆ {i} := by
      intro h
      have hh := Finset.card_le_card h
      simp only [r.property, Finset.card_singleton] at hh
      omega
    simpa [binaryCut, probe, cutMap_singleton, hn] using hbv r {i}
  have hqv (r t : Edge n) : binaryDefect A o r.val (A (g t) w) =
      if r = t then c else 0 := by
    have hiff : t.val ⊆ r.val ↔ r = t := by
      constructor
      · intro h
        apply Subtype.ext
        exact (Finset.eq_of_subset_of_card_le h (by rw [r.property, t.property])).symm
      · intro h
        subst r
        exact Finset.Subset.refl _
    simp only [binaryDefect, LinearMap.sub_apply, LinearMap.sum_apply, hbv,
      hpv, Finset.sum_const_zero, sub_zero, hiff]
  have hZT (i : Fin n) (x : U) : z (transport A o i x) = 0 :=
    congrArg (fun f : Module.End K V => f x) (zero_transport A o i)
  have hZS (r : Edge n) (y : W) : z (S r y) = 0 := by
    rw [hSy, map_smul, hzv, smul_zero]
  have hZw : z w₀ = w₀ := by
    have he : zeroMap * zeroMap = (zeroMap : Function.End (Fin (n + 1))) := rfl
    change (A zeroMap * A zeroMap) v₀ = A zeroMap v₀
    rw [← A.map_mul, he]
  have hPT (i j : Fin n) (x : U) : probe A o i (transport A o j x) =
      if i = j then (x : V) else 0 := by
    have he := congrArg (fun f : Module.End K V => f x) (probe_transport A o i j)
    by_cases hij : i = j <;>
      simpa [hij, localIdempotent_on_image A o x x.property] using he
  have hPS (i : Fin n) (r : Edge n) (y : W) : probe A o i (S r y) = 0 := by
    rw [hSy, map_smul, hpv, smul_zero]
  have hPw (i : Fin n) : probe A o i w₀ = 0 := by
    have he := congrArg (fun f : Module.End K V => f v₀) (binaryCut_zero A o {i})
    simpa [binaryCut, probe, cutMap_singleton, w₀] using he
  have hQT (r : Edge n) (i : Fin n) (x : U) :
      binaryDefect A o r.val (transport A o i x) = 0 :=
    congrArg (fun f : Module.End K V => f x) (binaryDefect_transport A o i r.val)
  have hQS (r t : Edge n) (y : W) : binaryDefect A o r.val (S t y) =
      if r = t then (1 : K) • (y : V) else 0 := by
    rw [hSy, map_smul, hqv]
    by_cases hrt : r = t
    · simp only [hrt, if_true, one_smul]
      exact LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul K V c hc y
    · simp [hrt]
  have hQw (r : Edge n) : binaryDefect A o r.val w₀ = 0 :=
    congrArg (fun f : Module.End K V => f v₀) (binaryDefect_zero A o r.val)
  have hd := detected_blocks_dimension_bound U W
    (fun i => (transport A o i).comp U.subtype) S z (probe A o)
    (fun r => binaryDefect A o r.val) w₀ (1 : K) one_ne_zero hw₀
    hZT hZS hZw hPT hPS hPw hQT hQS hQw
  simpa [U, W, edge_card, finrank_span_singleton hc] using hd

/-- Any nonzero binary additivity defect costs an entire layer of pair blocks. -/
theorem binaryDefect_dimension_bound [FiniteDimensional K V]
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hw₀ : A zeroMap v₀ ≠ 0)
    (hex : ∃ s : Finset (Fin n), binaryDefect A o s ≠ 0) :
    n * Module.finrank K (localImage A o) + n.choose 2 + 1 ≤ Module.finrank K V := by
  obtain ⟨s, w, c, hs, hc, hzw, hconj⟩ := binaryDefect_extract_conjunction A o hex
  exact conjunctive_defect_dimension_bound A o v₀ hw₀ s w c hs hc hzw hconj

theorem binaryDefect_eq_zero_of_dimension_lt [FiniteDimensional K V]
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hw₀ : A zeroMap v₀ ≠ 0)
    (hdim : Module.finrank K V < n * Module.finrank K (localImage A o) + n.choose 2 + 1)
    (s : Finset (Fin n)) : binaryDefect A o s = 0 := by
  by_contra hn
  exact (Nat.not_le_of_lt hdim) (binaryDefect_dimension_bound A o v₀ hw₀ ⟨s, hn⟩)

theorem cutMap_injective (o : Fin n) : Function.Injective (cutMap o) := by
  classical
  intro s t h
  ext i
  have hi := congrFun h i.succ
  rw [cutMap_succ, cutMap_succ] at hi
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [hs, ht, Fin.succ_ne_zero o, Ne.symm (Fin.succ_ne_zero o)] at hi ⊢

noncomputable def tailWeights
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) (v₀ : V) :
    Fin n → localImage A o := fun i => ⟨probe A o i v₀, probe_mem_image A o i v₀⟩

/-- When all binary defects vanish, the singleton orbit weights have distinct
subset sums in the local image. -/
theorem tailWeights_dissociated
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n)
    (v₀ : V) (hcyc : Function.Injective (fun g => A g v₀))
    (hadd : ∀ s : Finset (Fin n), binaryDefect A o s = 0) :
    HasDistinctSubsetSums (tailWeights A o v₀) := by
  classical
  intro s t he
  apply cutMap_injective o
  apply hcyc
  have hs : binaryCut A o s = ∑ i ∈ s, probe A o i := by
    have hd := hadd s
    change binaryCut A o s - (∑ i ∈ s, probe A o i) = 0 at hd
    exact sub_eq_zero.mp hd
  have ht : binaryCut A o t = ∑ i ∈ t, probe A o i := by
    have hd := hadd t
    change binaryCut A o t - (∑ i ∈ t, probe A o i) = 0 at hd
    exact sub_eq_zero.mp hd
  have he' := congrArg (Submodule.subtype (localImage A o)) he
  simp only [map_sum] at he'
  have hb : binaryCut A o s v₀ = binaryCut A o t v₀ := by
    rw [hs, ht]
    simpa [tailWeights, LinearMap.sum_apply] using he'
  change A (cutMap o s) v₀ - A zeroMap v₀ =
    A (cutMap o t) v₀ - A zeroMap v₀ at hb
  exact sub_left_inj.mp hb

theorem constants_difference_mem_image
    (A : Function.End (Fin (n + 1)) →* Module.End K V) (o : Fin n) (v₀ : V) :
    A (transformationConstant o.succ) v₀ - A zeroMap v₀ ∈ localImage A o := by
  have hec : localMap o * transformationConstant o.succ =
      transformationConstant o.succ := by
    funext x
    change localMap o o.succ = o.succ
    simp [localMap]
  have hzc : zeroMap * transformationConstant o.succ =
      (zeroMap : Function.End (Fin (n + 1))) := rfl
  refine ⟨A (transformationConstant o.succ) v₀, ?_⟩
  change (A (localMap o) - A zeroMap) (A (transformationConstant o.succ) v₀) = _
  rw [LinearMap.sub_apply, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ← A.map_mul, ← A.map_mul, hec, hzc]

private theorem cyclic_constant_zero_ne_zero {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin (n + 1))) K D) (o : Fin n) :
    linearCyclicModuleAction R zeroMap R.v₀ ≠ 0 := by
  have hn : transformationConstant o.succ ≠ (zeroMap : Function.End (Fin (n + 1))) := by
    intro h
    have hi := congrFun h 0
    exact Fin.succ_ne_zero o hi
  exact linear_cyclic_left_zero_orbit_ne_zero R zeroMap
    (transformationConstant o.succ) rfl hn

end TransformationCut

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Binary cut additivity is forced throughout the previously unresolved
dimension interval. -/
theorem full_transformation_five_nine_low_dimension_binary_additivity {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) (hD : D ≤ 40)
    (s : Finset (Fin 8)) :
    TransformationCut.binaryDefect (linearCyclicModuleAction R) (0 : Fin 8) s = 0 := by
  obtain ⟨hu, _⟩ := full_transformation_five_nine_low_dimension_structure R hD
  apply TransformationCut.binaryDefect_eq_zero_of_dimension_lt
    (linearCyclicModuleAction R) (0 : Fin 8) R.v₀
    (TransformationCut.cyclic_constant_zero_ne_zero R (0 : Fin 8)) _ s
  simpa [Module.finrank_pi_fintype, Nat.choose_two_right, hu] using
    (by omega : D < 61)

/-- The defect cost closes the entire `34–40` interval: all linear cyclic
representations of `T₉/F₅` have dimension at least `41`. -/
theorem full_transformation_five_nine_dimension_lower_bound_exact {D : ℕ}
    (R : LinearCyclicRep (Function.End (Fin 9)) (ZMod 5) D) : 41 ≤ D := by
  classical
  by_contra hn
  have hD : D ≤ 40 := by omega
  let A := linearCyclicModuleAction R
  let o : Fin 8 := 0
  let U := TransformationCut.localImage A o
  let w : Fin 8 → U := TransformationCut.tailWeights A o R.v₀
  let wa := A TransformationCut.zeroMap R.v₀
  let wb := A (transformationConstant o.succ) R.v₀
  have hu : Module.finrank (ZMod 5) U = 4 :=
    (full_transformation_five_nine_low_dimension_structure R hD).1
  have hadd (s : Finset (Fin 8)) : TransformationCut.binaryDefect A o s = 0 :=
    full_transformation_five_nine_low_dimension_binary_additivity R hD s
  have hw : HasDistinctSubsetSums w :=
    TransformationCut.tailWeights_dissociated A o R.v₀ R.cyclic hadd
  let δ : U := ⟨wb - wa, TransformationCut.constants_difference_mem_image A o R.v₀⟩
  apply five_dissociated_eight_negation_separation_impossible_of_finrank_four hu w hw δ
  intro u v he
  let su : Finset (Fin 8) := Finset.univ.filter (fun i => u i)
  let sv : Finset (Fin 8) := Finset.univ.filter (fun i => v i)
  have horbit (s : Finset (Fin 8)) :
      A (TransformationCut.cutMap o s) R.v₀ = wa + ∑ i ∈ s, (w i : Fin D → ZMod 5) := by
    have hd := hadd s
    have hb : TransformationCut.binaryCut A o s = ∑ i ∈ s, TransformationCut.probe A o i :=
      sub_eq_zero.mp hd
    have he := congrArg (fun f : Module.End (ZMod 5) (Fin D → ZMod 5) => f R.v₀) hb
    change A (TransformationCut.cutMap o s) R.v₀ - wa =
      (∑ i ∈ s, TransformationCut.probe A o i) R.v₀ at he
    simp only [LinearMap.sum_apply] at he
    simpa [w, TransformationCut.tailWeights, add_comm] using (sub_eq_iff_eq_add.mp he)
  have hsum : (∑ i ∈ su, (w i : Fin D → ZMod 5)) =
      (wb - wa) - ∑ i ∈ sv, (w i : Fin D → ZMod 5) := by
    have he' := congrArg (Submodule.subtype U) he
    simp only [map_sum, map_add, map_neg] at he'
    change (∑ i, ((if u i then w i else 0 : U) : Fin D → ZMod 5)) =
      (wb - wa) + ∑ i, ((if v i then -w i else 0 : U) : Fin D → ZMod 5) at he'
    have hcu (i : Fin 8) : ((if u i then w i else 0 : U) : Fin D → ZMod 5) =
        if u i then (w i : Fin D → ZMod 5) else 0 := by
      cases hi : u i <;> simp [hi]
    have hcv (i : Fin 8) : ((if v i then -w i else 0 : U) : Fin D → ZMod 5) =
        if v i then -(w i : Fin D → ZMod 5) else 0 := by
      cases hi : v i <;> simp [hi]
    have hnv : (∑ i, if v i then -(w i : Fin D → ZMod 5) else 0) =
        -(∑ i, if v i then (w i : Fin D → ZMod 5) else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      cases hv : v i <;> simp [hv]
    simp only [hcu, hcv, hnv] at he'
    simpa [su, sv, Finset.sum_filter, sub_eq_add_neg] using he'
  let fv := TransformationCut.flipMap o * TransformationCut.cutMap o sv
  have hcomp : A (TransformationCut.cutMap o sv) + A fv =
      A TransformationCut.zeroMap + A (transformationConstant o.succ) := by
    apply full_transformation_five_nine_binary_complement_identity R (by omega)
    intro x
    change TransformationCut.cutMap o sv x = 0 ∨ TransformationCut.cutMap o sv x = o.succ
    dsimp [TransformationCut.cutMap]
    split_ifs <;> simp
  have hcompv := congrArg (fun f : Module.End (ZMod 5) (Fin D → ZMod 5) => f R.v₀) hcomp
  change A (TransformationCut.cutMap o sv) R.v₀ + A fv R.v₀ = wa + wb at hcompv
  have hfvorbit : A fv R.v₀ = wb - ∑ i ∈ sv, (w i : Fin D → ZMod 5) := by
    rw [horbit] at hcompv
    have heq := congrArg (fun z : Fin D → ZMod 5 => z - wa - ∑ i ∈ sv, (w i : Fin D → ZMod 5)) hcompv
    simpa only [add_sub_cancel_left] using (by convert heq using 1 <;> abel)
  have hcollision : A (TransformationCut.cutMap o su) R.v₀ = A fv R.v₀ := by
    rw [horbit, hfvorbit, hsum]
    abel
  have hmaps : TransformationCut.cutMap o su = fv := R.cyclic hcollision
  have hz := congrFun hmaps 0
  change TransformationCut.cutMap o su 0 =
    TransformationCut.flipMap o (TransformationCut.cutMap o sv 0) at hz
  simp [TransformationCut.flipMap, o] at hz

theorem full_transformation_five_nine_linear_dimension_exact :
    linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) = (41 : WithTop ℕ) := by
  apply le_antisymm
  · exact full_transformation_five_nine_dimension_bounds.2
  · apply le_minimumDimension_of_feasible_bound
    intro D hD
    obtain ⟨R⟩ := hD
    exact_mod_cast full_transformation_five_nine_dimension_lower_bound_exact R

theorem full_transformation_five_nine_affine_dimension_exact :
    affineCyclicDimension (Function.End (Fin 9)) (ZMod 5) = (40 : WithTop ℕ) := by
  have hgap := full_transformation_affine_linear_dimension_gap
    (K := ZMod 5) (by decide : 2 ≤ 9)
  apply (WithTop.add_right_inj (by simp : (1 : WithTop ℕ) ≠ ⊤)).mp
  calc
    affineCyclicDimension (Function.End (Fin 9)) (ZMod 5) + 1 =
        linearCyclicDimension (Function.End (Fin 9)) (ZMod 5) := hgap.symm
    _ = 41 := full_transformation_five_nine_linear_dimension_exact
    _ = (40 : WithTop ℕ) + 1 := by norm_num

end Fugue
