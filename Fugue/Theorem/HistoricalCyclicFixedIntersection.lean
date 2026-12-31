import Fugue.Theorem.HistoricalBinaryFiber

namespace Fugue

section Dimension

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- A cyclic action with at least three fixed dimensions cannot preserve the
pair record through the third erasure, have a common erasure image of at most
one dimension, and have a three-kernel span strictly larger than the pair. -/
theorem finrank_cyclic_kernel_sum_le_four_of_pair_identity
    (a b c u : Module.End K W) (hu : Function.Injective u)
    (hc : IsIdempotentElem c)
    (hFirst : ∀ x, b (u x) = u (a x)) (hSecond : ∀ x, c (u x) = u (b x))
    (pairDim : Module.finrank K (a.ker ⊔ b.ker : Submodule K W) = 4)
    (thirdDim : Module.finrank K c.ker = 2)
    (fixedDim : 3 ≤ Module.finrank K (u - 1).ker)
    (commonDim : Module.finrank K (a.range ⊓ b.range ⊓ c.range : Submodule K W) ≤ 1)
    (pairIdentity : ∀ x, (a.ker ⊔ b.ker).mkQ (c (u x)) = (a.ker ⊔ b.ker).mkQ x) :
    Module.finrank K (a.ker ⊔ b.ker ⊔ c.ker : Submodule K W) ≤ 4 := by
  let E := (u - 1).ker
  let J := a.ker ⊔ b.ker
  let common := a.range ⊓ b.range ⊓ c.range
  by_contra hlarge
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq J c.ker
  change Module.finrank K (J ⊔ c.ker : Submodule K W) +
    Module.finrank K (J ⊓ c.ker : Submodule K W) =
      Module.finrank K J + Module.finrank K c.ker at hsum
  change Module.finrank K J = 4 at pairDim
  change ¬ Module.finrank K (J ⊔ c.ker : Submodule K W) ≤ 4 at hlarge
  have small : Module.finrank K (J ⊓ c.ker : Submodule K W) ≤ 1 := by omega
  let gap := (c - 1).comp E.subtype
  have fixed (x : E) : u x.val = x.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp x.prop)
  have hRange : gap.range ≤ J ⊓ c.ker := by
    rintro _ ⟨x, rfl⟩
    change c x.val - x.val ∈ J ⊓ c.ker
    have hq := pairIdentity x.val
    rw [fixed x] at hq
    constructor
    · change c x.val - x.val ∈ J
      rw [← Submodule.ker_mkQ J]
      apply LinearMap.mem_ker.mpr
      rw [map_sub]
      exact sub_eq_zero.mpr hq
    · have hcc : c (c x.val) = c x.val := congrArg (fun f : Module.End K W => f x.val) hc
      change c (c x.val - x.val) = 0
      rw [map_sub, hcc, sub_self]
  have rankGap : Module.finrank K gap.range ≤ 1 := (Submodule.finrank_mono hRange).trans small
  let embed := E.subtype.comp gap.ker.subtype
  have hEmbed : Function.Injective embed :=
    E.subtype_injective.comp gap.ker.subtype_injective
  have hKer : embed.range ≤ common := by
    rintro _ ⟨x, rfl⟩
    let w : W := x.val.val
    have huW : u w = w := fixed x.val
    have hcW : c w = w := sub_eq_zero.mp (LinearMap.mem_ker.mp x.prop)
    have hbW : b w = w := hu (by rw [← hSecond, huW, hcW])
    have haW : a w = w := hu (by rw [← hFirst, huW, hbW])
    change w ∈ common
    exact ⟨⟨⟨w, haW⟩, ⟨w, hbW⟩⟩, ⟨w, hcW⟩⟩
  have nullGap : Module.finrank K gap.ker ≤ 1 := by
    rw [← LinearMap.finrank_range_of_inj hEmbed]
    exact (Submodule.finrank_mono hKer).trans commonDim
  have decomposition := gap.finrank_range_add_finrank_ker
  change 3 ≤ Module.finrank K E at fixedDim
  omega


set_option maxHeartbeats 500000 in
/-- Averaging an order-three action supplies three fixed dimensions from the
pair identity and the erasure-kernel dimensions. -/
theorem finrank_cyclic_fixed_ge_three_of_pair_identity
    (a b c u : Module.End K W) (hchar : (3 : K) ≠ 0)
    (hu : Function.Injective u) (hu3 : ∀ x, u (u (u x)) = x)
    (hFirst : ∀ x, b (u x) = u (a x)) (hSecond : ∀ x, c (u x) = u (b x))
    (ambientDim : Module.finrank K W = 7) (firstDim : Module.finrank K a.ker = 2)
    (pairDim : Module.finrank K (a.ker ⊔ b.ker : Submodule K W) = 4)
    (thirdDim : Module.finrank K c.ker = 2) (hc : IsIdempotentElem c)
    (pairIdentity : ∀ x, (a.ker ⊔ b.ker).mkQ (c (u x)) = (a.ker ⊔ b.ker).mkQ x) :
    3 ≤ Module.finrank K (u - 1).ker := by
  let E := (u - 1).ker
  let J := a.ker ⊔ b.ker
  let H := J ⊔ c.ker
  let proj := H.mkQ.comp E.subtype
  have uThird (x : W) : H.mkQ (u x) = H.mkQ x := by
    have hq := pairIdentity x
    change J.mkQ (c (u x)) = J.mkQ x at hq
    have hinc : J ≤ H := le_sup_left
    have hq' : H.mkQ (c (u x)) = H.mkQ x := by
      have hdiff : c (u x) - x ∈ J := by
        rw [← Submodule.ker_mkQ J, LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr hq
      have hz : c (u x) - x ∈ H.mkQ.ker := by
        rw [Submodule.ker_mkQ H]
        exact hinc hdiff
      have ho := LinearMap.mem_ker.mp hz
      rw [map_sub] at ho
      exact sub_eq_zero.mp ho
    exact (idempotent_preserves_kernel_quotient c hc H le_sup_right (u x)).symm.trans hq'
  let avg : W →ₗ[K] E := ((1 + u + u * u : Module.End K W)).codRestrict E (fun x => by
    rw [LinearMap.mem_ker]
    change u (x + u x + u (u x)) - (x + u x + u (u x)) = 0
    simp only [map_add, hu3]
    abel)
  have projectAverage (x : W) : proj (avg x) = (3 : K) • H.mkQ x := by
    change H.mkQ (x + u x + u (u x)) = (3 : K) • H.mkQ x
    simp only [map_add, uThird]
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have onto : Function.Surjective proj := by
    intro q
    obtain ⟨x, rfl⟩ := H.mkQ_surjective q
    refine ⟨(3 : K)⁻¹ • avg x, ?_⟩
    rw [map_smul, projectAverage, smul_smul, inv_mul_cancel₀ hchar, one_smul]
  let avgA := avg.comp a.ker.subtype
  have avgKer : avgA.range ≤ proj.ker := by
    rintro _ ⟨x, rfl⟩
    change proj (avg x.val) = 0
    have hinc : a.ker ≤ H := le_sup_left.trans le_sup_left
    have hzero : H.mkQ x.val = 0 := by
      apply LinearMap.mem_ker.mp
      rw [Submodule.ker_mkQ H]
      exact hinc x.prop
    rw [projectAverage, hzero, smul_zero]
  let twice := (u * u).comp (a.ker.subtype.comp avgA.ker.subtype)
  have twiceInj : Function.Injective twice :=
    (hu.comp hu).comp (a.ker.subtype_injective.comp avgA.ker.subtype_injective)
  have twiceRange : twice.range ≤ J ⊓ c.ker := by
    rintro _ ⟨x, rfl⟩
    let w : W := x.val.val
    have ha : a w = 0 := LinearMap.mem_ker.mp x.val.prop
    have hb : b (u w) = 0 := by rw [hFirst, ha, map_zero]
    have hc' : c (u (u w)) = 0 := by rw [hSecond, hb, map_zero]
    have hfirst : a.ker ≤ J := le_sup_left
    have hsecond : b.ker ≤ J := le_sup_right
    have hxJ : w + u w ∈ J :=
      J.add_mem (hfirst (LinearMap.mem_ker.mpr ha)) (hsecond (LinearMap.mem_ker.mpr hb))
    have hsum := congrArg Subtype.val (LinearMap.mem_ker.mp x.prop)
    change w + u w + u (u w) = 0 at hsum
    have hcancel : u (u w) = -(w + u w) := eq_neg_of_add_eq_zero_right hsum
    change u (u w) ∈ J ⊓ c.ker
    constructor
    · change u (u w) ∈ J
      rw [hcancel]
      exact J.neg_mem hxJ
    · exact LinearMap.mem_ker.mpr hc'
  have small : Module.finrank K avgA.ker ≤ Module.finrank K (J ⊓ c.ker : Submodule K W) := by
    rw [← LinearMap.finrank_range_of_inj twiceInj]
    exact Submodule.finrank_mono twiceRange
  have hcountA := avgA.finrank_range_add_finrank_ker
  rw [firstDim] at hcountA
  have hcountE := proj.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at hcountE
  have hquot := H.finrank_quotient_add_finrank
  rw [ambientDim] at hquot
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq J c.ker
  change Module.finrank K H + Module.finrank K (J ⊓ c.ker : Submodule K W) =
    Module.finrank K J + Module.finrank K c.ker at hsum
  rw [show Module.finrank K J = 4 from pairDim, thirdDim] at hsum
  have hsub := Submodule.finrank_mono avgKer
  change 3 ≤ Module.finrank K E
  omega


/-- In the seven-dimensional case, the common image bound and the pair
identity force the kernel sum into four dimensions. -/
theorem finrank_order_three_kernel_sum_le_four_of_pair_identity
    (a b c u : Module.End K W) (hchar : (3 : K) ≠ 0)
    (hu : Function.Injective u) (hu3 : ∀ x, u (u (u x)) = x)
    (hFirst : ∀ x, b (u x) = u (a x)) (hSecond : ∀ x, c (u x) = u (b x))
    (ambientDim : Module.finrank K W = 7) (firstDim : Module.finrank K a.ker = 2)
    (pairDim : Module.finrank K (a.ker ⊔ b.ker : Submodule K W) = 4)
    (thirdDim : Module.finrank K c.ker = 2) (hc : IsIdempotentElem c)
    (commonDim : Module.finrank K (a.range ⊓ b.range ⊓ c.range : Submodule K W) ≤ 1)
    (pairIdentity : ∀ x, (a.ker ⊔ b.ker).mkQ (c (u x)) = (a.ker ⊔ b.ker).mkQ x) :
    Module.finrank K (a.ker ⊔ b.ker ⊔ c.ker : Submodule K W) ≤ 4 := by
  have fixedDim := finrank_cyclic_fixed_ge_three_of_pair_identity a b c u hchar hu hu3
    hFirst hSecond ambientDim firstDim pairDim thirdDim hc pairIdentity
  exact finrank_cyclic_kernel_sum_le_four_of_pair_identity a b c u hu hc hFirst hSecond
    pairDim thirdDim fixedDim commonDim pairIdentity

end Dimension

end Fugue
