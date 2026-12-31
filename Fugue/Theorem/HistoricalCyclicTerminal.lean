import Fugue.Theorem.HistoricalExactCyclicPair
import Fugue.Theorem.HistoricalCyclicFixedIntersection
import Fugue.Theorem.HistoricalCyclicCommonImage

namespace Fugue

local notation "Z5" => ZMod 5
local instance historicalCyclicTerminalPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private def restrictCorner (p t : S.transitionMonoid) (left : p * t = t) :
    Module.End Z5 p.val.range :=
  LinearMap.codRestrict p.val.range (t.val.comp p.val.range.subtype)
    (fun x => ⟨t.val x, congrArg (fun s : S.transitionMonoid => s.val x) left⟩)

private theorem restrictCorner_ker (p t : S.transitionMonoid) (left : p * t = t) :
    (restrictCorner S p t left).ker = t.val.ker.comap p.val.range.subtype := by
  ext x
  change restrictCorner S p t left x = 0 ↔ t.val x.val = 0
  exact ⟨fun h => congrArg (fun y : p.val.range => y.val) h, fun h => Subtype.ext h⟩

private theorem restrictCorner_rank (p t : S.transitionMonoid)
    (left : p * t = t) (right : t * p = t) :
    Module.finrank Z5 (restrictCorner S p t left).range = rnk(t) := by
  let T := restrictCorner S p t left
  let forget := p.val.range.subtype.comp T.range.subtype
  have hInj : Function.Injective forget :=
    Subtype.val_injective.comp Subtype.val_injective
  have hrange : forget.range = t.val.range := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hx : x.val ∈ T.range := x.property
      obtain ⟨z, hz⟩ := hx
      refine ⟨z.val, ?_⟩
      exact congrArg (fun w : p.val.range => w.val) hz
    · rintro y ⟨x, rfl⟩
      let y : p.val.range := ⟨p.val x, LinearMap.mem_range_self p.val x⟩
      exact ⟨⟨T y, LinearMap.mem_range_self T y⟩,
        congrArg (fun s : S.transitionMonoid => s.val x) right⟩
  exact (LinearMap.finrank_range_of_inj hInj).symm.trans
    (congrArg (fun R : Submodule Z5 (Fin D → Z5) => Module.finrank Z5 R) hrange)

set_option maxHeartbeats 1900000 in
/-- At the actual rank-seven corner, the exact cycle and pair identity force
a missing hyperplane of reachable states. This isolates the remaining
global contradiction from all cyclic corner identities. -/
theorem historical_rank_seven_ternary_forces_forbidden_hyperplane
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7) :
    ∃ phi : (Fin D → Z5) →ₗ[Z5] Z5,
      phi ≠ 0 ∧ ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0 := by
  obtain ⟨d, order, _, pairIdentity⟩ :=
    historical_rank_seven_ternary_cyclic_erasures_with_pair_identities S hgen p hp hpp hp7
  let W := p.val.range
  let a := d.first.word
  let b := d.second.word
  let c := d.third.word
  let u := d.advance
  let v := d.reverse
  let AR := restrictCorner S p a d.first.leftAbsorbed
  let BR := restrictCorner S p b d.second.leftAbsorbed
  let CR := restrictCorner S p c d.third.leftAbsorbed
  let UR := restrictCorner S p u d.advanceLeft
  let VR := restrictCorner S p v d.reverseLeft
  let J := a.val.ker ⊔ b.val.ker
  let P := J.mkQ.comp W.subtype
  let L := AR.ker ⊔ BR.ker
  have pFix (x : W) : p.val x.val = x.val :=
    (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp x.prop
  have ARank : Module.finrank Z5 AR.range = 5 :=
    (restrictCorner_rank S p a d.first.leftAbsorbed d.first.rightAbsorbed).trans d.first.imageRank
  have BRank : Module.finrank Z5 BR.range = 5 :=
    (restrictCorner_rank S p b d.second.leftAbsorbed d.second.rightAbsorbed).trans d.second.imageRank
  have CRank : Module.finrank Z5 CR.range = 5 :=
    (restrictCorner_rank S p c d.third.leftAbsorbed d.third.rightAbsorbed).trans d.third.imageRank
  have ADim : Module.finrank Z5 AR.ker = 2 := by
    have h := AR.finrank_range_add_finrank_ker
    change Module.finrank Z5 AR.range + Module.finrank Z5 AR.ker = rnk(p) at h
    omega
  have BDim : Module.finrank Z5 BR.ker = 2 := by
    have h := BR.finrank_range_add_finrank_ker
    change Module.finrank Z5 BR.range + Module.finrank Z5 BR.ker = rnk(p) at h
    omega
  have CDim : Module.finrank Z5 CR.ker = 2 := by
    have h := CR.finrank_range_add_finrank_ker
    change Module.finrank Z5 CR.range + Module.finrank Z5 CR.ker = rnk(p) at h
    omega
  have kerA : AR.ker = a.val.ker.comap W.subtype := restrictCorner_ker S p a d.first.leftAbsorbed
  have kerB : BR.ker = b.val.ker.comap W.subtype := restrictCorner_ker S p b d.second.leftAbsorbed
  have kerC : CR.ker = c.val.ker.comap W.subtype := restrictCorner_ker S p c d.third.leftAbsorbed
  have hAbsInter := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp
    d.first.meaning d.second.meaning d.first.rightAbsorbed d.second.rightAbsorbed hp7
  have hInter : AR.ker ⊓ BR.ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [kerA, kerB] at hx
    have hy : x.val ∈ a.val.ker ⊓ b.val.ker := hx
    rw [hAbsInter] at hy
    exact (Submodule.mem_bot Z5).mpr (Subtype.ext ((pFix x).symm.trans (LinearMap.mem_ker.mp hy)))
  have LDim : Module.finrank Z5 L = 4 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq AR.ker BR.ker
    rw [hInter, finrank_bot, add_zero, ADim, BDim] at h
    exact h
  have QDim := finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7
    d.first.imageRank d.second.imageRank hAbsInter
  have PA := idempotent_preserves_kernel_quotient a.val
    (congrArg Subtype.val d.first.idempotent) J le_sup_left
  have Ponto : Function.Surjective P := by
    intro q
    obtain ⟨x, rfl⟩ := J.mkQ_surjective q
    refine ⟨⟨a.val x, ⟨a.val x, congrArg (fun s : S.transitionMonoid => s.val x) d.first.leftAbsorbed⟩⟩, ?_⟩
    exact PA x
  have Pker : P.ker = L := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · apply sup_le
      · intro x hx
        rw [kerA] at hx
        have hJ : x.val ∈ J := (show a.val.ker ≤ J from le_sup_left) hx
        exact LinearMap.mem_ker.mpr (Submodule.Quotient.mk_eq_zero J |>.mpr hJ)
      · intro x hx
        rw [kerB] at hx
        have hJ : x.val ∈ J := (show b.val.ker ≤ J from le_sup_right) hx
        exact LinearMap.mem_ker.mpr (Submodule.Quotient.mk_eq_zero J |>.mpr hJ)
    · have h := P.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr Ponto, finrank_top, QDim] at h
      change 3 + Module.finrank Z5 P.ker = rnk(p) at h
      change Module.finrank Z5 P.ker ≤ Module.finrank Z5 L
      rw [LDim]
      omega
  have hPair (x : W) : L.mkQ (CR (UR x)) = L.mkQ x := by
    have h := pairIdentity x.val
    change P (CR (UR x)) = P x at h
    have kill : CR (UR x) - x ∈ P.ker := LinearMap.mem_ker.mpr
      (by rw [map_sub, h, sub_self])
    rw [Pker] at kill
    exact sub_eq_zero.mp (show L.mkQ (CR (UR x)) - L.mkQ x = 0 by
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero L).mpr kill)
  have hUInj : Function.Injective UR := by
    intro x y he
    have cancel (z : W) : VR (UR z) = z :=
      Subtype.ext ((congrArg (fun s : S.transitionMonoid => s.val z.val) d.reverseAdvance).trans (pFix z))
    exact (cancel x).symm.trans ((congrArg VR he).trans (cancel y))
  have order3 : ∀ x, UR (UR (UR x)) = x := by
    intro x
    have h : u * u * u = p := (congrArg (fun t => t * u) order).trans d.reverseAdvance
    apply Subtype.ext
    exact (congrArg (fun s : S.transitionMonoid => s.val x.val) h).trans (pFix x)
  have advanceFirst : ∀ x, BR (UR x) = UR (AR x) := by
    intro x
    have h : b * u = u * a := by
      have hab : u * a * v = b := d.firstToSecond
      have hvu : v * u = p := d.reverseAdvance
      have hap : a * p = a := d.first.rightAbsorbed
      rw [← hab, mul_assoc (u * a), hvu, mul_assoc, hap]
    exact Subtype.ext (congrArg (fun s : S.transitionMonoid => s.val x.val) h)
  have advanceSecond : ∀ x, CR (UR x) = UR (BR x) := by
    intro x
    have h : c * u = u * b := by
      have hbc : u * b * v = c := d.secondToThird
      have hvu : v * u = p := d.reverseAdvance
      have hbp : b * p = b := d.second.rightAbsorbed
      rw [← hbc, mul_assoc (u * b), hvu, mul_assoc, hbp]
    exact Subtype.ext (congrArg (fun s : S.transitionMonoid => s.val x.val) h)
  have cIdem : IsIdempotentElem CR := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun s : S.transitionMonoid => s.val x.val) d.third.idempotent)
  let Common := a.val.range ⊓ b.val.range ⊓ c.val.range
  let CRel := AR.range ⊓ BR.range ⊓ CR.range
  have hCompare : Module.finrank Z5 CRel ≤ Module.finrank Z5 Common := by
    let forget : CRel →ₗ[Z5] Common :=
      LinearMap.codRestrict Common (W.subtype.comp CRel.subtype) fun x => by
        obtain ⟨⟨hA,hB⟩,hC⟩ := (show x.val ∈ (AR.range ⊓ BR.range) ⊓ CR.range from x.prop)
        obtain ⟨xA,eA⟩ := hA
        obtain ⟨xB,eB⟩ := hB
        obtain ⟨xC,eC⟩ := hC
        exact ⟨⟨⟨xA.val,congrArg (fun y : W => y.val) eA⟩,⟨xB.val,congrArg (fun y : W => y.val) eB⟩⟩,
          ⟨xC.val,congrArg (fun y : W => y.val) eC⟩⟩
    apply LinearMap.finrank_le_finrank_of_injective (f := forget)
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Common => z.val) h))
  have hLarge : 2 ≤ Module.finrank Z5 Common := by
    by_contra! hSmall
    have hRel : Module.finrank Z5 CRel ≤ 1 := by omega
    have hupper := finrank_order_three_kernel_sum_le_four_of_pair_identity AR BR CR UR
      (by decide : (3 : Z5) ≠ 0) hUInj order3 advanceFirst advanceSecond hp7 ADim LDim CDim cIdem hRel hPair
    have hLower := d.kernelSum
    change 5 ≤ Module.finrank Z5 ((a.val.ker.comap W.subtype ⊔ b.val.ker.comap W.subtype) ⊔
      c.val.ker.comap W.subtype : Submodule Z5 W) at hLower
    rw [← kerA, ← kerB, ← kerC] at hLower
    exact (by decide : ¬ (5 : ℕ) ≤ 4) (hLower.trans hupper)
  have hfirst := historical_cyclic_first_constant_word_rank_three S hgen p hp hpp hp7 d
  apply (historical_cyclic_common_image_ceiling_and_forbidden_hyperplane S p d).2
  change rnk(a * b * a) ≤ Module.finrank Z5 Common + 1
  exact hfirst.le.trans (by omega)

end Actual

end Fugue
