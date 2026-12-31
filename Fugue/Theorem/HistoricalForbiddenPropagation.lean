import Fugue.Theorem.HistoricalActualForbiddenKernel
import Fugue.Theorem.HistoricalFourHubOperators
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Fugue

/-- In dimension nine, a dual subspace of dimension at least three whose
restriction to a seven-dimensional image has rank at most one has its
entire common kernel inside that image. -/
theorem dual_common_kernel_inside_rank_seven_image
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Submodule K (Module.Dual K V)) (W : Submodule K V)
    (hV : Module.finrank K V = 9) (hW : Module.finrank K W = 7)
    (hRestriction : Module.finrank K (F.map W.subtype.dualMap) ≤ 1)
    (hF : 3 ≤ Module.finrank K F) :
    Module.finrank K F.dualCoannihilator = 6 ∧ F.dualCoannihilator ≤ W := by
  let H := (F.map W.subtype.dualMap).dualCoannihilator
  have hH := Subspace.finrank_add_finrank_dualCoannihilator_eq (F.map W.subtype.dualMap)
  change Module.finrank K (F.map W.subtype.dualMap) + Module.finrank K H = Module.finrank K W at hH
  have known := Subspace.finrank_add_finrank_dualCoannihilator_eq F
  have hInto : H.map W.subtype ≤ F.dualCoannihilator := by
    rintro _ ⟨w, hw, rfl⟩
    apply (Submodule.mem_dualCoannihilator w.val).mpr
    intro phi hp
    exact (Submodule.mem_dualCoannihilator w).mp hw (W.subtype.dualMap phi)
      (Submodule.mem_map_of_mem hp)
  have hMap : Module.finrank K (H.map W.subtype) = Module.finrank K H :=
    Submodule.finrank_map_subtype_eq W H
  have same : H.map W.subtype = F.dualCoannihilator :=
    Submodule.eq_of_le_of_finrank_le hInto (by rw [hMap]; omega)
  refine ⟨?_,?_⟩
  · have hr := congrArg (fun X : Submodule K V => Module.finrank K X) same
    rw [hMap] at hr
    omega
  · rw [← same]
    rintro _ ⟨w, _, rfl⟩
    exact w.prop

section Actual

local notation "Z5" => ZMod 5
local instance historicalForbiddenPropagationPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private theorem absorbed_meaning_idempotent_below
    (p t : S.transitionMonoid) (hpp : p * p = p)
    (left : p * t = t) (right : t * p = t) (meaningIdem : sem t * sem t = sem t) :
    ∃ z : S.transitionMonoid, sem z = sem t ∧ z * z = z ∧ p * z = z ∧ z * p = z ∧
      z.val.range ≤ t.val.range := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  obtain ⟨u,hu,huu,huT⟩ := finite_linear_idempotent_below_lift
    (MonoidHom.mrange (FreeMonoid.lift S.step)) sem t meaningIdem
  have htP : t.val.range ≤ p.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨t.val x,congrArg (fun op : S.transitionMonoid => op.val x) left⟩
  have hpU : p * u = u := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp
      (htP (huT (LinearMap.mem_range_self u.val x)))
  let z := u * p
  have hsem : sem z = sem t := by
    change sem (u * p) = sem t
    rw [map_mul,hu,← map_mul, right]
  have hzz : z * z = z := by
    calc
      z * z = u * (p * u) * p := by simp only [z,mul_assoc]
      _ = z := by rw [hpU,huu]
  have hzL : p * z = z := by
    change p * (u * p) = u * p
    rw [← mul_assoc,hpU]
  have hzR : z * p = z := by
    change u * p * p = u * p
    rw [mul_assoc,hpp]
  exact ⟨z,hsem,hzz,hzL,hzR,(LinearMap.range_comp_le_range p.val u.val).trans huT⟩

private abbrev firstThree : Fin 3 ↪ Fin 9 := Fin.castLEEmb (by decide)

private theorem rank_at_least_seven_of_three_outputs (hgen : Function.Surjective interpret)
    (w : S.transitionMonoid) (labels : Fin 3 ↪ Fin 9)
    (hit : ∀ j, labels j ∈ Set.range (sem w)) : 7 ≤ rnk(w) := by
  have cap := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S w labels hit
  rw [ZMod.card] at cap
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 6 < 3 ^ 9).trans cap)

/-- The rank-seven prefix can be chosen as a two-sided absorbed, actual
idempotent inside the given rank-nine four-label corner. -/
theorem historical_nested_rank_seven_prefix_in_rank_nine_corner
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p * p = p) (hp9 : rnk(p) = 9) :
    ∃ a : S.transitionMonoid, sem a = prefixRetraction (by decide) 3 ∧ a * a = a ∧
      p * a = a ∧ a * p = a ∧ rnk(a) = 7 := by
  obtain ⟨q,hq,_,hq7⟩ := historical_rank_seven_prefix_three_of_rank_nine_prefix_four S hgen p hp hpp hp9
  let w := p * q * p
  have left : p * w = w := by simp only [w,← mul_assoc,hpp]
  have right : w * p = w := by simp only [w,mul_assoc,hpp]
  have meaning : sem w = prefixRetraction (by decide) 3 := by
    simp only [w,map_mul,hp,hq]
    funext i
    fin_cases i <;> decide
  have idem : sem w * sem w = sem w := by
    rw [meaning]
    funext i
    fin_cases i <;> decide
  obtain ⟨a,ha,haa,haL,haR,hrange⟩ := absorbed_meaning_idempotent_below S p w hpp left right idem
  have aMeaning := ha.trans meaning
  have high : rnk(a) ≤ 7 := by
    have hc := Submodule.finrank_mono
      (LinearMap.range_comp_le_range p.val (p*q).val :
        w.val.range ≤ (p*q).val.range)
    have hb : Module.finrank Z5 (p*q).val.range ≤ rnk(q) :=
      Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right q.val p.val) (Module.rank_lt_aleph0 _ _)
    exact (Submodule.finrank_mono hrange).trans (hc.trans (hb.trans hq7.le))
  have low := rank_at_least_seven_of_three_outputs S hgen a firstThree (by
    intro j
    refine ⟨firstThree j, ?_⟩
    rw [aMeaning]
    fin_cases j <;> rfl)
  exact ⟨a,aMeaning,haa,haL,haR,le_antisymm high low⟩


private def fourSwap : Function.End (Fin 9) := fun i =>
  let j := prefixRetraction (by decide : 0 < 9) 4 i
  if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 3 else 2

/-- In the four-label prefix, merge label two into one and fix the other
three labels. -/
def fourMergeTwoIntoOne : Function.End (Fin 9) := fun i =>
  let j := prefixRetraction (by decide : 0 < 9) 4 i
  if j = 2 then 1 else j

/-- A disjoint rank-seven erase and a transfer onto its image can be chosen
using an arbitrary semantic permutation lift. No actual unit is needed. -/
theorem historical_rank_seven_disjoint_merge_with_surjective_transfer
    (hgen : Function.Surjective interpret)
    (p a : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 4) (hpp : p * p = p)
    (ha : sem a = prefixRetraction (by decide) 3) (ha7 : rnk(a) = 7) :
    ∃ b r : S.transitionMonoid, sem b = fourMergeTwoIntoOne ∧
      b * b = b ∧ p * b = b ∧ b * p = b ∧ rnk(b) = 7 ∧
      (∀ y : b.val.range, ∃ x : a.val.range, (b*r).val x.val = y.val) := by
  obtain ⟨r,hr⟩ := S.transitionMeaning_surjective hgen Function.injective_id fourSwap
  let t := (p*r) * a * (r*p)
  have tL : p * t = t := by simp only [t, ← mul_assoc,hpp]
  have tR : t * p = t := by simp only [t, mul_assoc,hpp]
  have tm : sem t = fourMergeTwoIntoOne := by
    simp only [t,map_mul,hp,ha,hr]
    funext i
    fin_cases i <;> decide
  have tidem : sem t * sem t = sem t := by
    rw [tm]
    funext i
    fin_cases i <;> decide
  obtain ⟨b,hb,hbb,hbL,hbR,below⟩ := absorbed_meaning_idempotent_below S p t hpp tL tR tidem
  have bMeaning := hb.trans tm
  have hUpper : rnk(b) ≤ 7 := by
    have hLeft : Module.finrank Z5 ((p*r)*a).val.range ≤ rnk(a) :=
      Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right a.val (p*r).val) (Module.rank_lt_aleph0 _ _)
    have hTwo : t.val.range ≤ ((p*r)*a).val.range :=
      LinearMap.range_comp_le_range (r*p).val ((p*r)*a).val
    exact (Submodule.finrank_mono (below.trans hTwo)).trans (hLeft.trans ha7.le)
  let labels : Fin 3 ↪ Fin 9 := ⟨fun j => if j = 2 then 3 else j.castLE (by decide), by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have labelHit (j : Fin 3) : labels j ∈ Set.range (sem b) := by
    refine ⟨labels j, ?_⟩
    rw [bMeaning]
    fin_cases j <;> decide
  have bRank : rnk(b) = 7 :=
    le_antisymm hUpper (rank_at_least_seven_of_three_outputs S hgen b labels labelHit)
  have transitionHit (j : Fin 3) : labels j ∈ Set.range (sem (b*r*a)) := by
    refine ⟨fourSwap (labels j),?_⟩
    rw [map_mul,map_mul,bMeaning,ha,hr]
    fin_cases j <;> decide
  have hTransfer := rank_at_least_seven_of_three_outputs S hgen (b*r*a) labels transitionHit
  have hIn : (b*r*a).val.range ≤ b.val.range := by
    rw [mul_assoc]
    exact LinearMap.range_comp_le_range (r*a).val b.val
  have hRange := Submodule.eq_of_le_of_finrank_le hIn (bRank.le.trans hTransfer)
  refine ⟨b,r,bMeaning,hbb,hbL,hbR,bRank,?_⟩
  intro y
  have yIn : y.val ∈ (b*r*a).val.range := (le_of_eq hRange.symm) y.prop
  obtain ⟨x,hx⟩ := yIn
  exact ⟨⟨a.val x,LinearMap.mem_range_self a.val x⟩,hx⟩

/-- A transfer that is onto the second image carries the first image's
projective uniqueness for forbidden covectors to that second image. -/
theorem historical_forbidden_covectors_restrict_proportionally_after_transfer
    (hgen : Function.Surjective interpret) (a b t : S.transitionMonoid)
    (ha : sem a = prefixRetraction (by decide) 3) (haa : a * a = a) (ha7 : rnk(a) = 7)
    (onto : ∀ y : b.val.range, ∃ x : a.val.range, t.val x.val = y.val)
    (phi psi : (Fin D → Z5) →ₗ[Z5] Z5)
    (hPhi : ∀ u : S.transitionMonoid, phi (u.val S.initial) ≠ 0)
    (hPsi : ∀ u : S.transitionMonoid, psi (u.val S.initial) ≠ 0) :
    ∃ c : Z5, psi.comp b.val.range.subtype = c • phi.comp b.val.range.subtype := by
  obtain ⟨c,hc⟩ := historical_rank_seven_forbidden_covectors_restrict_proportionally S hgen a ha haa ha7
    (phi.comp t.val) (psi.comp t.val) (fun u => hPhi (t*u)) (fun u => hPsi (t*u))
  refine ⟨c, LinearMap.ext (fun y => ?_)⟩
  obtain ⟨x,hx⟩ := onto y
  have he := congrArg (fun f : a.val.range →ₗ[Z5] Z5 => f x) hc
  change psi (t.val x.val) = c * phi (t.val x.val) at he
  change psi y.val = c * phi y.val
  rwa [hx] at he

/-- Span of restrictions of all globally forbidden covectors to one image. -/
def forbiddenRestrictionSpace (V : Submodule Z5 (Fin D → Z5)) :
    Submodule Z5 (Module.Dual Z5 V) :=
  Submodule.span Z5 {f | ∃ phi : (Fin D → Z5) →ₗ[Z5] Z5,
    (∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) ∧ f = phi.comp V.subtype}

private theorem rank_of_forbidden_restriction_le_one
    (V U : Submodule Z5 (Fin D → Z5))
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (proportion : ∀ theta : (Fin D → Z5) →ₗ[Z5] Z5,
      (∀ t : S.transitionMonoid, theta (t.val S.initial) ≠ 0) →
      ∃ c : Z5, theta.comp U.subtype = c • phi.comp U.subtype) :
    Module.finrank Z5 ((forbiddenRestrictionSpace S V).map
      (U.comap V.subtype).subtype.dualMap) ≤ 1 := by
  let W := U.comap V.subtype
  let line := Submodule.span Z5
    ({W.subtype.dualMap (phi.comp V.subtype)} : Set (Module.Dual Z5 W))
  have lineDim : Module.finrank Z5 line ≤ 1 := by
    by_cases h : W.subtype.dualMap (phi.comp V.subtype) = 0
    · have lineBot : line = ⊥ := by
        change Submodule.span Z5 ({W.subtype.dualMap (phi.comp V.subtype)} : Set (Module.Dual Z5 W)) = ⊥
        rw [h,Submodule.span_zero_singleton]
      rw [lineBot,finrank_bot]
      decide
    · exact (finrank_span_singleton h).le
  refine (Submodule.finrank_mono (show (forbiddenRestrictionSpace S V).map
    W.subtype.dualMap ≤ line from ?_)).trans lineDim
  rw [forbiddenRestrictionSpace, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨f,⟨theta,hTheta,rfl⟩,rfl⟩
  obtain ⟨c,hc⟩ := proportion theta hTheta
  have eq : W.subtype.dualMap (theta.comp V.subtype) =
      c • W.subtype.dualMap (phi.comp V.subtype) := by
    apply LinearMap.ext
    intro x
    let y : U := ⟨x.val.val,x.prop⟩
    exact congrArg (fun t : U →ₗ[Z5] Z5 => t y) hc
  rw [eq]
  exact line.smul_mem c (Submodule.subset_span (by simp))

private theorem rank_six_common_subspace_conflicts_with_disjoint_merge
    (a b : S.transitionMonoid) (ha : sem a = prefixRetraction (by decide) 3)
    (hb : sem b = fourMergeTwoIntoOne) (haa : a * a = a) (hbb : b * b = b)
    (ha7 : rnk(a) = 7)
    (L : Submodule Z5 (Fin D → Z5)) (hL : Module.finrank Z5 L = 6)
    (aContains : L ≤ a.val.range) (bContains : L ≤ b.val.range)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoids : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (vanishes : L ≤ phi.ker) :
    False := by
  let word := a*b*a
  have right : word * a = word := by simp only [word,mul_assoc,haa]
  have insideA : word.val.range ≤ a.val.range := by
    change ((a*b*a).val).range ≤ _
    rw [mul_assoc]
    exact LinearMap.range_comp_le_range (b*a).val a.val
  have insideWord : L ≤ word.val.range := by
    intro x hx
    have fx := (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val haa)).mp (aContains hx)
    have gx := (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hbb)).mp (bContains hx)
    refine ⟨x,?_⟩
    change a.val (b.val (a.val x)) = x
    rw [fx,gx,fx]
  have hasMore : 7 ≤ rnk(word) := by
    by_contra! h
    have same := Submodule.eq_of_le_of_finrank_le insideWord (by omega)
    have hPoint : word.val S.initial ∈ L :=
      same.symm ▸ LinearMap.mem_range_self word.val S.initial
    exact avoids word (LinearMap.mem_ker.mp (vanishes hPoint))
  have same := Submodule.eq_of_le_of_finrank_le insideA (ha7.le.trans hasMore)
  obtain ⟨n,hn,hnA⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb
    a.val word.val same (congrArg Subtype.val right)
  have hw : word ^ n = a := Subtype.ext hnA
  have idem : IsIdempotentElem (sem word) := by
    change sem word * sem word = sem word
    simp only [word,map_mul,ha,hb]
    funext i
    fin_cases i <;> decide
  have hsem := congrArg sem hw
  rw [map_pow,idem.pow_eq hn.ne'] at hsem
  have hbad := congrFun hsem (2 : Fin 9)
  simp only [word,map_mul,ha,hb] at hbad
  exact (by decide : (1 : Fin 9) ≠ 2) hbad

set_option maxHeartbeats 1800000 in
/-- In an actual rank-nine four-colour prefix, forbidden restrictions span
at most a plane. The three-dimensional branch would fix a common six-space
inside two disjoint rank-seven erasures. -/
theorem historical_rank_nine_forbidden_restriction_finrank_le_two
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p * p = p) (hp9 : rnk(p) = 9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,haa,pa,_,ha7⟩ :=
    historical_nested_rank_seven_prefix_in_rank_nine_corner S hgen p hp hpp hp9
  obtain ⟨b,r,hb,hbb,pb,_,hb7,onto⟩ :=
    historical_rank_seven_disjoint_merge_with_surjective_transfer S hgen p a hp hpp ha ha7
  let V := p.val.range
  let F := forbiddenRestrictionSpace S V
  let W := a.val.range.comap V.subtype
  let X := b.val.range.comap V.subtype
  let N := F.dualCoannihilator
  have hF : 3 ≤ Module.finrank Z5 F := by
    change 2 < Module.finrank Z5 F at h
    exact h
  have inside (t : S.transitionMonoid) (ht : p * t = t) : t.val.range ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨t.val x,congrArg (fun op : S.transitionMonoid => op.val x) ht⟩
  have hW : Module.finrank Z5 W = 7 :=
    (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (inside a pa))).trans ha7
  have hX : Module.finrank Z5 X = 7 :=
    (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (inside b pb))).trans hb7
  have restrictW : Module.finrank Z5 (F.map W.subtype.dualMap) ≤ 1 :=
    rank_of_forbidden_restriction_le_one S V a.val.range phi fun theta hTheta =>
      historical_rank_seven_forbidden_covectors_restrict_proportionally S hgen a ha haa ha7 phi theta avoidPhi hTheta
  have restrictX : Module.finrank Z5 (F.map X.subtype.dualMap) ≤ 1 :=
    rank_of_forbidden_restriction_le_one S V b.val.range phi fun theta hTheta =>
      historical_forbidden_covectors_restrict_proportionally_after_transfer S hgen a b (b*r) ha haa ha7 onto
        phi theta avoidPhi hTheta
  have left := dual_common_kernel_inside_rank_seven_image F W hp9 hW restrictW hF
  have right := dual_common_kernel_inside_rank_seven_image F X hp9 hX restrictX hF
  let L := N.map V.subtype
  have L6 : Module.finrank Z5 L = 6 := by
    change Module.finrank Z5 (N.map V.subtype) = 6
    rw [Submodule.finrank_map_subtype_eq]
    exact left.1
  have Lleft : L ≤ a.val.range := by
    rintro _ ⟨x,hx,rfl⟩
    exact left.2 hx
  have Lright : L ≤ b.val.range := by
    rintro _ ⟨x,hx,rfl⟩
    exact right.2 hx
  have vanishes : L ≤ phi.ker := by
    rintro _ ⟨x,hx,rfl⟩
    have hf : phi.comp V.subtype ∈ F :=
      Submodule.subset_span ⟨phi,avoidPhi,rfl⟩
    exact LinearMap.mem_ker.mpr ((Submodule.mem_dualCoannihilator x).mp hx _ hf)
  exact rank_six_common_subspace_conflicts_with_disjoint_merge S a b ha hb haa hbb ha7 L L6 Lleft Lright
    phi avoidPhi vanishes
end Actual

end Fugue
