import Fugue.Theorem.HistoricalFourForbiddenIncidence

namespace Fugue

private def rotateFiveSources : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem rotateFiveSources_power_transitive :
    ∀ i j : Fin 5, ∃ t : Fin 5, (rotateFiveSources ^ (24 * t.val)) i = j := by
  decide

/-- Moving the five sources around a cycle and permuting at most four
lines yields all five sources on any occupied seed line. The 24th
power fixes every line and retains the five-cycle. -/
theorem five_source_incidence_all_of_at_most_four_lines
    {X : Type*} [Fintype X] (small : Fintype.card X ≤ 4)
    (step : Equiv.Perm X) (relation : X → Fin 5 → Prop)
    (covariant : ∀ x i, relation x i → relation (step x) (rotateFiveSources i))
    (x : X) (i : Fin 5) (start : relation x i) : ∀ j, relation x j := by
  classical
  have period : step ^ 24 = 1 := by
    obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial small
    have hperiod : step ^ (Fintype.card X).factorial = 1 := by
      rw [← Fintype.card_perm]
      exact pow_card_eq_one (x := step)
    rw [show 24 = (Fintype.card X).factorial * c from hc, pow_mul, hperiod, one_pow]
  have moves (k : ℕ) : relation ((step ^ k) x) ((rotateFiveSources ^ k) i) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [pow_succ',pow_succ']
      exact covariant _ _ ih
  intro j
  obtain ⟨t,ht⟩ := rotateFiveSources_power_transitive i j
  have result := moves (24 * t.val)
  rw [ht,pow_mul,period,one_pow] at result
  exact result

/-- If a subspace is two dimensions short of a corner and sees at most one
forbidden direction, a three-dimensional forbidden span forces the entire
common kernel into that subspace. -/
theorem dual_common_kernel_inside_codimension_two_image
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Submodule K (Module.Dual K V)) (W : Submodule K V) (r : ℕ)
    (hV : Module.finrank K V = r+3) (hW : Module.finrank K W = r+1)
    (hRestriction : Module.finrank K (F.map W.subtype.dualMap) ≤ 1)
    (hF : 3 ≤ Module.finrank K F) :
    Module.finrank K F.dualCoannihilator = r ∧ F.dualCoannihilator ≤ W := by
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

local notation "Z5" => ZMod 5

/-- Weights live in a zero-sum-free set if every nonempty subset has nonzero sum. -/
def HistoricalZeroSumFreeWeights {n : ℕ} (w : Fin n → Z5) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, w i ≠ 0

instance {n : ℕ} (w : Fin n → Z5) : Decidable (HistoricalZeroSumFreeWeights w) := by
  unfold HistoricalZeroSumFreeWeights
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The four nonzero constant tuples are the only legal four-weight tuples. -/
theorem historical_four_zero_sum_free_weight_count :
    Fintype.card {w : Fin 4 → Z5 // HistoricalZeroSumFreeWeights w} = 4 := by decide

section Actual


local instance higherCornerPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

set_option maxHeartbeats 950000 in
/-- An available lower prefix lift can be placed in any containing
upper corner without increasing its rank. The restriction is two-sided. -/
theorem historical_nested_prefix_no_rank_increase
    (m k : ℕ) (mk : m ≤ k) (p q : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) k) (hq : sem q = prefixRetraction (by decide) m)
    (hpp : p*p=p) :
    ∃ a : S.transitionMonoid, sem a = prefixRetraction (by decide) m ∧
      a*a=a ∧ p*a=a ∧ a*p=a ∧ rnk(a) ≤ rnk(q) := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let w := p*q*p
  have hsem : sem w = prefixRetraction (by decide) m := by
    change sem (p*q*p) = _
    rw [map_mul,map_mul,hp,hq,(prefixRetraction_absorb (by decide : 0 < 9) mk).2,
      (prefixRetraction_absorb (by decide : 0 < 9) mk).1]
  have hleft : p*w=w := by simp only [w,← mul_assoc,hpp]
  have idem : sem w * sem w = sem w := by rw [hsem]; exact prefixRetraction_idempotent _ _
  obtain ⟨z,hz,hzz,ranged⟩ := finite_linear_idempotent_below_lift
    (MonoidHom.mrange (FreeMonoid.lift S.step)) sem w idem
  have into : w.val.range ≤ p.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨w.val x,congrArg (fun t : S.transitionMonoid => t.val x) hleft⟩
  have hzL : p*z=z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp
      (into (ranged (LinearMap.mem_range_self z.val x)))
  let a := z*p
  have ha : sem a = prefixRetraction (by decide) m := by
    change sem (z*p) = _
    rw [map_mul,hz,hsem,hp,(prefixRetraction_absorb (by decide : 0 < 9) mk).1]
  have haa : a*a=a := by
    change (z*p)*(z*p) = z*p
    rw [← mul_assoc,mul_assoc z p z,hzL,hzz]
  have haL : p*a=a := by change p*(z*p)=z*p; rw [← mul_assoc,hzL]
  have haR : a*p=a := by change z*p*p=z*p; rw [mul_assoc,hpp]
  have rankSandwich : rnk(w) ≤ rnk(q) := by
    apply ((Submodule.finrank_mono (LinearMap.range_comp_le_range p.val ((p*q).val)))).trans
    exact Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right q.val p.val)
      (Module.rank_lt_aleph0 _ _)
  have lowA : rnk(a) ≤ rnk(q) :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range p.val z.val)).trans
      ((Submodule.finrank_mono ranged).trans rankSandwich)
  exact ⟨a,ha,haa,haL,haR,lowA⟩

/-- A nineteen-coordinate candidate's four-label rank-nine prefix can be
nested in any five-label corner, in particular a minimal one of rank eleven. -/
theorem historical_nested_rank_nine_prefix_in_five_corner
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) :
    ∃ a : S.transitionMonoid, sem a = prefixRetraction (by decide) 4 ∧
      a*a=a ∧ p*a=a ∧ a*p=a ∧ rnk(a)=9 := by
  obtain ⟨q,hq,_,hq9⟩ := exact_transformation_five_nine_rank_nine_prefix_four hgen hD S
  obtain ⟨a,ha,haa,pa,ap,upper⟩ :=
    historical_nested_prefix_no_rank_increase S 4 5 (by decide) p q hp hq hpp
  let labels : Fin 4 ↪ Fin 9 := Fin.castLEEmb (by decide)
  have present (i : Fin 4) : labels i ∈ Set.range (sem a) := by
    refine ⟨labels i,?_⟩
    rw [ha]
    exact ite_eq_left i.isLt
  have low := exact_transformation_five_nine_four_output_rank_floor S hgen a labels present
  exact ⟨a,ha,haa,pa,ap,Nat.le_antisymm (upper.trans hq9.le) low⟩

private abbrev upperPrefixLabel {j : ℕ} (bounded : j ≤ 4) : Fin (j+5) ↪ Fin 9 :=
  Fin.castLEEmb (by omega)

private def upperPrefixRead (j : ℕ) (x : Fin 9) : Fin (j+5) :=
  if h : x.val < j+5 then ⟨x.val,h⟩ else 0

private theorem upper_read_label {j : ℕ} (bounded : j ≤ 4) (x : Fin (j+5)) :
    upperPrefixRead j (upperPrefixLabel bounded x) = x := by
  change (if h : x.val < j+5 then (⟨x.val,h⟩ : Fin (j+5)) else 0) = x
  rw [dite_eq_left x.isLt]

/-- Extend a permutation of the retained labels to the semantic corner. -/
def upperCornerPermutationMeaning {j : ℕ} (bounded : j ≤ 4)
    (g : Equiv.Perm (Fin (j+5))) : Function.End (Fin 9) :=
  fun x => upperPrefixLabel bounded (g (upperPrefixRead j x))

private theorem upper_corner_permutation_one {j : ℕ} (bounded : j ≤ 4) :
    upperCornerPermutationMeaning bounded 1 = prefixRetraction (by decide : 0 < 9) (j+5) := by
  funext x
  change upperPrefixLabel bounded (upperPrefixRead j x) = _
  unfold upperPrefixRead prefixRetraction
  by_cases inside : x.val < j+5
  · rw [dite_eq_left inside,ite_eq_left inside]
    rfl
  · rw [dite_eq_right inside,ite_eq_right inside]
    rfl

private theorem upper_corner_permutation_mul {j : ℕ} (bounded : j ≤ 4)
    (g h : Equiv.Perm (Fin (j+5))) :
    upperCornerPermutationMeaning bounded g * upperCornerPermutationMeaning bounded h =
      upperCornerPermutationMeaning bounded (g*h) := by
  funext x
  change upperPrefixLabel bounded
    (g (upperPrefixRead j (upperPrefixLabel bounded (h (upperPrefixRead j x))))) =
    upperPrefixLabel bounded (g (h (upperPrefixRead j x)))
  rw [upper_read_label]

set_option maxHeartbeats 1300000 in
/-- At a tight prefix of size five through nine, every semantic permutation
has mutually inverse actual lifts in that corner. -/
theorem historical_tight_upper_prefix_permutation_unit
    (hgen : Function.Surjective interpret) (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (j+5))
    (hpp : p*p=p) (rank : rnk(p)=11+2*j) (g : Equiv.Perm (Fin (j+5))) :
    ∃ u v : S.transitionMonoid,
      sem u = upperCornerPermutationMeaning bounded g ∧
      sem v = upperCornerPermutationMeaning bounded g⁻¹ ∧
      p*u=u ∧ u*p=u ∧ p*v=v ∧ v*p=v ∧ u*v=p ∧ v*u=p := by
  obtain ⟨raw,hraw⟩ := S.transitionMeaning_surjective hgen Function.injective_id (upperCornerPermutationMeaning bounded g)
  let u := p*raw*p
  have hu : sem u = upperCornerPermutationMeaning bounded g := by
    change sem (p*raw*p) = _
    rw [map_mul,map_mul,hraw,hp,← upper_corner_permutation_one bounded,
      upper_corner_permutation_mul,one_mul,upper_corner_permutation_mul,mul_one]
  have pu : p*u=u := by simp only [u,← mul_assoc,hpp]
  have up : u*p=u := by simp only [u,mul_assoc,hpp]
  have present (i : Fin (j+5)) : upperPrefixLabel bounded i ∈ Set.range (sem u) := by
    refine ⟨upperPrefixLabel bounded (g.symm i),?_⟩
    rw [hu]
    change upperPrefixLabel bounded (g (upperPrefixRead j (upperPrefixLabel bounded (g.symm i)))) =
      upperPrefixLabel bounded i
    rw [upper_read_label,Equiv.apply_symm_apply]
  have low := exact_transformation_five_nine_history_rank_profile_nineteen hgen S j bounded u
    (upperPrefixLabel bounded) present
  have inside : u.val.range ≤ p.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨u.val x,congrArg (fun t : S.transitionMonoid => t.val x) pu⟩
  have rangeEq := Submodule.eq_of_le_of_finrank_le inside (rank.le.trans low)
  obtain ⟨n,hn,hpow⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb p.val u.val
    rangeEq (congrArg Subtype.val up)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have huPow : u ^ (k+1) = p := Subtype.ext hpow
  let v := u^k*p
  have vp : v*p=v := by simp only [v,mul_assoc,hpp]
  have uv : u*v=p := by change u*(u^k*p)=p; rw [← mul_assoc,← pow_succ',huPow,hpp]
  have vu : v*u=p := by change u^k*p*u=p; rw [mul_assoc,pu,← pow_succ,huPow]
  have pv : p*v=v := by rw [← vu,mul_assoc,uv,vp]
  have hv : sem v = upperCornerPermutationMeaning bounded g⁻¹ := by
    have keep : sem v * sem p = sem v := by rw [← map_mul,vp]
    have invert : upperCornerPermutationMeaning bounded g * upperCornerPermutationMeaning bounded g⁻¹ =
      sem p := by rw [upper_corner_permutation_mul,mul_inv_cancel,upper_corner_permutation_one,hp]
    calc
      sem v = sem v * sem p := keep.symm
      _ = sem v * (upperCornerPermutationMeaning bounded g * upperCornerPermutationMeaning bounded g⁻¹) := by rw [invert]
      _ = sem p * upperCornerPermutationMeaning bounded g⁻¹ := by rw [← mul_assoc,← hu,← map_mul,vu]
      _ = upperCornerPermutationMeaning bounded g⁻¹ := by
        rw [hp,← upper_corner_permutation_one bounded,upper_corner_permutation_mul,one_mul]
  exact ⟨u,v,hu,hv,pu,up,pv,vp,uv,vu⟩

set_option maxHeartbeats 900000 in
private theorem nested_forbidden_restriction_finrank_le
    (V U : Submodule Z5 (Fin D → Z5)) (inside : U ≤ V) :
    Module.finrank Z5 ((forbiddenRestrictionSpace S V).map
      (U.comap V.subtype).subtype.dualMap) ≤ Module.finrank Z5 (forbiddenRestrictionSpace S U) := by
  let W := U.comap V.subtype
  let e : W ≃ₗ[Z5] U := Submodule.comapSubtypeEquivOfLe inside
  let F := forbiddenRestrictionSpace S V
  let G := forbiddenRestrictionSpace S U
  let upper := G.map e.toLinearMap.dualMap
  have contained : F.map W.subtype.dualMap ≤ upper := by
    change (forbiddenRestrictionSpace S V).map W.subtype.dualMap ≤ _
    rw [forbiddenRestrictionSpace,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨theta,hTheta,rfl⟩,rfl⟩
    have member : theta.comp U.subtype ∈ G := Submodule.subset_span ⟨theta,hTheta,rfl⟩
    have shape : W.subtype.dualMap (theta.comp V.subtype) =
        e.toLinearMap.dualMap (theta.comp U.subtype) := by
      apply LinearMap.ext
      intro x
      rfl
    rw [shape]
    exact Submodule.mem_map_of_mem member
  exact (Submodule.finrank_mono contained).trans (Submodule.finrank_map_le _ _)

set_option maxHeartbeats 1000000 in
private theorem codimension_one_kernel_escape_conflicts
    (a b : S.transitionMonoid) (haa : a*a=a) (hbb : b*b=b)
    (r : ℕ) (rankA : rnk(a)=r+1)
    (L : Submodule Z5 (Fin D → Z5)) (rankL : Module.finrank Z5 L = r)
    (aContains : L ≤ a.val.range) (bContains : L ≤ b.val.range)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoids : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (vanishes : L ≤ phi.ker)
    (idem : IsIdempotentElem (sem (a*b*a))) (different : sem (a*b*a) ≠ sem a) :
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
  have hasMore : r+1 ≤ rnk(word) := by
    by_contra! small
    have same := Submodule.eq_of_le_of_finrank_le insideWord (by omega)
    have point : word.val S.initial ∈ L := same.symm ▸ LinearMap.mem_range_self word.val S.initial
    exact avoids word (LinearMap.mem_ker.mp (vanishes point))
  have same := Submodule.eq_of_le_of_finrank_le insideA (rankA.le.trans hasMore)
  obtain ⟨n,hn,hnA⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb
    a.val word.val same (congrArg Subtype.val right)
  have hw : word ^ n = a := Subtype.ext hnA
  have hsem := congrArg sem hw
  rw [map_pow,idem.pow_eq hn.ne'] at hsem
  exact different hsem

set_option maxHeartbeats 1700000 in
/-- A lower corner with proportional restrictions and a genuine disjoint
merge made by conjugation force at most two forbidden directions in the
larger corner. This step uses the same representation at both ranks. -/
theorem historical_upper_forbidden_finrank_le_two_of_disjoint_conjugate
    (p a u v : S.transitionMonoid) (r : ℕ) (hpp : p*p=p)
    (rankP : rnk(p)=r+3) (rankA : rnk(a)=r+1)
    (haa : a*a=a) (pa : p*a=a) (ap : a*p=a)
    (pu : p*u=u) (pv : p*v=v) (vp : v*p=v) (uv : u*v=p) (vu : v*u=p)
    (lower : Module.finrank Z5 (forbiddenRestrictionSpace S a.val.range) ≤ 1)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (idem : IsIdempotentElem (sem (a*(u*a*v)*a))) (different : sem (a*(u*a*v)*a) ≠ sem a) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 2 := by
  by_contra! tooMany
  let V := p.val.range
  let F := forbiddenRestrictionSpace S V
  let W := a.val.range.comap V.subtype
  let N := actualForbiddenCommonKernel S p
  have inV : a.val.range ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.val x,congrArg (fun t : S.transitionMonoid => t.val x) pa⟩
  have wRank : Module.finrank Z5 W = r+1 :=
    (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inV)).trans rankA
  have restrict : Module.finrank Z5 (F.map W.subtype.dualMap) ≤ 1 :=
    (nested_forbidden_restriction_finrank_le S V a.val.range inV).trans lower
  have hgt : 3 ≤ Module.finrank Z5 F := by
    change 2 < Module.finrank Z5 F at tooMany
    omega
  obtain ⟨nRank,subset⟩ := dual_common_kernel_inside_codimension_two_image F W r rankP wRank restrict hgt
  let L := N.map V.subtype
  have rankL : Module.finrank Z5 L = r := by
    change Module.finrank Z5 (N.map V.subtype) = r
    rw [Submodule.finrank_map_subtype_eq]
    exact nRank
  have inA : L ≤ a.val.range := by
    rintro _ ⟨x,hx,rfl⟩
    exact subset hx
  let b := u*a*v
  obtain ⟨bb,_,_,_⟩ := historical_corner_conjugation_preserves S p a u v haa pa ap pu vp vu
  have inB : L ≤ b.val.range := by
    rintro _ ⟨x,hx,rfl⟩
    let y := actualCornerImageAction S p v pv x
    have yn : y ∈ N := actual_corner_action_preserves_forbidden_common_kernel S p v pv hx
    have ax : a.val (v.val x.val) = v.val x.val :=
      (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val haa)).mp (subset yn)
    have prod := congrArg (fun t : S.transitionMonoid => t.val x.val) uv
    change u.val (v.val x.val) = p.val x.val at prod
    have px := (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp x.prop
    refine ⟨x.val,?_⟩
    change u.val (a.val (v.val x.val)) = x.val
    rw [ax,prod,px]
  have vanishes : L ≤ phi.ker := by
    rintro _ ⟨x,hx,rfl⟩
    have hf : phi.comp V.subtype ∈ F := Submodule.subset_span ⟨phi,avoidPhi,rfl⟩
    exact LinearMap.mem_ker.mpr ((Submodule.mem_dualCoannihilator x).mp hx _ hf)
  exact codimension_one_kernel_escape_conflicts S a b haa bb r rankA L rankL inA inB
    phi avoidPhi vanishes idem different
set_option maxHeartbeats 1200000 in
/-- In a nineteen-coordinate candidate, a rank-eleven five-label prefix
has at most two independent forbidden directions. Its actual disjoint
erasures contain the rank-nine corner and its conjugate. -/
theorem historical_rank_eleven_forbidden_restriction_finrank_le_two
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 2 := by
  obtain ⟨a,ha,haa,pa,ap,ha9⟩ := historical_nested_rank_nine_prefix_in_five_corner S hgen hD p hp hpp
  have lower := historical_rank_nine_forbidden_restriction_finrank_le_one S hgen a ha haa ha9 phi avoidPhi
  let bounded : (0 : ℕ) ≤ 4 := by decide
  let g : Equiv.Perm (Fin (0+5)) := Equiv.swap 4 3 * Equiv.swap 0 1
  obtain ⟨u,v,hu,hv,pu,_,pv,vp,uv,vu⟩ :=
    historical_tight_upper_prefix_permutation_unit S hgen 0 bounded p hp hpp hp11 g
  let meaning := prefixRetraction (by decide : 0 < 9) 4 *
    (upperCornerPermutationMeaning bounded g * prefixRetraction (by decide) 4 *
      upperCornerPermutationMeaning bounded g⁻¹) * prefixRetraction (by decide) 4
  have hMeaning : sem (a*(u*a*v)*a) = meaning := by
    simp only [meaning,map_mul,ha,hu,hv]
  have idem : IsIdempotentElem (sem (a*(u*a*v)*a)) := by
    rw [hMeaning]
    change meaning*meaning=meaning
    funext i
    fin_cases i <;> decide
  have different : sem (a*(u*a*v)*a) ≠ sem a := by
    rw [hMeaning,ha]
    intro equal
    have atThree := congrFun equal (3 : Fin 9)
    exact (by decide : (1 : Fin 9) ≠ 3) atThree
  exact historical_upper_forbidden_finrank_le_two_of_disjoint_conjugate S p a u v 8 hpp
    hp11 ha9 haa pa ap pu pv vp uv vu lower phi avoidPhi idem different
set_option maxHeartbeats 1400000 in
/-- A nested image with at most one forbidden direction projects onto a
genuinely occupied projective line of its enclosing corner's quotient. -/
theorem actual_nested_proportional_image_projects_to_allowed_line
    (p a : S.transitionMonoid) (left : p*a=a)
    (hG : Module.finrank Z5 (forbiddenRestrictionSpace S a.val.range) ≤ 1)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    ∃ (contained : a.val.range ≤ p.val.range)
      (l : Projectivization Z5 (ActualForbiddenQuotient S p)),
      actualAllowedLine S p l ∧
      ((actualForbiddenCommonKernel S p).mkQ.comp (Submodule.inclusion contained)).range =
        l.submodule := by
  let V := p.val.range
  let W := a.val.range
  let G := forbiddenRestrictionSpace S W
  let F := forbiddenRestrictionSpace S V
  let N := actualForbiddenCommonKernel S p
  have contained : W ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.val x,congrArg (fun t : S.transitionMonoid => t.val x) left⟩
  let i := Submodule.inclusion contained
  let P := N.mkQ.comp i
  let anchor : W := ⟨a.val S.initial, LinearMap.mem_range_self a.val _⟩
  let f : Module.Dual Z5 W := phi.comp W.subtype
  have hf : f ≠ 0 := by
    intro h
    exact avoidPhi a (congrArg (fun t : Module.Dual Z5 W => t anchor) h)
  have fG : f ∈ G := Submodule.subset_span ⟨phi,avoidPhi,rfl⟩
  have same : Submodule.span Z5 {f} = G := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr fG))
    (by rw [finrank_span_singleton hf]; exact hG)
  have vanishes (x : W) (hx : phi x.val = 0) : P x = 0 := by
    change N.mkQ (i x) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    apply (Submodule.mem_dualCoannihilator (i x)).mpr
    change ∀ t ∈ F, t (i x) = 0
    have generators : F ≤ (Module.Dual.eval Z5 V (i x)).ker := by
      change forbiddenRestrictionSpace S V ≤ _
      rw [forbiddenRestrictionSpace]
      apply Submodule.span_le.mpr
      rintro _ ⟨psi,avoidPsi,rfl⟩
      have mem : psi.comp W.subtype ∈ G := Submodule.subset_span ⟨psi,avoidPsi,rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (same.symm ▸ mem)
      have h := congrArg (fun t : Module.Dual Z5 W => t x) hc
      change c * phi x.val = psi x.val at h
      rw [hx,mul_zero] at h
      exact LinearMap.mem_ker.mpr h.symm
    intro t ht
    exact LinearMap.mem_ker.mp (generators ht)
  have anchorNZ : P anchor ≠ 0 := by
    intro h
    change N.mkQ (i anchor) = 0 at h
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at h
    have mem : phi.comp V.subtype ∈ F := Submodule.subset_span ⟨phi,avoidPhi,rfl⟩
    exact avoidPhi a ((Submodule.mem_dualCoannihilator (i anchor)).mp h _ mem)
  let l := Projectivization.mk Z5 (P anchor) anchorNZ
  have allowed : actualAllowedLine S p l := by
    refine ⟨⟨i anchor,⟨a,rfl⟩⟩,?_⟩
    change P anchor ∈ l.submodule
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  refine ⟨contained,l,allowed,?_⟩
  change P.range = l.submodule
  rw [Projectivization.submodule_mk]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    let k := (phi x.val) * (phi anchor.val)⁻¹
    have anchorPhi : phi anchor.val ≠ 0 := avoidPhi a
    have eq : phi (x - k • anchor).val = 0 := by
      change phi (x.val - k • anchor.val) = 0
      rw [map_sub,map_smul,smul_eq_mul]
      dsimp [k]
      rw [mul_assoc,inv_mul_cancel₀ anchorPhi,mul_one,sub_self]
    have rest := vanishes (x - k • anchor) eq
    rw [map_sub,map_smul] at rest
    rw [sub_eq_zero.mp rest]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_range_self P anchor))

/-- The actual nested rank-nine prefix supplies the first occupied deletion
line in every actual five-label corner of a nineteen-coordinate candidate. -/
theorem historical_five_corner_nested_rank_nine_allowed_line
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    ∃ (a : S.transitionMonoid), sem a = prefixRetraction (by decide) 4 ∧
      a*a=a ∧ p*a=a ∧ a*p=a ∧ rnk(a)=9 ∧
      ∃ (contained : a.val.range ≤ p.val.range)
        (l : Projectivization Z5 (ActualForbiddenQuotient S p)),
        actualAllowedLine S p l ∧
        ((actualForbiddenCommonKernel S p).mkQ.comp (Submodule.inclusion contained)).range =
          l.submodule := by
  obtain ⟨a,ha,haa,pa,ap,ha9⟩ := historical_nested_rank_nine_prefix_in_five_corner S hgen hD p hp hpp
  have lower := historical_rank_nine_forbidden_restriction_finrank_le_one S hgen a ha haa ha9 phi avoidPhi
  exact ⟨a,ha,haa,pa,ap,ha9,actual_nested_proportional_image_projects_to_allowed_line S p a pa lower phi avoidPhi⟩

/-- The first four images permute the four labels, and the final five
are unrestricted. This gives a compact, injectively indexed surjective family. -/
private abbrev FourOutputSample := Equiv.Perm (Fin 4) × (Fin 5 → Fin 4)

private def fourOutputSampleMeaning (f : FourOutputSample) : Function.End (Fin 9) :=
  historicalPrefixLabel (by decide : 4 ≤ 9) ∘ Fin.append f.1 f.2

private theorem fourOutputSampleMeaning_injective : Function.Injective fourOutputSampleMeaning := by
  intro f g h
  have point (i : Fin 9) :
      Fin.append (m := 4) (n := 5) f.1 f.2 i =
        Fin.append (m := 4) (n := 5) g.1 g.2 i :=
    (Fin.castLE_injective (by decide : 4 ≤ 9)) (congrFun h i)
  apply Prod.ext
  · apply Equiv.ext
    intro i
    simpa only [Fin.append_left] using point (i.castAdd 5)
  · funext i
    simpa only [Fin.append_right] using point (Fin.natAdd 4 i)

set_option maxHeartbeats 1200000 in
/-- A rank-nine four-label prefix cannot place every full-label meaning
in four legal fibers of a surjective four-weight projection. -/
theorem actual_rank_nine_four_label_four_weight_capacity_conflict
    (hgen : Function.Surjective interpret) (a : S.transitionMonoid)
    (ma : sem a = prefixRetraction (by decide) 4) (ha9 : rnk(a) = 9)
    (allowed : (Fin 4 → Z5) → Prop) [DecidablePred allowed]
    (legalTupleCount : Fintype.card {w : Fin 4 → Z5 // allowed w} ≤ 4)
    (weight : a.val.range →ₗ[Z5] (Fin 4 → Z5)) (onto : Function.Surjective weight)
    (legal : ∀ x : S.reachableIn a.val.range,
      (∀ j : Fin 4, historicalPrefixLabel (by decide : 4 ≤ 9) j ∈
        Set.range (S.reachedMeaning Function.injective_id x)) → allowed (weight x.val)) :
    False := by
  classical
  let label := historicalPrefixLabel (by decide : 4 ≤ 9)
  have source (f : FourOutputSample) : ∃ x : S.reachableIn a.val.range,
      S.reachedMeaning Function.injective_id x = fourOutputSampleMeaning f := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    change sem a (label (Fin.append (m := 4) (n := 5) f.1 f.2 i)) = _
    rw [ma]
    exact ite_eq_left (Fin.append (m := 4) (n := 5) f.1 f.2 i).isLt
  let encode (f : FourOutputSample) := (source f).choose.val
  have injective : Function.Injective encode := by
    intro f g h
    have points : (source f).choose = (source g).choose := Subtype.ext h
    exact fourOutputSampleMeaning_injective ((source f).choose_spec.symm.trans
      ((congrArg (S.reachedMeaning Function.injective_id) points).trans (source g).choose_spec))
  have qualifies (f : FourOutputSample) : allowed (weight (encode f)) := by
    apply legal (source f).choose
    intro j
    refine ⟨(f.1.symm j).castAdd 5,?_⟩
    rw [(source f).choose_spec]
    change label (Fin.append (m := 4) (n := 5) f.1 f.2 ((f.1.symm j).castAdd 5)) = label j
    rw [Fin.append_left,Equiv.apply_symm_apply]
  have cap := card_le_of_injective_prefix_weights allowed weight onto encode injective qualifies
  rw [ZMod.card,ha9] at cap
  have samples : Fintype.card FourOutputSample = 24576 := by
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    decide
  have short : 24576 ≤ 12500 := by
    rw [samples] at cap
    exact cap.trans (Nat.mul_le_mul_right (5 ^ (9 - 4)) legalTupleCount)
  exact (by decide : ¬ 24576 ≤ 12500) short

/-- Delete one retained label by transferring it to another retained label. -/
def upperCornerSourceMerge {j : ℕ} (bounded : j ≤ 4)
    (source target : Fin (j+5)) : Function.End (Fin 9) :=
  fun x => upperPrefixLabel bounded (if upperPrefixRead j x = source then target else upperPrefixRead j x)

private theorem upper_corner_source_merge_same_source {j : ℕ} (bounded : j ≤ 4)
    (i a b : Fin (j+5)) (different : b ≠ i) :
    upperCornerSourceMerge bounded i a * upperCornerSourceMerge bounded i b =
      upperCornerSourceMerge bounded i b := by
  funext x
  let out := if upperPrefixRead j x = i then b else upperPrefixRead j x
  change upperPrefixLabel bounded (if upperPrefixRead j (upperPrefixLabel bounded out) = i
    then a else upperPrefixRead j (upperPrefixLabel bounded out)) = upperPrefixLabel bounded out
  rw [upper_read_label]
  have away : out ≠ i := by
    dsimp [out]
    split <;> assumption
  rw [ite_eq_right away]

private theorem upper_corner_source_merge_mul_prefix {j : ℕ} (bounded : j ≤ 4)
    (i a : Fin (j+5)) :
    upperCornerSourceMerge bounded i a * prefixRetraction (by decide : 0 < 9) (j+5) =
      upperCornerSourceMerge bounded i a := by
  rw [← upper_corner_permutation_one bounded]
  funext x
  change upperCornerSourceMerge bounded i a (upperPrefixLabel bounded (upperPrefixRead j x)) =
    upperCornerSourceMerge bounded i a x
  simp only [upperCornerSourceMerge,upper_read_label]

private theorem upper_corner_source_merge_conjugate {j : ℕ} (bounded : j ≤ 4)
    (g : Equiv.Perm (Fin (j+5))) (i a : Fin (j+5)) :
    upperCornerPermutationMeaning bounded g * upperCornerSourceMerge bounded i a *
      upperCornerPermutationMeaning bounded g⁻¹ = upperCornerSourceMerge bounded (g i) (g a) := by
  funext x
  change upperPrefixLabel bounded
      (g (upperPrefixRead j (upperPrefixLabel bounded
        (if upperPrefixRead j (upperPrefixLabel bounded (g.symm (upperPrefixRead j x))) = i
         then a else upperPrefixRead j (upperPrefixLabel bounded (g.symm (upperPrefixRead j x))))))) =
    upperPrefixLabel bounded (if upperPrefixRead j x = g i then g a else upperPrefixRead j x)
  rw [upper_read_label,upper_read_label]
  by_cases h : g.symm (upperPrefixRead j x) = i
  · have h' := congrArg g h
    rw [Equiv.apply_symm_apply] at h'
    rw [ite_eq_left h,ite_eq_left h']
  · have h' : upperPrefixRead j x ≠ g i := fun eq => h (by rw [eq,Equiv.symm_apply_apply])
    rw [ite_eq_right h,ite_eq_right h',Equiv.apply_symm_apply]

private abbrev fivePrefixBound : (0 : ℕ) ≤ 4 := by decide

/-- A rank-nine actual deletion whose full image projects into a specified
line of the five-label corner's forbidden quotient. -/
structure ActualFiveLineMerge (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5) where
  word : S.transitionMonoid
  different : j ≠ i
  meaning : sem word = upperCornerSourceMerge fivePrefixBound i j
  idempotent : word * word = word
  left : p * word = word
  right : word * p = word
  rank : rnk(word) = 9
  projects : ∀ x : p.val.range, x.val ∈ word.val.range →
    (actualForbiddenCommonKernel S p).mkQ x ∈ l.submodule

private theorem five_projective_submodule_of_injective_linear_map
    {V : Type*} [AddCommGroup V] [Module Z5 V]
    (f : Module.End Z5 V) (inj : Function.Injective f) (l : Projectivization Z5 V) :
    (Projectivization.map f inj l).submodule = l.submodule.map f := by
  induction l using Projectivization.ind with
  | h q hn =>
    rw [Projectivization.map_mk,Projectivization.submodule_mk,
      Projectivization.submodule_mk,Submodule.map_span,Set.image_singleton]

/-- Conjugation by the actual inverse units transports the whole deletion
image and its two semantic labels. -/
def actual_five_line_merge_conjugate
    (p u v : S.transitionMonoid) (g : Equiv.Perm (Fin 5))
    (hu : sem u = upperCornerPermutationMeaning fivePrefixBound g)
    (hv : sem v = upperCornerPermutationMeaning fivePrefixBound g⁻¹)
    (pu : p*u=u) (vp : v*p=v) (vu : v*u=p)
    (inj : Function.Injective (actualForbiddenQuotientAction S p u pu))
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 5) (a : ActualFiveLineMerge S p l i j) :
    ActualFiveLineMerge S p (Projectivization.map (actualForbiddenQuotientAction S p u pu) inj l)
      (g i) (g j) := by
  let b := u*a.word*v
  obtain ⟨hbb,hbL,hbR,rankEq⟩ :=
    historical_corner_conjugation_preserves S p a.word u v a.idempotent a.left a.right pu vp vu
  have means : sem b = upperCornerSourceMerge fivePrefixBound (g i) (g j) := by
    change sem (u*a.word*v) = _
    rw [map_mul,map_mul,hu,hv,a.meaning]
    exact upper_corner_source_merge_conjugate fivePrefixBound g i j
  refine ⟨b,g.injective.ne a.different,means,hbb,hbL,hbR,rankEq.trans a.rank,?_⟩
  intro x hx
  obtain ⟨w,hw⟩ := hx
  let y : p.val.range := ⟨a.word.val (v.val w),⟨a.word.val (v.val w),
    congrArg (fun t : S.transitionMonoid => t.val (v.val w)) a.left⟩⟩
  have mapped : actualCornerImageAction S p u pu y = x := Subtype.ext hw
  rw [five_projective_submodule_of_injective_linear_map,← mapped,
    ← actualForbiddenQuotientAction_commutes]
  exact Submodule.mem_map_of_mem (a.projects y (LinearMap.mem_range_self a.word.val (v.val w)))

set_option maxHeartbeats 1200000 in
/-- One rank-nine deletion on a line supports the same source with every
distinct target while keeping the full linear image. -/
theorem actual_five_line_change_target_same_image
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j k : Fin 5)
    (different : k ≠ i) (a : ActualFiveLineMerge S p l i j) :
    ∃ b : ActualFiveLineMerge S p l i k, b.word.val.range = a.word.val.range := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let : Finite S.transitionMonoid := Finite.of_injective
    (Subtype.val : S.transitionMonoid → Module.End Z5 (Fin D → Z5)) Subtype.val_injective
  obtain ⟨b,hb,hbb,hpb,hbp,hab⟩ := finite_idempotent_corner_lift_left_absorbed sem
    (S.transitionMeaning_surjective hgen Function.injective_id) p a.word hpp a.idempotent a.left
    (upperCornerSourceMerge fivePrefixBound i k) (upper_corner_source_merge_same_source _ _ _ _ different)
    (by rw [a.meaning,upper_corner_source_merge_same_source _ _ _ _ different])
    (by rw [hp,upper_corner_source_merge_mul_prefix])
  let labels : Fin 4 ↪ Fin 9 := i.succAboveEmb.trans (upperPrefixLabel fivePrefixBound)
  have hits (x : Fin 4) : labels x ∈ Set.range (sem b) := by
    refine ⟨labels x,?_⟩
    rw [hb]
    change upperPrefixLabel fivePrefixBound
      (if upperPrefixRead 0 (upperPrefixLabel fivePrefixBound (i.succAbove x)) = i then k
       else upperPrefixRead 0 (upperPrefixLabel fivePrefixBound (i.succAbove x))) =
      upperPrefixLabel fivePrefixBound (i.succAbove x)
    rw [upper_read_label,ite_eq_right (Fin.succAbove_ne i x)]
  have low := exact_transformation_five_nine_four_output_rank_floor S hgen b labels hits
  have inside : b.val.range ≤ a.word.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨b.val x,congrArg (fun w : S.transitionMonoid => w.val x) hab⟩
  have same := Submodule.eq_of_le_of_finrank_le inside (a.rank.le.trans low)
  exact ⟨⟨b,different,hb,hbb,hpb,hbp,(congrArg (fun W : Submodule Z5 (Fin D → Z5) => Module.finrank Z5 W) same).trans a.rank,
    fun x hx => a.projects x (inside hx)⟩,same⟩

set_option maxHeartbeats 1700000 in
/-- A five-cycle lift compresses all twenty actual rank-nine directed
deletions onto one occupied line of the rank-eleven forbidden plane. -/
theorem actual_rank_eleven_five_all_merges_on_one_line
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    ∃ l, actualAllowedLine S p l ∧ ∀ i j : Fin 5, j ≠ i → Nonempty (ActualFiveLineMerge S p l i j) := by
  classical
  let Q := ActualForbiddenQuotient S p
  let N := actualForbiddenCommonKernel S p
  let Good := {l : Projectivization Z5 Q // actualAllowedLine S p l}
  let : Finite Q := Finite.of_surjective N.mkQ N.mkQ_surjective
  let : Fintype Good := Fintype.ofFinite Good
  have small : Fintype.card Good ≤ 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact (actual_forbidden_plane_allowed_line_count S p dimTwo phi avoidPhi).2
  obtain ⟨a,ha,haa,pa,ap,ha9,inside,l,allowed,image⟩ :=
    historical_five_corner_nested_rank_nine_allowed_line S hgen hD p hp hpp phi avoidPhi
  let seed : Good := ⟨l,allowed⟩
  have meaning : prefixRetraction (by decide : 0 < 9) 4 = upperCornerSourceMerge fivePrefixBound 4 0 := by
    funext x
    fin_cases x <;> decide
  let R (q : Good) (i : Fin 5) := ∃ j, Nonempty (ActualFiveLineMerge S p q.val i j)
  have start : R seed 4 := by
    refine ⟨0,⟨⟨a,by decide,ha.trans meaning,haa,pa,ap,ha9,?_⟩⟩⟩
    intro x hx
    rw [← image]
    exact ⟨⟨x.val,hx⟩,rfl⟩
  obtain ⟨u,v,hu,hv,pu,_,pv,vp,uv,vu⟩ :=
    historical_tight_upper_prefix_permutation_unit S hgen 0 fivePrefixBound p hp hpp hp11 rotateFiveSources
  let f := actualForbiddenQuotientAction S p u pu
  let inj : Function.Injective f := (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
  let step (q : Good) : Good := ⟨Projectivization.map f inj q.val,
    actual_forbidden_quotient_action_maps_allowed_lines S p u pu inj q.val q.prop⟩
  have plainInj := Projectivization.map_injective (τ := RingHom.id Z5) f inj
  have stepInj : Function.Injective step := fun _ _ h => Subtype.ext (plainInj (congrArg Subtype.val h))
  let perm := Equiv.ofBijective step ⟨stepInj,Finite.surjective_of_injective stepInj⟩
  have covariance (q : Good) (i : Fin 5) (h : R q i) : R (perm q) (rotateFiveSources i) := by
    obtain ⟨j,⟨w⟩⟩ := h
    exact ⟨rotateFiveSources j,⟨actual_five_line_merge_conjugate S p u v rotateFiveSources
      hu hv pu vp vu inj q.val i j w⟩⟩
  have all := five_source_incidence_all_of_at_most_four_lines small perm R covariance seed 4 start
  refine ⟨l,allowed,?_⟩
  intro i j different
  obtain ⟨k,⟨w⟩⟩ := all i
  obtain ⟨target,_⟩ := actual_five_line_change_target_same_image S hgen p hp hpp l i k j different w
  exact ⟨target⟩


/-- The rank floor for the image after deleting one label from a corner
with five through nine retained labels. -/
theorem historical_upper_erasure_rank_floor
    (hgen : Function.Surjective interpret) (j : ℕ) (bounded : j ≤ 4)
    (a : S.transitionMonoid) (labels : Fin (j+4) ↪ Fin 9)
    (hits : ∀ i, labels i ∈ Set.range (sem a)) : 9 + 2*j ≤ rnk(a) := by
  cases j with
  | zero => exact exact_transformation_five_nine_four_output_rank_floor S hgen a labels hits
  | succ k =>
    have prior := exact_transformation_five_nine_history_rank_profile_nineteen hgen S k
      (by omega) a labels hits
    omega

set_option maxHeartbeats 2200000 in
/-- In a tight upper corner, two actual elementary deletions with distinct
sources lose rank when the first destination also avoids the second source.
A source exchange between the maps aligns their retained labels. The
aligned word attains the rank floor, but rotating it loses a label. -/
theorem actual_tight_upper_erasure_cross_source_rank_drop
    (hgen : Function.Surjective interpret) (j : ℕ) (bounded : j ≤ 4) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p)
    (hpRank : rnk(p)=11+2*j)
    (i dest k out : Fin (j+5)) (distinct : i ≠ k) (destAway : dest ≠ k)
    (da : dest ≠ i) (db : out ≠ k) (a b : S.transitionMonoid)
    (ma : sem a = upperCornerSourceMerge bounded i dest)
    (mb : sem b = upperCornerSourceMerge bounded k out)
    (bb : b*b=b) (ra : rnk(a)=9+2*j) (rb : rnk(b)=9+2*j) :
    rnk(a * b) < 9+2*j := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let g : Equiv.Perm (Fin (j+5)) := Equiv.swap i k
  obtain ⟨u,_,hu,_,_,_,_,_,_,_⟩ :=
    historical_tight_upper_prefix_permutation_unit S hgen j bounded p hp hpp hpRank g
  have permI : g i = k := Equiv.swap_apply_left i k
  have permK : g k = i := Equiv.swap_apply_right i k
  let output (x : Fin 9) := if upperPrefixRead j x = i then dest else upperPrefixRead j x
  have outputAvoidsI (x : Fin 9) : output x ≠ i := by
    dsimp [output]
    split
    · exact da
    · assumption
  let aligned := b*u*a
  have alignedAt (x : Fin 9) : sem aligned x = upperPrefixLabel bounded (g (output x)) := by
    have away : g (output x) ≠ k := fun h => outputAvoidsI x (g.injective (h.trans permI.symm))
    change sem (b*u*a) x = _
    rw [map_mul,map_mul,mb,hu,ma]
    change upperPrefixLabel bounded
      (if upperPrefixRead j (upperPrefixLabel bounded (g (upperPrefixRead j (upperPrefixLabel bounded (output x))))) = k
       then out else upperPrefixRead j (upperPrefixLabel bounded (g (upperPrefixRead j (upperPrefixLabel bounded (output x)))))) = _
    rw [upper_read_label,upper_read_label,ite_eq_right away]
  let labels : Fin (j+4) ↪ Fin 9 := k.succAboveEmb.trans (upperPrefixLabel bounded)
  have hits (h : Fin (j+4)) : labels h ∈ Set.range (sem aligned) := by
    let r := g.symm (k.succAbove h)
    have hr : r ≠ i := by
      intro he
      have atR := congrArg g he
      change g (g.symm (k.succAbove h)) = g i at atR
      rw [Equiv.apply_symm_apply,permI] at atR
      exact Fin.succAbove_ne k h atR
    refine ⟨upperPrefixLabel bounded r,?_⟩
    rw [alignedAt]
    change upperPrefixLabel bounded (g (if upperPrefixRead j (upperPrefixLabel bounded r) = i then dest
      else upperPrefixRead j (upperPrefixLabel bounded r))) = upperPrefixLabel bounded (k.succAbove h)
    rw [upper_read_label,ite_eq_right hr]
    exact congrArg (upperPrefixLabel bounded) (g.apply_symm_apply _)
  have low := historical_upper_erasure_rank_floor S hgen j bounded aligned labels hits
  have upper : rnk(aligned) ≤ rnk(b) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_range_self b.val (u.val (a.val x))
  have eqRank : rnk(aligned) = rnk(b) := le_antisymm upper (rb ▸ low)
  have fixed : sem b (upperPrefixLabel bounded i) = upperPrefixLabel bounded i := by
    rw [mb]
    change upperPrefixLabel bounded (if upperPrefixRead j (upperPrefixLabel bounded i) = k then out
      else upperPrefixRead j (upperPrefixLabel bounded i)) = upperPrefixLabel bounded i
    rw [upper_read_label,ite_eq_right distinct]
  have missing (x : Fin 9) : sem (aligned*b) x ≠ upperPrefixLabel bounded i := by
    rw [map_mul]
    change sem aligned (sem b x) ≠ _
    rw [alignedAt,mb]
    let start := if upperPrefixRead j x = k then out else upperPrefixRead j x
    have startAway : start ≠ k := by
      dsimp [start]
      split
      · exact db
      · assumption
    have outAway : (if start = i then dest else start) ≠ k := by
      split
      · exact destAway
      · exact startAway
    change upperPrefixLabel bounded
      (g (if upperPrefixRead j (upperPrefixLabel bounded start) = i then dest
          else upperPrefixRead j (upperPrefixLabel bounded start))) ≠ upperPrefixLabel bounded i
    rw [upper_read_label]
    intro he
    exact outAway (g.injective (((upperPrefixLabel bounded).injective he).trans permK.symm))
  have drop := finite_linear_cover_rank_drop_of_rotated_missing _ sem b a u
    bb eqRank (upperPrefixLabel bounded i) fixed missing
  simpa only [ra] using drop


/-- The original quotient line has a codimension-one inverse image in
the rank-eleven corner. -/
theorem actual_five_line_carrier_finrank
    (p : S.transitionMonoid) (hp11 : rnk(p)=11)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) :
    Module.finrank Z5 (actualFourLineCarrier S p l) = 10 := by
  let N := actualForbiddenCommonKernel S p
  have dual := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (forbiddenRestrictionSpace S p.val.range)
  change Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) +
    Module.finrank Z5 N = Module.finrank Z5 p.val.range at dual
  change Module.finrank Z5 p.val.range = 11 at hp11
  have kernel : Module.finrank Z5 N = 9 := by omega
  change Module.finrank Z5 (l.submodule.comap N.mkQ) = 10
  rw [finrank_preimage_of_surjective_linear_map (K := Z5) N.mkQ N.mkQ_surjective,
    l.finrank_submodule,N.ker_mkQ,kernel]

/-- Restrict an actual rank-nine deletion to the common line preimage. -/
def actualFiveLineMergeRestrict (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5)
    (a : ActualFiveLineMerge S p l i j) : Module.End Z5 (actualFourLineCarrier S p l) :=
  LinearMap.codRestrict (actualFourLineCarrier S p l)
    ((actualCornerImageAction S p a.word a.left).comp (actualFourLineCarrier S p l).subtype)
    (fun x => a.projects (actualCornerImageAction S p a.word a.left x.val)
      (LinearMap.mem_range_self a.word.val x.val.val))

theorem actual_five_line_merge_restrict_value (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5)
    (a : ActualFiveLineMerge S p l i j) (x : actualFourLineCarrier S p l) :
    (actualFiveLineMergeRestrict S p l i j a x).val.val = a.word.val x.val.val := rfl

theorem actual_five_line_merge_restrict_isIdempotent (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5)
    (a : ActualFiveLineMerge S p l i j) :
    IsIdempotentElem (actualFiveLineMergeRestrict S p l i j a) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w : S.transitionMonoid => w.val x.val.val) a.idempotent

theorem actual_five_line_merge_mem_restrict_range (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5)
    (a : ActualFiveLineMerge S p l i j) (x : actualFourLineCarrier S p l) :
    x ∈ (actualFiveLineMergeRestrict S p l i j a).range ↔ x.val.val ∈ a.word.val.range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact LinearMap.mem_range_self a.word.val y.val.val
  · intro hx
    refine ⟨x,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val a.idempotent)).mp hx

theorem actual_five_line_merge_restrict_range_finrank (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5)
    (a : ActualFiveLineMerge S p l i j) :
    Module.finrank Z5 (actualFiveLineMergeRestrict S p l i j a).range = 9 := by
  let V := p.val.range
  let M := actualFourLineCarrier S p l
  let W := a.word.val.range
  have insideV : W ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.word.val x,congrArg (fun w : S.transitionMonoid => w.val x) a.left⟩
  have insideM : W.comap V.subtype ≤ M := fun x hx => a.projects x hx
  have same : (actualFiveLineMergeRestrict S p l i j a).range = (W.comap V.subtype).comap M.subtype := by
    ext x
    exact actual_five_line_merge_mem_restrict_range S p l i j a x
  rw [same,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe insideM),
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe insideV)]
  exact a.rank

theorem actual_five_line_merge_restrict_ker_finrank (p : S.transitionMonoid) (hp11 : rnk(p)=11)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 5)
    (a : ActualFiveLineMerge S p l i j) :
    Module.finrank Z5 (actualFiveLineMergeRestrict S p l i j a).ker = 1 := by
  let T := actualFiveLineMergeRestrict S p l i j a
  have dim := LinearMap.finrank_range_add_finrank_ker (K := Z5)
    (V := actualFourLineCarrier S p l) (V₂ := actualFourLineCarrier S p l) T
  dsimp only [T] at dim
  rw [actual_five_line_merge_restrict_range_finrank S p l i j a,
    actual_five_line_carrier_finrank S p hp11 dimTwo l] at dim
  omega

set_option maxHeartbeats 1400000 in
/-- With distinct deletion sources and the first target away from the
second source, the first line-restricted kernel is contained in the
entire image of the second deletion. -/
theorem actual_five_line_merge_cross_source_kernel_le
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i dest k out : Fin 5) (distinct : i ≠ k) (destAway : dest ≠ k)
    (a : ActualFiveLineMerge S p l i dest) (b : ActualFiveLineMerge S p l k out) :
    (actualFiveLineMergeRestrict S p l i dest a).ker ≤
      (actualFiveLineMergeRestrict S p l k out b).range := by
  let M := actualFourLineCarrier S p l
  let A : Module.End Z5 M := actualFiveLineMergeRestrict S p l i dest a
  let B : Module.End Z5 M := actualFiveLineMergeRestrict S p l k out b
  have drop : Module.finrank Z5 (a.word.val*b.word.val).range <
      Module.finrank Z5 b.word.val.range := by
    rw [b.rank]
    exact actual_tight_upper_erasure_cross_source_rank_drop S hgen 0 fivePrefixBound p hp hpp hp11
      i dest k out distinct destAway a.different b.different a.word b.word a.meaning b.meaning
      b.idempotent a.rank b.rank
  obtain ⟨x,hx,nz,kill⟩ := nonzero_killed_in_image_of_rank_drop a.word.val b.word.val drop
  have xInCorner : x ∈ p.val.range := by
    obtain ⟨z,hz⟩ := hx
    exact ⟨b.word.val z,(congrArg (fun t : S.transitionMonoid => t.val z) b.left).trans hz⟩
  let y : p.val.range := ⟨x,xInCorner⟩
  let q : M := ⟨y,b.projects y hx⟩
  have qNZ : q ≠ 0 := by
    intro h
    exact nz (congrArg (fun y : M => y.val.val) h)
  have qA : q ∈ A.ker := by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (Subtype.ext (by
      change (actualFiveLineMergeRestrict S p l i dest a q).val.val = 0
      rw [actual_five_line_merge_restrict_value]
      exact kill))
  have qB : q ∈ B.range := (actual_five_line_merge_mem_restrict_range S p l k out b q).mpr hx
  have dim : Module.finrank Z5 A.ker = 1 :=
    actual_five_line_merge_restrict_ker_finrank S p hp11 dimTwo l i dest a
  have span : A.ker = Submodule.span Z5 ({q} : Set M) :=
    eq_span_singleton_of_mem_of_finrank_eq_one (K := Z5) (V := M) dim qA qNZ
  change A.ker ≤ B.range
  rw [span,Submodule.span_singleton_le_iff_mem]
  exact qB

private theorem actual_five_line_merge_constant_meaning
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j r : Fin 5) (a : ActualFiveLineMerge S p l i j)
    (w : S.transitionMonoid)
    (hw : sem w = Function.const (Fin 9) (upperPrefixLabel fivePrefixBound r)) :
    sem (a.word*w) = Function.const (Fin 9)
      (upperPrefixLabel fivePrefixBound (if r = i then j else r)) := by
  rw [map_mul,a.meaning,hw]
  funext x
  change upperPrefixLabel fivePrefixBound
    (if upperPrefixRead 0 (upperPrefixLabel fivePrefixBound r) = i then j
      else upperPrefixRead 0 (upperPrefixLabel fivePrefixBound r)) =
    upperPrefixLabel fivePrefixBound (if r = i then j else r)
  rw [upper_read_label]

private theorem actual_five_line_source_coordinate_guard
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 5) (a : ActualFiveLineMerge S p l i j)
    (form : actualFourLineCarrier S p l →ₗ[Z5] Z5)
    (hker : form.ker = (actualFiveLineMergeRestrict S p l i j a).range)
    (x : actualFourLineCarrier S p l) (w : S.transitionMonoid)
    (state : w.val S.initial = x.val.val)
    (hasSource : upperPrefixLabel fivePrefixBound i ∈ Set.range (sem w)) :
    form x ≠ 0 := by
  intro zero
  have inRange : x ∈ (actualFiveLineMergeRestrict S p l i j a).range := by
    rw [← hker]
    exact LinearMap.mem_ker.mpr zero
  have fixed :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (actual_five_line_merge_restrict_isIdempotent S p l i j a)).mp inRange
  have eval : (a.word*w).val S.initial = w.val S.initial := by
    change a.word.val (w.val S.initial) = w.val S.initial
    rw [state]
    exact congrArg (fun y : actualFourLineCarrier S p l => y.val.val) fixed
  have sound := S.transitionMeaning_eq_of_state_eq Function.injective_id eval
  obtain ⟨z,hz⟩ := hasSource
  have atZ := congrFun sound z
  have localFixed : sem a.word (upperPrefixLabel fivePrefixBound i) = upperPrefixLabel fivePrefixBound i := by
    rw [map_mul] at atZ
    change sem a.word (sem w z) = sem w z at atZ
    rwa [hz] at atZ
  rw [a.meaning] at localFixed
  change upperPrefixLabel fivePrefixBound
    (if upperPrefixRead 0 (upperPrefixLabel fivePrefixBound i) = i then j
      else upperPrefixRead 0 (upperPrefixLabel fivePrefixBound i)) =
    upperPrefixLabel fivePrefixBound i at localFixed
  rw [upper_read_label,ite_eq_left rfl] at localFixed
  exact a.different ((upperPrefixLabel fivePrefixBound).injective localFixed)

set_option maxHeartbeats 1600000 in
/-- Real common-line deletions on the five-label corner use one covector
per source. Each directed deletion clears its source, transfers a nonzero
multiple to its destination, and preserves every uninvolved coordinate. -/
theorem actual_five_line_merge_coordinates
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (target : Fin 5 → Fin 5)
    (base : ∀ i, ActualFiveLineMerge S p l i (target i)) :
    let M := actualFourLineCarrier S p l
    ∃ form : Fin 5 → (M →ₗ[Z5] Z5),
      (∀ i, (form i).ker = (actualFiveLineMergeRestrict S p l i (target i) (base i)).range) ∧
      (∀ (x : M) (w : S.transitionMonoid), w.val S.initial = x.val.val →
        ∀ i, upperPrefixLabel fivePrefixBound i ∈ Set.range (sem w) → form i x ≠ 0) ∧
      ∀ (i j : Fin 5), j ≠ i → ∃ (a : ActualFiveLineMerge S p l i j) (gain : Z5),
        let act := actualFiveLineMergeRestrict S p l i j a
        act.range = (actualFiveLineMergeRestrict S p l i (target i) (base i)).range ∧
        gain ≠ 0 ∧
        (∀ x, form i (act x) = 0) ∧
        (∀ x, form j (act x) = form j x + gain * form i x) ∧
        (∀ x k, k ≠ i → k ≠ j → form k (act x) = form k x) := by
  classical
  let M := actualFourLineCarrier S p l
  let erase (i : Fin 5) : Module.End Z5 M :=
    actualFiveLineMergeRestrict S p l i (target i) (base i)
  let choice (i j : Fin 5) (ne : j ≠ i) :=
    actual_five_line_change_target_same_image S hgen p hp hpp l i (target i) j ne (base i)
  let word (i j : Fin 5) (ne : j ≠ i) := (choice i j ne).choose
  let action (i j : Fin 5) (ne : j ≠ i) : Module.End Z5 M :=
    actualFiveLineMergeRestrict S p l i j (word i j ne)
  have eraseIdem (i : Fin 5) : IsIdempotentElem (erase i) :=
    actual_five_line_merge_restrict_isIdempotent S p l i (target i) (base i)
  have one (i : Fin 5) : Module.finrank Z5 (erase i).ker = 1 :=
    actual_five_line_merge_restrict_ker_finrank S p hp11 dimTwo l i (target i) (base i)
  have actIdem (i j : Fin 5) (ne : j ≠ i) : IsIdempotentElem (action i j ne) :=
    actual_five_line_merge_restrict_isIdempotent S p l i j (word i j ne)
  have same (i j : Fin 5) (ne : j ≠ i) : (action i j ne).range = (erase i).range := by
    ext x
    change x ∈ (actualFiveLineMergeRestrict S p l i j (word i j ne)).range ↔
      x ∈ (actualFiveLineMergeRestrict S p l i (target i) (base i)).range
    rw [actual_five_line_merge_mem_restrict_range,actual_five_line_merge_mem_restrict_range]
    have images : (word i j ne).word.val.range = (base i).word.val.range := (choice i j ne).choose_spec
    rw [images]
  have incidence (i j : Fin 5) (ne : j ≠ i) (k : Fin 5) (ki : k ≠ i) (kj : k ≠ j) :
      (action i j ne).ker ≤ (erase k).range :=
    actual_five_line_merge_cross_source_kernel_le S hgen p hp hpp hp11 dimTwo l
      i j k (target k) ki.symm kj.symm (word i j ne) (base k)
  let coordinateProof :=
    @rank_one_directed_merge_coordinates (Fin 5) M inferInstance inferInstance inferInstance erase action
  obtain ⟨form,gain,kernels,formula⟩ := coordinateProof eraseIdem one actIdem same incidence
  have guard (x : M) (w : S.transitionMonoid) (state : w.val S.initial = x.val.val)
      (i : Fin 5) (contains : upperPrefixLabel fivePrefixBound i ∈ Set.range (sem w)) :
      form i x ≠ 0 :=
    actual_five_line_source_coordinate_guard S p l i (target i) (base i) (form i)
      (kernels i) x w state contains
  refine ⟨form,kernels,guard,?_⟩
  intro i j ne
  obtain ⟨clear,add,keep⟩ := formula i j ne
  refine ⟨word i j ne,gain i j ne,same i j ne,?_,clear,add,keep⟩
  obtain ⟨raw,constI⟩ := S.transitionMeaning_surjective hgen Function.injective_id
    (Function.const (Fin 9) (upperPrefixLabel fivePrefixBound i))
  let seed := (base j).word * raw
  have mSeed : sem seed = Function.const (Fin 9) (upperPrefixLabel fivePrefixBound i) := by
    have h := actual_five_line_merge_constant_meaning S p l j (target j) i (base j) raw constI
    simpa only [seed,ite_eq_right ne.symm] using h
  have hit : seed.val S.initial ∈ (base j).word.val.range :=
    LinearMap.mem_range_self (base j).word.val (raw.val S.initial)
  have corner : seed.val S.initial ∈ p.val.range := by
    refine ⟨seed.val S.initial,?_⟩
    have held := congrArg (fun w : S.transitionMonoid => w.val (raw.val S.initial)) (base j).left
    exact held
  let inside : p.val.range := ⟨seed.val S.initial,corner⟩
  let x : M := ⟨inside,(base j).projects inside hit⟩
  have absent : form j x = 0 := by
    apply LinearMap.mem_ker.mp
    rw [kernels]
    exact (actual_five_line_merge_mem_restrict_range S p l j (target j) (base j) x).mpr hit
  let moved := (word i j ne).word * seed
  have mTarget : sem moved = Function.const (Fin 9) (upperPrefixLabel fivePrefixBound j) := by
    have h := actual_five_line_merge_constant_meaning S p l i j i (word i j ne) seed mSeed
    rw [show (if i = i then j else i) = j from ite_eq_left rfl] at h
    exact h
  have targetPresent : upperPrefixLabel fivePrefixBound j ∈ Set.range (sem moved) := by
    refine ⟨0,?_⟩
    rw [mTarget]
    rfl
  have targetNZ := guard (action i j ne x) moved rfl j targetPresent
  intro zero
  exact targetNZ (by rw [add x,absent,zero,zero_mul,zero_add])


set_option maxHeartbeats 1200000 in
/-- Actual constant words isolate one coordinate at a time. Repeatedly
merge every other label into the retained label. Its constant semantics
persists and every previously cleared coordinate stays at zero. -/
theorem actual_five_line_constant_coordinate_axes
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin 5 → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (move : ∀ i j : Fin 5, j ≠ i → ActualFiveLineMerge S p l i j)
    (clear : ∀ i j (ne : j ≠ i) x,
      form i (actualFiveLineMergeRestrict S p l i j (move i j ne) x) = 0)
    (keep : ∀ i j (ne : j ≠ i) x k, k ≠ i → k ≠ j →
      form k (actualFiveLineMergeRestrict S p l i j (move i j ne) x) = form k x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val →
      ∀ i, upperPrefixLabel fivePrefixBound i ∈ Set.range (sem w) → form i x ≠ 0)
    (r : Fin 5) :
    ∃ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val ∧
      sem w = Function.const (Fin 9) (upperPrefixLabel fivePrefixBound r) ∧
      form r x ≠ 0 ∧ ∀ k, k ≠ r → form k x = 0 := by
  classical
  let M := actualFourLineCarrier S p l
  obtain ⟨j,ne⟩ := exists_ne r
  obtain ⟨raw,constR⟩ := S.transitionMeaning_surjective hgen Function.injective_id
    (Function.const (Fin 9) (upperPrefixLabel fivePrefixBound r))
  let initialMove := move j r ne.symm
  let seed := initialMove.word * raw
  have seedMeaning : sem seed = Function.const (Fin 9) (upperPrefixLabel fivePrefixBound r) := by
    have h := actual_five_line_merge_constant_meaning S p l j r r initialMove raw constR
    simpa only [seed,ite_self] using h
  have hit : seed.val S.initial ∈ initialMove.word.val.range :=
    LinearMap.mem_range_self initialMove.word.val (raw.val S.initial)
  have corner : seed.val S.initial ∈ p.val.range := by
    refine ⟨seed.val S.initial,?_⟩
    exact congrArg (fun w : S.transitionMonoid => w.val (raw.val S.initial)) initialMove.left
  let inside : p.val.range := ⟨seed.val S.initial,corner⟩
  let head : M := ⟨inside,initialMove.projects inside hit⟩
  have sweep (s : Finset (Fin 5)) (notR : r ∉ s) :
      ∃ (x : M) (w : S.transitionMonoid), w.val S.initial = x.val.val ∧
        sem w = Function.const (Fin 9) (upperPrefixLabel fivePrefixBound r) ∧
        ∀ k ∈ s, form k x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨head,seed,rfl,seedMeaning,by simp⟩
    | @insert i s fresh previous =>
      have ri : r ≠ i := fun h => notR (Finset.mem_insert.mpr (Or.inl h))
      have excludesR : r ∉ s := fun h => notR (Finset.mem_insert.mpr (Or.inr h))
      obtain ⟨x,w,state,meaning,zero⟩ := previous excludesR
      let merge := move i r ri
      let next := actualFiveLineMergeRestrict S p l i r merge x
      refine ⟨next,merge.word*w,?_,?_,?_⟩
      · change merge.word.val (w.val S.initial) = next.val.val
        rw [state]
        rfl
      · rw [actual_five_line_merge_constant_meaning S p l i r r merge w meaning,ite_self]
      · intro k mem
        rcases Finset.mem_insert.mp mem with same | prior
        · subst k
          exact clear i r ri x
        · have ki : k ≠ i := fun h => fresh (h ▸ prior)
          have kr : k ≠ r := fun h => excludesR (h ▸ prior)
          exact (keep i r ri x k ki kr).trans (zero k prior)
  obtain ⟨x,w,state,meaning,zero⟩ := sweep (Finset.univ.erase r) (Finset.notMem_erase _ _)
  have present : upperPrefixLabel fivePrefixBound r ∈ Set.range (sem w) := by
    refine ⟨0,?_⟩
    rw [meaning]
    rfl
  refine ⟨x,w,state,meaning,guard x w state r present,?_⟩
  intro k different
  exact zero k (Finset.mem_erase.mpr ⟨different,Finset.mem_univ k⟩)


private abbrev fiveLeaf : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)

private theorem five_leaf_ne_sink (i : Fin 4) : fiveLeaf i ≠ 4 := by
  intro h
  have atValue := congrArg Fin.val h
  change i.val = 4 at atValue
  exact (Nat.ne_of_lt i.isLt) atValue

private theorem five_leaf_label (i : Fin 4) :
    upperPrefixLabel fivePrefixBound (fiveLeaf i) = historicalPrefixLabel (by decide : 4 ≤ 9) i :=
  Fin.ext rfl

private def actualFiveLineCarrierLiftLinear
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 5) (a : ActualFiveLineMerge S p l i j) :
    a.word.val.range →ₗ[Z5] actualFourLineCarrier S p l := by
  have inside : a.word.val.range ≤ p.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.word.val x,congrArg (fun w : S.transitionMonoid => w.val x) a.left⟩
  exact LinearMap.codRestrict (actualFourLineCarrier S p l) (Submodule.inclusion inside)
    (fun x => a.projects (Submodule.inclusion inside x) x.prop)

private theorem actual_five_line_lift_val
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 5) (a : ActualFiveLineMerge S p l i j) (x : a.word.val.range) :
    (actualFiveLineCarrierLiftLinear S p l i j a x).val.val = x.val := rfl

/-- The four normalized leaf weights on the actual image omitting label 4. -/
def actualFiveLineFourWeights
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (seed : ActualFiveLineMerge S p l 4 0)
    (form : Fin 5 → (actualFourLineCarrier S p l →ₗ[Z5] Z5)) (scale : Fin 4 → Z5) :
    seed.word.val.range →ₗ[Z5] (Fin 4 → Z5) :=
  LinearMap.pi (fun i => scale i • ((form (fiveLeaf i)).comp
    (actualFiveLineCarrierLiftLinear S p l 4 0 seed)))

set_option maxHeartbeats 1500000 in
/-- Each leaf's actual constant axis lies in the deleted sink's image.
The four nonzero rescalings are therefore jointly surjective there. -/
theorem actual_five_line_four_weights_surjective
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (seed : ActualFiveLineMerge S p l 4 0)
    (form : Fin 5 → (actualFourLineCarrier S p l →ₗ[Z5] Z5)) (scale : Fin 4 → Z5)
    (sinkKernel : (form 4).ker = (actualFiveLineMergeRestrict S p l 4 0 seed).range)
    (gainNZ : ∀ i, scale i ≠ 0)
    (axes : ∀ r, ∃ x : actualFourLineCarrier S p l,
        form r x ≠ 0 ∧ ∀ k, k ≠ r → form k x = 0) :
    Function.Surjective (actualFiveLineFourWeights S p l seed form scale) := by
  let W := seed.word.val.range
  let weight := actualFiveLineFourWeights S p l seed form scale
  apply @coordinate_weight_surjective_of_axes (Fin 4) W inferInstance W.addCommMonoid W.module weight
  intro i
  obtain ⟨x,nz,other⟩ := axes (fiveLeaf i)
  have here : x ∈ (actualFiveLineMergeRestrict S p l 4 0 seed).range := by
    rw [← sinkKernel]
    exact LinearMap.mem_ker.mpr (other 4 (five_leaf_ne_sink i).symm)
  let y : W := ⟨x.val.val,(actual_five_line_merge_mem_restrict_range S p l 4 0 seed x).mp here⟩
  have equal : actualFiveLineCarrierLiftLinear S p l 4 0 seed y = x := by
    apply Subtype.ext
    apply Subtype.ext
    exact actual_five_line_lift_val S p l 4 0 seed y
  have point (j : Fin 4) : weight y j = scale j * form (fiveLeaf j) x := by
    change scale j * form (fiveLeaf j) (actualFiveLineCarrierLiftLinear S p l 4 0 seed y) = _
    rw [equal]
  refine ⟨y,?_ , ?_⟩
  · rw [point]
    exact mul_ne_zero (gainNZ i) nz
  · intro j ne
    rw [point,other (fiveLeaf j) (fiveLeaf.injective.ne ne),mul_zero]

private theorem actual_five_line_merge_changes_present_label
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j r : Fin 5) (a : ActualFiveLineMerge S p l i j)
    (w : S.transitionMonoid)
    (present : upperPrefixLabel fivePrefixBound r ∈ Set.range (sem w)) :
    upperPrefixLabel fivePrefixBound (if r = i then j else r) ∈ Set.range (sem (a.word*w)) := by
  obtain ⟨x,hx⟩ := present
  refine ⟨x,?_⟩
  rw [map_mul]
  change sem a.word (sem w x) = _
  rw [hx,a.meaning]
  change upperPrefixLabel fivePrefixBound
    (if upperPrefixRead 0 (upperPrefixLabel fivePrefixBound r) = i then j
      else upperPrefixRead 0 (upperPrefixLabel fivePrefixBound r)) = _
  rw [upper_read_label]

set_option maxHeartbeats 2100000 in
/-- From an actual full-leaf state in the sink's kernel, successive mergers
send an arbitrary nonempty subset into the sink. Its final nonzero label
coordinate is the sum of exactly the selected normalized leaf weights. -/
theorem actual_five_line_four_weights_are_zero_sum_free
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin 5 → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (move : ∀ i : Fin 4, ActualFiveLineMerge S p l (fiveLeaf i) 4)
    (scale : Fin 4 → Z5)
    (adds : ∀ (i : Fin 4) x, form 4 (actualFiveLineMergeRestrict S p l (fiveLeaf i) 4 (move i) x) =
      form 4 x + scale i * form (fiveLeaf i) x)
    (keeps : ∀ (i j : Fin 4) x, j ≠ i →
      form (fiveLeaf j) (actualFiveLineMergeRestrict S p l (fiveLeaf i) 4 (move i) x) =
        form (fiveLeaf j) x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val → ∀ i, upperPrefixLabel fivePrefixBound i ∈ Set.range (sem w) → form i x ≠ 0)
    (x : actualFourLineCarrier S p l) (w : S.transitionMonoid)
    (state : w.val S.initial = x.val.val) (zeroSink : form 4 x = 0)
    (full : ∀ i : Fin 4, upperPrefixLabel fivePrefixBound (fiveLeaf i) ∈ Set.range (sem w)) :
    HistoricalZeroSumFreeWeights (fun i => scale i * form (fiveLeaf i) x) := by
  classical
  let M := actualFourLineCarrier S p l
  let present (v : S.transitionMonoid) (r : Fin 5) : Prop :=
    upperPrefixLabel fivePrefixBound r ∈ Set.range (sem v)
  let weights (i : Fin 4) := scale i * form (fiveLeaf i) x
  have sweep (s : Finset (Fin 4)) :
      ∃ (y : M) (v : S.transitionMonoid), v.val S.initial = y.val.val ∧
        form 4 y = ∑ i ∈ s, weights i ∧
        (∀ j, j ∉ s → form (fiveLeaf j) y = form (fiveLeaf j) x ∧ present v (fiveLeaf j)) ∧
        (s.Nonempty → present v 4) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,w,state,by simp [zeroSink],fun j _ => ⟨rfl,full j⟩,by simp⟩
    | @insert i s fresh previous =>
      obtain ⟨y,v,aligned,total,remaining,_⟩ := previous
      let deletion := move i
      let next := actualFiveLineMergeRestrict S p l (fiveLeaf i) 4 deletion y
      let word := deletion.word * v
      have alignedNext : word.val S.initial = next.val.val := by
        change deletion.word.val (v.val S.initial) = next.val.val
        rw [aligned]
        rfl
      obtain ⟨iValue,iPresent⟩ := remaining i fresh
      have reachesSink : present word 4 := by
        have h := actual_five_line_merge_changes_present_label S p l (fiveLeaf i) 4 (fiveLeaf i)
          deletion v iPresent
        rw [show (if fiveLeaf i = fiveLeaf i then (4 : Fin 5) else fiveLeaf i) = 4 from ite_eq_left rfl] at h
        exact h
      refine ⟨next,word,alignedNext,?_,?_,fun _ => reachesSink⟩
      · change form 4 (actualFiveLineMergeRestrict S p l (fiveLeaf i) 4 (move i) y) =
          ∑ j ∈ insert i s, weights j
        rw [adds i y,total,iValue,Finset.sum_insert fresh]
        change (∑ j ∈ s, weights j) + weights i = weights i + _
        exact add_comm _ _
      · intro j outside
        have different : j ≠ i := fun h => outside (Finset.mem_insert.mpr (Or.inl h))
        have previouslyOutside : j ∉ s := fun h => outside (Finset.mem_insert.mpr (Or.inr h))
        obtain ⟨jValue,jPresent⟩ := remaining j previouslyOutside
        refine ⟨(keeps i j y different).trans jValue,?_⟩
        have h := actual_five_line_merge_changes_present_label S p l (fiveLeaf i) 4 (fiveLeaf j)
          deletion v jPresent
        rw [ite_eq_right (fiveLeaf.injective.ne different)] at h
        exact h
  intro s nonempty
  obtain ⟨y,v,aligned,total,_,reachesSink⟩ := sweep s
  rw [← total]
  exact guard y v aligned 4 (reachesSink nonempty)


set_option maxHeartbeats 2800000 in
/-- The twenty actual common-line deletions force four usable weights on
the rank-nine image. Their capacity is strictly below the number of
required full-leaf meanings, excluding the two-dimensional quotient. -/
theorem actual_rank_eleven_five_excludes_two_dim_forbidden
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    False := by
  classical
  obtain ⟨l,_,onLine⟩ := actual_rank_eleven_five_all_merges_on_one_line S hgen hD p hp hpp hp11
    dimTwo phi avoidPhi
  let alt (i : Fin 5) : Fin 5 := if i = 0 then 1 else 0
  have different (i : Fin 5) : alt i ≠ i := by
    fin_cases i <;> decide
  let base (i : Fin 5) := (onLine i (alt i) (different i)).some
  let seed : ActualFiveLineMerge S p l 4 0 := base 4
  obtain ⟨form,kernels,guard,actions⟩ :=
    actual_five_line_merge_coordinates S hgen p hp hpp hp11 dimTwo l alt base
  choose move gain _ gainNZ clear add keep using actions
  let leafMove (i : Fin 4) := move (fiveLeaf i) 4 (five_leaf_ne_sink i).symm
  let scale (i : Fin 4) := gain (fiveLeaf i) 4 (five_leaf_ne_sink i).symm
  let weight := actualFiveLineFourWeights S p l seed form scale
  have sinkKernel : (form 4).ker = (actualFiveLineMergeRestrict S p l 4 0 seed).range := kernels 4
  have axes (r : Fin 5) : ∃ y : actualFourLineCarrier S p l,
      form r y ≠ 0 ∧ ∀ k, k ≠ r → form k y = 0 := by
    obtain ⟨y,_,_,_,nz,others⟩ :=
      actual_five_line_constant_coordinate_axes S hgen p l form move clear keep guard r
    exact ⟨y,nz,others⟩
  have onto : Function.Surjective weight := actual_five_line_four_weights_surjective S p l seed form
    scale sinkKernel (fun i => gainNZ (fiveLeaf i) 4 (five_leaf_ne_sink i).symm) axes
  have semantic : sem seed.word = prefixRetraction (by decide) 4 := by
    rw [seed.meaning]
    funext j
    fin_cases j <;> decide
  apply actual_rank_nine_four_label_four_weight_capacity_conflict S hgen seed.word semantic seed.rank
    HistoricalZeroSumFreeWeights historical_four_zero_sum_free_weight_count.le weight onto
  intro x full
  let w := x.prop.choose
  let y := actualFiveLineCarrierLiftLinear S p l 4 0 seed x.val
  have aligned : w.val S.initial = y.val.val := x.prop.choose_spec
  have yInSeed : y.val.val ∈ seed.word.val.range := x.val.prop
  have zeroSink : form 4 y = 0 := by
    apply LinearMap.mem_ker.mp
    rw [sinkKernel]
    exact (actual_five_line_merge_mem_restrict_range S p l 4 0 seed y).mpr yInSeed
  have has (i : Fin 4) : upperPrefixLabel fivePrefixBound (fiveLeaf i) ∈ Set.range (sem w) := by
    rw [five_leaf_label]
    exact full i
  have keeps (i j : Fin 4) (z : actualFourLineCarrier S p l) (ne : j ≠ i) :
      form (fiveLeaf j) (actualFiveLineMergeRestrict S p l (fiveLeaf i) 4 (leafMove i) z) =
      form (fiveLeaf j) z :=
    keep (fiveLeaf i) 4 (five_leaf_ne_sink i).symm z (fiveLeaf j)
      (fiveLeaf.injective.ne ne) (five_leaf_ne_sink j)
  change HistoricalZeroSumFreeWeights (fun i => scale i * form (fiveLeaf i) y)
  exact actual_five_line_four_weights_are_zero_sum_free S p l form leafMove scale
    (fun i => add (fiveLeaf i) 4 (five_leaf_ne_sink i).symm) keeps guard y w aligned zeroSink has

/-- In any nineteen-coordinate candidate, the forbidden covectors
restricted to a rank-eleven five-label corner span at most one dimension. -/
theorem historical_rank_eleven_forbidden_restriction_finrank_le_one
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 := by
  have upper := historical_rank_eleven_forbidden_restriction_finrank_le_two S hgen hD p hp hpp hp11 phi avoidPhi
  by_contra! above
  have exactTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2 := by omega
  exact actual_rank_eleven_five_excludes_two_dim_forbidden S hgen hD p hp hpp hp11 exactTwo phi avoidPhi


end Actual

end Fugue