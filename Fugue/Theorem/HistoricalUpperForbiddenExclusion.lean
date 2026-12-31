import Fugue.Theorem.HistoricalAdjacentCorners
import Fugue.Theorem.HistoricalFiveWeightZeroSum
import Fugue.Theorem.HistoricalForbiddenCovector
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
Common-line carrier and coordinate machinery for excluding the
two-dimensional forbidden branch at tight corners with at least six labels.
-/

namespace Fugue

local notation "Z5" => ZMod 5
local instance historicalUpperExclusionPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

section TowerMaps

/-- Labels of a `(j+5)`-label prefix corner embedded into `Fin 9`. -/
def towerLabel {j : ℕ} (bounded : j ≤ 4) : Fin (j+5) ↪ Fin 9 :=
  Fin.castLEEmb (by omega)

/-- Read the corner coordinate of a semantic point, defaulting to the root. -/
def towerRead {j : ℕ} (x : Fin 9) : Fin (j+5) :=
  if h : x.val < j+5 then ⟨x.val, h⟩ else 0

/-- Semantic deletion within a `(j+5)`-label prefix corner. -/
def towerMerge {j : ℕ} (bounded : j ≤ 4) (i a : Fin (j+5)) :
    Function.End (Fin 9) :=
  fun x => towerLabel bounded (if towerRead x = i then a else towerRead x)

/-- Semantic permutation within a `(j+5)`-label prefix corner. -/
def towerPerm {j : ℕ} (bounded : j ≤ 4) (g : Equiv.Perm (Fin (j+5))) :
    Function.End (Fin 9) :=
  fun x => towerLabel bounded (g (towerRead x))

theorem towerRead_label {j : ℕ} (bounded : j ≤ 4) (x : Fin (j+5)) :
    towerRead (towerLabel bounded x) = x := by
  have hv : (towerLabel bounded x).val = x.val := rfl
  unfold towerRead
  rw [dite_eq_left (hv ▸ x.isLt)]
  exact Fin.ext hv

theorem towerSourceMerge_eq {j : ℕ} (bounded : j ≤ 4)
    (i a : Fin (j+5)) :
    upperCornerSourceMerge bounded i a = towerMerge bounded i a := by
  funext x
  rfl

theorem towerPermutation_eq {j : ℕ} (bounded : j ≤ 4)
    (g : Equiv.Perm (Fin (j+5))) :
    upperCornerPermutationMeaning bounded g = towerPerm bounded g := by
  funext x
  rfl

theorem towerRead_prefix {j : ℕ} (x : Fin 9) :
    towerRead (j := j) (prefixRetraction (by decide : 0 < 9) (j+5) x) =
      towerRead (j := j) x := by
  unfold towerRead
  simp only [prefixRetraction]
  by_cases h : x.val < j+5
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rfl

theorem towerPerm_one {j : ℕ} (bounded : j ≤ 4) :
    towerPerm bounded 1 = prefixRetraction (by decide : 0 < 9) (j+5) := by
  funext x
  unfold towerPerm prefixRetraction
  simp only [Equiv.Perm.one_apply]
  by_cases h : x.val < j+5
  · simp only [h, ite_true]
    unfold towerRead
    rw [dite_eq_left h]
    exact Fin.ext rfl
  · simp only [h, ite_false]
    unfold towerRead
    rw [dite_eq_right h]
    exact Fin.ext rfl

theorem towerPerm_mul {j : ℕ} (bounded : j ≤ 4)
    (g h : Equiv.Perm (Fin (j+5))) :
    towerPerm bounded g * towerPerm bounded h = towerPerm bounded (g*h) := by
  funext x
  change towerPerm bounded g (towerPerm bounded h x) = _
  simp only [towerPerm]
  rw [towerRead_label]
  rfl

theorem towerPerm_inv {j : ℕ} (bounded : j ≤ 4)
    (g : Equiv.Perm (Fin (j+5))) :
    towerPerm bounded g * towerPerm bounded g⁻¹ = prefixRetraction (by decide : 0 < 9) (j+5) := by
  rw [towerPerm_mul, mul_inv_cancel, towerPerm_one]

theorem towerPerm_inv' {j : ℕ} (bounded : j ≤ 4)
    (g : Equiv.Perm (Fin (j+5))) :
    towerPerm bounded g⁻¹ * towerPerm bounded g = prefixRetraction (by decide : 0 < 9) (j+5) := by
  rw [towerPerm_mul, inv_mul_cancel, towerPerm_one]

theorem towerMerge_same_source {j : ℕ} (bounded : j ≤ 4)
    (i a b : Fin (j+5)) (different : b ≠ i) :
    towerMerge bounded i a * towerMerge bounded i b =
      towerMerge bounded i b := by
  funext x
  change towerMerge bounded i a (towerMerge bounded i b x) = towerMerge bounded i b x
  simp only [towerMerge, towerRead_label]
  by_cases h : towerRead x = i
  · simp only [h, ite_true, different, ite_false]
  · simp only [h, ite_false]

theorem towerMerge_mul_prefix {j : ℕ} (bounded : j ≤ 4)
    (i a : Fin (j+5)) :
    towerMerge bounded i a * prefixRetraction (by decide : 0 < 9) (j+5) =
      towerMerge bounded i a := by
  funext x
  change towerMerge bounded i a (prefixRetraction (by decide : 0 < 9) (j+5) x) =
    towerMerge bounded i a x
  unfold towerMerge
  rw [towerRead_prefix]

theorem towerMerge_conjugate {j : ℕ} (bounded : j ≤ 4)
    (g : Equiv.Perm (Fin (j+5))) (i a : Fin (j+5)) :
    towerPerm bounded g * towerMerge bounded i a * towerPerm bounded g⁻¹ =
      towerMerge bounded (g i) (g a) := by
  funext x
  change towerPerm bounded g (towerMerge bounded i a (towerPerm bounded g⁻¹ x)) =
    towerMerge bounded (g i) (g a) x
  unfold towerPerm towerMerge
  rw [towerRead_label, towerRead_label]
  by_cases h : g⁻¹ (towerRead x) = i
  · have h' : towerRead x = g i := by
      calc
        towerRead x = g (g⁻¹ (towerRead x)) := (Equiv.apply_symm_apply g _).symm
        _ = g i := by rw [h]
    have hsymm : g⁻¹ (g i) = i := Equiv.symm_apply_apply g i
    simp only [h', ite_true, hsymm, ite_true]
  · have h' : towerRead x ≠ g i := fun eq => by
      apply h
      calc
        g⁻¹ (towerRead x) = g⁻¹ (g i) := by rw [eq]
        _ = i := Equiv.symm_apply_apply g i
    have happly : g (g⁻¹ (towerRead x)) = towerRead x := Equiv.apply_symm_apply g _
    simp only [h, h', ite_false, happly]

end TowerMaps


section UpperLine

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private theorem tower_merge_idempotent (j : ℕ) (bounded : j ≤ 4)
    (i a : Fin (j+5)) (different : a ≠ i) :
    towerMerge bounded i a * towerMerge bounded i a = towerMerge bounded i a :=
  towerMerge_same_source bounded i a a different

private theorem tower_merge_constant_meaning (j : ℕ) (bounded : j ≤ 4)
    (i a r : Fin (j+5))
    (w : S.transitionMonoid)
    (hw : sem w = Function.const (Fin 9) (towerLabel bounded r)) :
    towerMerge bounded i a * sem w =
      Function.const (Fin 9) (towerLabel bounded (if r = i then a else r)) := by
  rw [hw]
  funext x
  change towerLabel bounded
    (if towerRead (towerLabel bounded r) = i then a else towerRead (towerLabel bounded r)) =
    towerLabel bounded (if r = i then a else r)
  rw [towerRead_label]

private theorem tower_merge_changes_present_label (j : ℕ) (bounded : j ≤ 4)
    (i a : Fin (j+5)) (r : Fin (j+5))
    (w : S.transitionMonoid)
    (present : towerLabel bounded r ∈ Set.range (sem w)) :
    towerLabel bounded (if r = i then a else r) ∈
      Set.range (towerMerge bounded i a * sem w) := by
  obtain ⟨x,hx⟩ := present
  refine ⟨x,?_⟩
  change towerMerge bounded i a (sem w x) = _
  rw [hx]
  change towerLabel bounded
    (if towerRead (towerLabel bounded r) = i then a else towerRead (towerLabel bounded r)) = _
  rw [towerRead_label]

/-- One elementary deletion on a tight `(j+5)`-label corner, supported on the
line carrier of its forbidden quotient. -/
structure ActualUpperLineMerge (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5)) where
  word : S.transitionMonoid
  different : a ≠ i
  meaning : sem word = towerMerge bounded i a
  idempotent : word * word = word
  left : p * word = word
  right : word * p = word
  rank : rnk(word) = 9 + 2*j
  projects : ∀ x : p.val.range, x.val ∈ word.val.range →
    (actualForbiddenCommonKernel S p).mkQ x ∈ l.submodule

private theorem upper_projective_submodule_of_injective_linear_map
    {V : Type*} [AddCommGroup V] [Module Z5 V]
    (f : Module.End Z5 V) (inj : Function.Injective f) (l : Projectivization Z5 V) :
    (Projectivization.map f inj l).submodule = l.submodule.map f := by
  induction l using Projectivization.ind with
  | h q hn =>
    rw [Projectivization.map_mk,Projectivization.submodule_mk,
      Projectivization.submodule_mk,Submodule.map_span,Set.image_singleton]

/-- Conjugation by actual inverse units transports the whole deletion image
and its two semantic labels on the forbidden quotient line. -/
def actual_upper_line_merge_conjugate (j : ℕ) (bounded : j ≤ 4)
    (p u v : S.transitionMonoid) (g : Equiv.Perm (Fin (j+5)))
    (hu : sem u = towerPerm bounded g) (hv : sem v = towerPerm bounded g⁻¹)
    (pu : p*u=u) (pv : p*v=v) (uv : u*v=p) (vu : v*u=p)
    (inj : Function.Injective (actualForbiddenQuotientAction S p u pu))
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i a : Fin (j+5)) (w : ActualUpperLineMerge S j bounded p l i a) :
    ActualUpperLineMerge S j bounded p
      (Projectivization.map (actualForbiddenQuotientAction S p u pu) inj l)
      (g i) (g a) := by
  let b := u*w.word*v
  have vp : v*p=v := by
    calc
      v*p = v*(u*v) := by rw [uv]
      _ = (v*u)*v := by simp only [mul_assoc]
      _ = p*v := by rw [vu]
      _ = v := pv
  obtain ⟨hbb,hbL,hbR,rankEq⟩ :=
    historical_corner_conjugation_preserves S p w.word u v w.idempotent w.left w.right pu vp vu
  have means : sem b = towerMerge bounded (g i) (g a) := by
    change sem (u*w.word*v) = _
    rw [map_mul,map_mul,hu,hv,w.meaning]
    exact towerMerge_conjugate bounded g i a
  refine ⟨b,g.injective.ne w.different,means,hbb,hbL,hbR,rankEq.trans w.rank,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hx
  let z : p.val.range := ⟨w.word.val (v.val y),⟨w.word.val (v.val y),
    congrArg (fun t : S.transitionMonoid => t.val (v.val y)) w.left⟩⟩
  have mapped : actualCornerImageAction S p u pu z = x := Subtype.ext hy
  rw [upper_projective_submodule_of_injective_linear_map,← mapped,
    ← actualForbiddenQuotientAction_commutes]
  exact Submodule.mem_map_of_mem (w.projects z (LinearMap.mem_range_self w.word.val (v.val y)))

/-- A directed merge can change its target while retaining its whole linear
image and the same forbidden quotient line. -/
theorem actual_upper_line_change_target_same_image (j : ℕ) (bounded : j ≤ 4)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a k : Fin (j+5))
    (different : k ≠ i) (w : ActualUpperLineMerge S j bounded p l i a) :
    ∃ b : ActualUpperLineMerge S j bounded p l i k, b.word.val.range = w.word.val.range := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let : Finite S.transitionMonoid := Finite.of_injective
    (Subtype.val : S.transitionMonoid → Module.End Z5 (Fin D → Z5)) Subtype.val_injective
  obtain ⟨b,hb,hbb,hpb,hbp,hab⟩ := finite_idempotent_corner_lift_left_absorbed sem
    (S.transitionMeaning_surjective hgen Function.injective_id) p w.word hpp w.idempotent w.left
    (towerMerge bounded i k) (tower_merge_idempotent j bounded i k different)
    (by rw [w.meaning,towerMerge_same_source bounded i a k different])
    (by rw [hp,towerMerge_mul_prefix bounded i k])
  let labels : Fin (j+4) ↪ Fin 9 := i.succAboveEmb.trans (towerLabel (j := j) bounded)
  have hits (x : Fin (j+4)) : labels x ∈ Set.range (sem b) := by
    refine ⟨labels x,?_⟩
    rw [hb]
    change towerLabel bounded
      (if towerRead (towerLabel bounded (i.succAbove x)) = i then k
       else towerRead (towerLabel bounded (i.succAbove x))) =
      towerLabel bounded (i.succAbove x)
    rw [towerRead_label, ite_eq_right (Fin.succAbove_ne i x)]
  have low := historical_upper_erasure_rank_floor S hgen j bounded b labels hits
  have inside : b.val.range ≤ w.word.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨b.val x,congrArg (fun t : S.transitionMonoid => t.val x) hab⟩
  have same := Submodule.eq_of_le_of_finrank_le inside (w.rank.le.trans low)
  exact ⟨⟨b,different,hb,hbb,hpb,hbp,
    (congrArg (fun W : Submodule Z5 (Fin D → Z5) => Module.finrank Z5 W) same).trans w.rank,
    fun x hx => w.projects x (inside hx)⟩,same⟩

set_option maxHeartbeats 1400000 in
/-- The line preimage inside a tight rank-`11+2j` corner has dimension
`10+2j`, and a restricted rank-`9+2j` deletion is a codimension-one
projection on it. -/
theorem actual_upper_line_carrier_finrank (j : ℕ)
    (p : S.transitionMonoid) (hpRank : rnk(p)=11+2*j)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) :
    Module.finrank Z5 (actualFourLineCarrier S p l) = 10 + 2*j := by
  let N := actualForbiddenCommonKernel S p
  have dual := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (forbiddenRestrictionSpace S p.val.range)
  change Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) +
    Module.finrank Z5 N = Module.finrank Z5 p.val.range at dual
  have pRank : Module.finrank Z5 p.val.range = 11 + 2*j := hpRank
  have kernel : Module.finrank Z5 N = 9 + 2*j := by omega
  change Module.finrank Z5 (l.submodule.comap N.mkQ) = 10 + 2*j
  rw [finrank_preimage_of_surjective_linear_map (K := Z5) N.mkQ N.mkQ_surjective,
    l.finrank_submodule,N.ker_mkQ,kernel]
  omega

def actualUpperLineMergeRestrict (p : S.transitionMonoid) (j : ℕ) (bounded : j ≤ 4)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5))
    (w : ActualUpperLineMerge S j bounded p l i a) :
    Module.End Z5 (actualFourLineCarrier S p l) :=
  LinearMap.codRestrict (actualFourLineCarrier S p l)
    ((actualCornerImageAction S p w.word w.left).comp (actualFourLineCarrier S p l).subtype)
    (fun x => w.projects (actualCornerImageAction S p w.word w.left x.val)
      (LinearMap.mem_range_self w.word.val x.val.val))

theorem actual_upper_line_merge_restrict_value (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5))
    (w : ActualUpperLineMerge S j bounded p l i a) (x : actualFourLineCarrier S p l) :
    (actualUpperLineMergeRestrict S p j bounded l i a w x).val.val = w.word.val x.val.val := rfl

theorem actual_upper_line_merge_restrict_isIdempotent (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5))
    (w : ActualUpperLineMerge S j bounded p l i a) :
    IsIdempotentElem (actualUpperLineMergeRestrict S p j bounded l i a w) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun t : S.transitionMonoid => t.val x.val.val) w.idempotent

theorem actual_upper_line_merge_mem_restrict_range (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5))
    (w : ActualUpperLineMerge S j bounded p l i a) (x : actualFourLineCarrier S p l) :
    x ∈ (actualUpperLineMergeRestrict S p j bounded l i a w).range ↔ x.val.val ∈ w.word.val.range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact LinearMap.mem_range_self w.word.val y.val.val
  · intro hx
    refine ⟨x,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val w.idempotent)).mp hx

theorem actual_upper_line_merge_restrict_range_finrank (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5))
    (w : ActualUpperLineMerge S j bounded p l i a) :
    Module.finrank Z5 (actualUpperLineMergeRestrict S p j bounded l i a w).range = 9 + 2*j := by
  let V := p.val.range
  let M := actualFourLineCarrier S p l
  let W := w.word.val.range
  have insideV : W ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨w.word.val x,congrArg (fun t : S.transitionMonoid => t.val x) w.left⟩
  have insideM : W.comap V.subtype ≤ M := fun x hx => w.projects x hx
  have same : (actualUpperLineMergeRestrict S p j bounded l i a w).range =
      (W.comap V.subtype).comap M.subtype := by
    ext x
    exact actual_upper_line_merge_mem_restrict_range (S := S) (j := j) (bounded := bounded) (p := p) l i a w x
  rw [same,LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe insideM),
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe insideV)]
  exact w.rank

set_option maxHeartbeats 1200000 in
theorem actual_upper_line_merge_restrict_ker_finrank (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid) (hpRank : rnk(p)=11+2*j)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i a : Fin (j+5))
    (w : ActualUpperLineMerge S j bounded p l i a) :
    Module.finrank Z5 (actualUpperLineMergeRestrict S p j bounded l i a w).ker = 1 := by
  let T := actualUpperLineMergeRestrict S p j bounded l i a w
  have dim := LinearMap.finrank_range_add_finrank_ker (K := Z5)
    (V := actualFourLineCarrier S p l) (V₂ := actualFourLineCarrier S p l) T
  dsimp only [T] at dim
  rw [actual_upper_line_merge_restrict_range_finrank (S := S) (j := j) (bounded := bounded) (p := p) l i a w,
    actual_upper_line_carrier_finrank (S := S) (j := j) (p := p) hpRank dimTwo l] at dim
  omega

set_option maxHeartbeats 1700000 in
/-- Cross-source rank loss forces the first line-restricted kernel into the
second line-restricted image. -/
theorem actual_upper_line_merge_cross_source_kernel_le (j : ℕ) (bounded : j ≤ 4)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p) (hpRank : rnk(p)=11+2*j)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i dest k out : Fin (j+5)) (distinct : i ≠ k) (destAway : dest ≠ k)
    (a : ActualUpperLineMerge S j bounded p l i dest)
    (b : ActualUpperLineMerge S j bounded p l k out) :
    (actualUpperLineMergeRestrict S p j bounded l i dest a).ker ≤
      (actualUpperLineMergeRestrict S p j bounded l k out b).range := by
  let M := actualFourLineCarrier S p l
  let A : Module.End Z5 M := actualUpperLineMergeRestrict S p j bounded l i dest a
  let B : Module.End Z5 M := actualUpperLineMergeRestrict S p j bounded l k out b
  have drop : Module.finrank Z5 (a.word.val*b.word.val).range <
      Module.finrank Z5 b.word.val.range := by
    rw [b.rank]
    exact actual_tight_upper_erasure_cross_source_rank_drop S hgen j bounded p hp hpp hpRank
      i dest k out distinct destAway a.different b.different a.word b.word a.meaning b.meaning
      b.idempotent a.rank b.rank
  obtain ⟨x,hx,nz,kill⟩ := nonzero_killed_in_image_of_rank_drop a.word.val b.word.val drop
  have xInCorner : x ∈ p.val.range := by
    obtain ⟨y,hy⟩ := hx
    exact ⟨b.word.val y,(congrArg (fun t : S.transitionMonoid => t.val y) b.left).trans hy⟩
  let yp : p.val.range := ⟨x,xInCorner⟩
  let q : M := ⟨yp,b.projects yp hx⟩
  have qNZ : q ≠ 0 := by
    intro h
    exact nz (congrArg (fun y : M => y.val.val) h)
  have qA : q ∈ A.ker := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply Subtype.ext
    change (a.word.val q.val.val : Fin D → Z5) = 0
    exact kill
  have qB : q ∈ B.range := (actual_upper_line_merge_mem_restrict_range (S := S) (j := j) (bounded := bounded) (p := p) l k out b q).mpr hx
  have dim : Module.finrank Z5 A.ker = 1 :=
    actual_upper_line_merge_restrict_ker_finrank (S := S) (j := j) (bounded := bounded) (p := p) hpRank dimTwo l i dest a
  have span : A.ker = Submodule.span Z5 ({q} : Set M) :=
    eq_span_singleton_of_mem_of_finrank_eq_one (K := Z5) (V := M) dim qA qNZ
  change A.ker ≤ B.range
  rw [span,Submodule.span_singleton_le_iff_mem]
  exact qB

private theorem prefix_five_eq_towerMerge_last :
    prefixRetraction (by decide : 0 < 9) 5 =
      towerMerge (j := 1) (by decide : (1 : ℕ) ≤ 4) 5 0 := by
  funext x
  fin_cases x <;> decide

private theorem upper_projective_maps_comp_eq_self
    (p u v : S.transitionMonoid)
    (hpp : p*p=p) (pu : p*u=u) (pv : p*v=v) (vu : v*u=p)
    (hinjU : Function.Injective (actualForbiddenQuotientAction S p u pu))
    (hinjV : Function.Injective (actualForbiddenQuotientAction S p v pv))
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) :
    Projectivization.map (actualForbiddenQuotientAction S p v pv) hinjV
      (Projectivization.map (actualForbiddenQuotientAction S p u pu) hinjU l) = l := by
  apply Projectivization.submodule_injective
  rw [upper_projective_submodule_of_injective_linear_map,
    upper_projective_submodule_of_injective_linear_map,
    ← Submodule.map_comp,
    actualForbiddenQuotientAction_comp_eq_id S p v u hpp pv pu vu,
    Submodule.map_id]

/-- One occupied deletion source on a quotient line, in the tight upper
corner. -/
def actualUpperSourceSupportsLine (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i : Fin (j+5)) : Prop :=
  ∃ a : Fin (j+5), Nonempty (ActualUpperLineMerge S j bounded p l i a)

set_option maxHeartbeats 1200000 in
/-- Source incidence is equivariant in both directions under an actual
corner inverse pair. -/
theorem actual_upper_source_support_equivariant
    (j : ℕ) (bounded : j ≤ 4)
    (p u v : S.transitionMonoid) (g : Equiv.Perm (Fin (j+5)))
    (hu : sem u = towerPerm bounded g) (hv : sem v = towerPerm bounded g⁻¹)
    (hpp : p*p=p) (pu : p*u=u) (pv : p*v=v)
    (uv : u*v=p) (vu : v*u=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i : Fin (j+5)) :
    let inj := (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
    actualUpperSourceSupportsLine S j bounded p
      (Projectivization.map (actualForbiddenQuotientAction S p u pu) inj l) (g i) ↔
      actualUpperSourceSupportsLine S j bounded p l i := by
  let hU : Function.Injective (actualForbiddenQuotientAction S p u pu) :=
    (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
  let hV : Function.Injective (actualForbiddenQuotientAction S p v pv) :=
    (actualForbiddenQuotientUnit S p v u hpp pv pu vu uv).injective
  let lU := Projectivization.map (actualForbiddenQuotientAction S p u pu) hU l
  change actualUpperSourceSupportsLine S j bounded p lU (g i) ↔
    actualUpperSourceSupportsLine S j bounded p l i
  constructor
  · rintro ⟨a,⟨w⟩⟩
    have w' := actual_upper_line_merge_conjugate (S := S) (j := j) (bounded := bounded) p v u g⁻¹
      (by simpa only [inv_inv] using hv) hu pv pu vu uv hV lU (g i) a w
    refine ⟨g⁻¹ a,⟨?_⟩⟩
    have eqLine := upper_projective_maps_comp_eq_self (S := S) p u v hpp pu pv vu hU hV l
    have gi : g⁻¹ (g i) = i := g.symm_apply_apply i
    simpa only [lU,eqLine,gi] using w'
  · rintro ⟨a,⟨w⟩⟩
    exact ⟨g a,⟨actual_upper_line_merge_conjugate (S := S) (j := j) (bounded := bounded) p u v g hu hv pu pv uv vu hU l i a w⟩⟩

/-- One occupied source on a line supports every distinct target. -/
theorem actual_upper_source_has_every_target
    (j : ℕ) (bounded : j ≤ 4)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i k : Fin (j+5))
    (different : k ≠ i) (supported : actualUpperSourceSupportsLine S j bounded p l i) :
    Nonempty (ActualUpperLineMerge S j bounded p l i k) := by
  obtain ⟨t,⟨w⟩⟩ := supported
  obtain ⟨b,rangeEq⟩ := actual_upper_line_change_target_same_image (S := S) (j := j) (bounded := bounded) hgen p hp hpp l i t k different w
  exact ⟨b⟩

theorem six_source_incidence_all_of_at_most_four_lines
    {X : Type*} [Fintype X] (small : Fintype.card X ≤ 4)
    (support : X → Finset (Fin 6))
    (transfer : ∀ g : Equiv.Perm (Fin 6), ∀ x, ∃ y,
      support y = (support x).map g.toEmbedding)
    (x : X) (hasSource : (support x).Nonempty) : support x = Finset.univ := by
  classical
  by_contra hne
  have kpos : 1 ≤ (support x).card := Finset.card_pos.mpr hasSource
  have klt : (support x).card < 6 := by
    by_contra! hle
    have hsub : support x ⊆ Finset.univ := Finset.subset_univ _
    have heq : support x = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le hsub
      simpa using hle
    exact hne heq
  let k := (support x).card
  let S0 : Set.powersetCard (Fin 6) k := ⟨support x, rfl⟩
  have existsOnLine (T : Set.powersetCard (Fin 6) k) : ∃ y : X, support y = T.val := by
    have : MulAction.IsPretransitive (Equiv.Perm (Fin 6)) (Set.powersetCard (Fin 6) k) :=
      Set.powersetCard.isPretransitive
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 6)) S0 T
    obtain ⟨y, hy⟩ := transfer g x
    have hmap : (g • S0 : Set.powersetCard (Fin 6) k).val = (support x).map g.toEmbedding := by
      rw [Set.powersetCard.coe_smul]
      ext z
      simp only [Finset.smul_finset_def, Finset.mem_image, Finset.mem_map,
        Equiv.Perm.smul_def]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
    have hT : T.val = (support x).map g.toEmbedding := by
      have hv := congrArg Subtype.val hg
      rw [hmap] at hv
      exact hv.symm
    exact ⟨y, hy.trans hT.symm⟩
  let pick (T : Set.powersetCard (Fin 6) k) : X := (existsOnLine T).choose
  have pickSpec (T : Set.powersetCard (Fin 6) k) : support (pick T) = T.val :=
    (existsOnLine T).choose_spec
  have pickInj : Function.Injective pick := by
    intro T U h
    apply Subtype.ext
    rw [← pickSpec T, ← pickSpec U, h]
  have cardLe := Nat.card_le_card_of_injective pick pickInj
  have cardFamily : Nat.card (Set.powersetCard (Fin 6) k) = Nat.choose 6 k := by
    rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [cardFamily, Nat.card_eq_fintype_card] at cardLe
  have chooseLe : Nat.choose 6 k ≤ 4 := cardLe.trans small
  have kcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases kcases with h | h | h | h | h <;> rw [h] at chooseLe <;>
    norm_num [Nat.choose] at chooseLe

private theorem prefix_eq_towerMerge_last (j : ℕ) (bounded : j ≤ 4) :
    prefixRetraction (by decide : 0 < 9) (j+4) =
      towerMerge bounded (Fin.last (j+4)) 0 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    funext x <;> fin_cases x <;>
    simp [prefixRetraction, towerMerge, towerRead, towerLabel, Fin.last]

theorem upper_source_incidence_all_of_at_most_four_lines
    (j : ℕ) (bounded : j ≤ 4)
    {X : Type*} [Fintype X] (small : Fintype.card X ≤ 4)
    (support : X → Finset (Fin (j+5)))
    (transfer : ∀ g : Equiv.Perm (Fin (j+5)), ∀ x, ∃ y,
      support y = (support x).map g.toEmbedding)
    (x : X) (i0 : Fin (j+5)) (start : i0 ∈ support x) : support x = Finset.univ := by
  classical
  have hasSource : (support x).Nonempty := ⟨i0,start⟩
  by_contra hne
  have kpos : 1 ≤ (support x).card := Finset.card_pos.mpr hasSource
  have klt : (support x).card < j+5 := by
    by_contra! hle
    have hsub : support x ⊆ Finset.univ := Finset.subset_univ _
    have heq : support x = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le hsub
      simpa using hle
    exact hne heq
  let k := (support x).card
  let S0 : Set.powersetCard (Fin (j+5)) k := ⟨support x, rfl⟩
  have existsOnLine (T : Set.powersetCard (Fin (j+5)) k) : ∃ y : X, support y = T.val := by
    have : MulAction.IsPretransitive (Equiv.Perm (Fin (j+5))) (Set.powersetCard (Fin (j+5)) k) :=
      Set.powersetCard.isPretransitive
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin (j+5))) S0 T
    obtain ⟨y, hy⟩ := transfer g x
    have hmap : (g • S0 : Set.powersetCard (Fin (j+5)) k).val = (support x).map g.toEmbedding := by
      rw [Set.powersetCard.coe_smul]
      ext z
      simp only [Finset.smul_finset_def, Finset.mem_image, Finset.mem_map,
        Equiv.Perm.smul_def]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
    have hT : T.val = (support x).map g.toEmbedding := by
      have hv := congrArg Subtype.val hg
      rw [hmap] at hv
      exact hv.symm
    exact ⟨y, hy.trans hT.symm⟩
  let pick (T : Set.powersetCard (Fin (j+5)) k) : X := (existsOnLine T).choose
  have pickSpec (T : Set.powersetCard (Fin (j+5)) k) : support (pick T) = T.val :=
    (existsOnLine T).choose_spec
  have pickInj : Function.Injective pick := by
    intro T U h
    apply Subtype.ext
    rw [← pickSpec T, ← pickSpec U, h]
  have cardLe := Nat.card_le_card_of_injective pick pickInj
  have cardFamily : Nat.card (Set.powersetCard (Fin (j+5)) k) = Nat.choose (j+5) k := by
    rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [cardFamily, Nat.card_eq_fintype_card] at cardLe
  have chooseLe : Nat.choose (j+5) k ≤ 4 := cardLe.trans small
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with h | h | h | h | h | h | h | h <;>
    (try omega) <;>
    (rw [h] at chooseLe; norm_num [Nat.choose] at chooseLe)

set_option maxHeartbeats 4000000 in
/-- In a tight `(j+5)`-label rank-`11+2j` corner with `j ≥ 1`, the
two-dimensional forbidden quotient forces a single allowed line carrying
every directed rank-`9+2j` deletion. A full permutation-orbit count rules
out every proper nonempty source subset. -/
theorem actual_upper_all_merges_on_one_line
    (j : ℕ) (bounded : j ≤ 4) (hj : 1 ≤ j)
    (hLower : ∀ (a : S.transitionMonoid), sem a = prefixRetraction (by decide) (j+4) →
      a*a=a → rnk(a)=9+2*j →
      Module.finrank Z5 (forbiddenRestrictionSpace S a.val.range) ≤ 1)
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p)
    (hpRank : rnk(p)=11+2*j)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    ∃ l, actualAllowedLine S p l ∧ ∀ i k : Fin (j+5), k ≠ i →
      Nonempty (ActualUpperLineMerge S j bounded p l i k) := by
  classical
  let Q := ActualForbiddenQuotient S p
  let N := actualForbiddenCommonKernel S p
  let Good := {l : Projectivization Z5 Q // actualAllowedLine S p l}
  let : Finite Q := Finite.of_surjective N.mkQ N.mkQ_surjective
  let : Fintype Good := Fintype.ofFinite Good
  have small : Fintype.card Good ≤ 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact (actual_forbidden_plane_allowed_line_count S p dimTwo phi avoidPhi).2
  let prev : ℕ := j - 1
  have prevBound : prev ≤ 4 := by omega
  have hprev := exact_transformation_five_nine_tight_upper_prefix hgen hD S prev prevBound
  obtain ⟨q,hq,hqq,hqRank⟩ := hprev
  obtain ⟨a,ha,haa,pa,ap,rnkLe⟩ :=
    historical_nested_prefix_no_rank_increase S (prev+5) (j+5) (by omega) p q hp hq hpp
  let labels : Fin (prev+5) ↪ Fin 9 := Fin.castLEEmb (by omega)
  have present (i : Fin (prev+5)) : labels i ∈ Set.range (sem a) := by
    refine ⟨labels i,?_⟩
    rw [ha]
    exact ite_eq_left i.isLt
  have low := exact_transformation_five_nine_history_rank_profile_nineteen hgen S prev prevBound
    a labels present
  have haRank : rnk(a) = 9 + 2*j := by
    have hqR : rnk(q) = 11 + 2*prev := by
      simpa only [prev] using hqRank
    omega
  have lowerG : Module.finrank Z5 (forbiddenRestrictionSpace S a.val.range) ≤ 1 := by
    have hprevLen : prev+5 = j+4 := by omega
    have aPrefix : sem a = prefixRetraction (by decide) (j+4) := by
      simpa only [hprevLen] using ha
    have aRank : rnk(a) = 9 + 2*j := by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] using haRank
    exact hLower a aPrefix haa aRank
  obtain ⟨inside,l,allowed,image⟩ :=
    actual_nested_proportional_image_projects_to_allowed_line S p a pa lowerG phi avoidPhi
  let seed : ActualUpperLineMerge S j bounded p l (Fin.last (j+4)) 0 :=
    { word := a
      different := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_zero] at hv
        omega
      meaning := by
        rw [ha]
        have h : prev+5 = j+4 := by omega
        have hpEq := prefix_eq_towerMerge_last j bounded
        -- need compare prefixRetraction at j+4 vs prev+5 = j+4
        rw [show prev+5 = j+4 by omega]
        exact hpEq
      idempotent := haa
      left := pa
      right := ap
      rank := by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using haRank
      projects := by
        intro x hx
        rw [← image]
        exact ⟨⟨x.val,hx⟩,rfl⟩ }
  let support (x : Good) : Finset (Fin (j+5)) :=
    Finset.univ.filter fun i => actualUpperSourceSupportsLine S j bounded p x.val i
  have memSupport (x : Good) (i : Fin (j+5)) :
      i ∈ support x ↔ actualUpperSourceSupportsLine S j bounded p x.val i := by
    simp [support]
  have transfer (g : Equiv.Perm (Fin (j+5))) (x : Good) :
      ∃ y : Good, support y = (support x).map g.toEmbedding := by
    obtain ⟨u,v,hu,hv,pu,up,pv,vp,uv,vu⟩ :=
      historical_tight_upper_prefix_permutation_unit S hgen j bounded p hp hpp hpRank g
    have hu' : sem u = towerPerm bounded g :=
      hu.trans (towerPermutation_eq bounded g)
    have hv' : sem v = towerPerm bounded g⁻¹ :=
      hv.trans (towerPermutation_eq bounded g⁻¹)
    let hU : Function.Injective (actualForbiddenQuotientAction S p u pu) :=
      (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
    let y : Good := ⟨Projectivization.map (actualForbiddenQuotientAction S p u pu) hU x.val,
      actual_forbidden_quotient_action_maps_allowed_lines S p u pu hU x.val x.prop⟩
    refine ⟨y,?_⟩
    have equivariance (i : Fin (j+5)) :=
      actual_upper_source_support_equivariant (S := S) (j := j) (bounded := bounded) p u v g hu' hv'
        hpp pu pv uv vu x.val i
    ext i
    rw [memSupport,Finset.mem_map]
    constructor
    · intro hi
      refine ⟨g.symm i,(memSupport x _).mpr ((equivariance _).mp ?_),g.apply_symm_apply i⟩
      rw [Equiv.apply_symm_apply]
      exact hi
    · rintro ⟨t,ht,rfl⟩
      exact (equivariance t).mpr ((memSupport x t).mp ht)
  let line : Good := ⟨l,allowed⟩
  have start : actualUpperSourceSupportsLine S j bounded p l (Fin.last (j+4)) := ⟨0,⟨seed⟩⟩
  have all := upper_source_incidence_all_of_at_most_four_lines j bounded small support transfer line
    (Fin.last (j+4)) ((memSupport line _).mpr start)
  refine ⟨l,allowed,fun i k ne => ?_⟩
  exact actual_upper_source_has_every_target (S := S) j bounded hgen p hp hpp l i k ne
    ((memSupport line i).mp (by rw [all]; exact Finset.mem_univ i))


private theorem actual_upper_line_merge_constant_meaning
    (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i a r : Fin (j+5)) (w : ActualUpperLineMerge S j bounded p l i a)
    (u : S.transitionMonoid)
    (hu : sem u = Function.const (Fin 9) (towerLabel bounded r)) :
    sem (w.word * u) =
      Function.const (Fin 9) (towerLabel bounded (if r = i then a else r)) := by
  rw [map_mul,w.meaning]
  exact tower_merge_constant_meaning (S := S) (j := j) (bounded := bounded) i a r u hu

private theorem actual_upper_line_source_coordinate_guard
    (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i a : Fin (j+5)) (w : ActualUpperLineMerge S j bounded p l i a)
    (form : actualFourLineCarrier S p l →ₗ[Z5] Z5)
    (hker : form.ker = (actualUpperLineMergeRestrict S p j bounded l i a w).range)
    (x : actualFourLineCarrier S p l) (u : S.transitionMonoid)
    (state : u.val S.initial = x.val.val)
    (hasSource : towerLabel bounded i ∈ Set.range (sem u)) :
    form x ≠ 0 := by
  intro zero
  have inRange : x ∈ (actualUpperLineMergeRestrict S p j bounded l i a w).range := by
    rw [← hker]
    exact LinearMap.mem_ker.mpr zero
  have fixed :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (actual_upper_line_merge_restrict_isIdempotent (S := S) (j := j) (bounded := bounded) p l i a w)).mp inRange
  have eval : (w.word*u).val S.initial = u.val S.initial := by
    change w.word.val (u.val S.initial) = u.val S.initial
    rw [state]
    exact congrArg (fun y : actualFourLineCarrier S p l => y.val.val) fixed
  have sound := S.transitionMeaning_eq_of_state_eq Function.injective_id eval
  obtain ⟨z,hz⟩ := hasSource
  have atZ := congrFun sound z
  have localFixed : sem w.word (towerLabel bounded i) = towerLabel bounded i := by
    rw [map_mul] at atZ
    change sem w.word (sem u z) = sem u z at atZ
    rwa [hz] at atZ
  rw [w.meaning] at localFixed
  change towerLabel bounded
    (if towerRead (towerLabel bounded i) = i then a
      else towerRead (towerLabel bounded i)) = towerLabel bounded i at localFixed
  rw [towerRead_label,ite_eq_left rfl] at localFixed
  exact w.different ((towerLabel bounded).injective localFixed)

set_option maxHeartbeats 1800000 in
/-- Real common-line deletions on a tight upper corner use one covector per
source. Each directed deletion clears its source, transfers a nonzero
multiple to its destination, and preserves every uninvolved coordinate. -/
theorem actual_upper_line_merge_coordinates
    (j : ℕ) (bounded : j ≤ 4)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p)
    (hpRank : rnk(p)=11+2*j)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (target : Fin (j+5) → Fin (j+5))
    (base : ∀ i, ActualUpperLineMerge S j bounded p l i (target i)) :
    let M := actualFourLineCarrier S p l
    ∃ form : Fin (j+5) → (M →ₗ[Z5] Z5),
      (∀ i, (form i).ker =
        (actualUpperLineMergeRestrict S p j bounded l i (target i) (base i)).range) ∧
      (∀ (x : M) (u : S.transitionMonoid), u.val S.initial = x.val.val →
        ∀ i, towerLabel bounded i ∈ Set.range (sem u) → form i x ≠ 0) ∧
      ∀ (i k : Fin (j+5)), k ≠ i →
        ∃ (a : ActualUpperLineMerge S j bounded p l i k) (gain : Z5),
          let act := actualUpperLineMergeRestrict S p j bounded l i k a
          act.range = (actualUpperLineMergeRestrict S p j bounded l i (target i) (base i)).range ∧
          gain ≠ 0 ∧
          (∀ x, form i (act x) = 0) ∧
          (∀ x, form k (act x) = form k x + gain * form i x) ∧
          (∀ x q, q ≠ i → q ≠ k → form q (act x) = form q x) := by
  classical
  let M := actualFourLineCarrier S p l
  let erase (i : Fin (j+5)) : Module.End Z5 M :=
    actualUpperLineMergeRestrict S p j bounded l i (target i) (base i)
  let choice (i k : Fin (j+5)) (ne : k ≠ i) :=
    actual_upper_line_change_target_same_image (S := S) (j := j) (bounded := bounded)
      hgen p hp hpp l i (target i) k ne (base i)
  let word (i k : Fin (j+5)) (ne : k ≠ i) := (choice i k ne).choose
  let action (i k : Fin (j+5)) (ne : k ≠ i) : Module.End Z5 M :=
    actualUpperLineMergeRestrict S p j bounded l i k (word i k ne)
  have eraseIdem (i : Fin (j+5)) : IsIdempotentElem (erase i) :=
    actual_upper_line_merge_restrict_isIdempotent (S := S) (j := j) (bounded := bounded) p l i (target i) (base i)
  have one (i : Fin (j+5)) : Module.finrank Z5 (erase i).ker = 1 :=
    actual_upper_line_merge_restrict_ker_finrank (j := j) (bounded := bounded) S p hpRank dimTwo l
      i (target i) (base i)
  have actIdem (i k : Fin (j+5)) (ne : k ≠ i) : IsIdempotentElem (action i k ne) :=
    actual_upper_line_merge_restrict_isIdempotent (S := S) (j := j) (bounded := bounded) p l i k (word i k ne)
  have same (i k : Fin (j+5)) (ne : k ≠ i) : (action i k ne).range = (erase i).range := by
    ext x
    change x ∈ (actualUpperLineMergeRestrict S p j bounded l i k (word i k ne)).range ↔
      x ∈ (actualUpperLineMergeRestrict S p j bounded l i (target i) (base i)).range
    rw [actual_upper_line_merge_mem_restrict_range,actual_upper_line_merge_mem_restrict_range]
    have images : (word i k ne).word.val.range = (base i).word.val.range := (choice i k ne).choose_spec
    rw [images]
  have incidence (i k : Fin (j+5)) (ne : k ≠ i) (q : Fin (j+5)) (qi : q ≠ i) (qk : q ≠ k) :
      (action i k ne).ker ≤ (erase q).range :=
    actual_upper_line_merge_cross_source_kernel_le (j := j) (bounded := bounded) S hgen p hp hpp
      hpRank dimTwo l i k q (target q) qi.symm qk.symm (word i k ne) (base q)
  let coordinateProof :=
    @rank_one_directed_merge_coordinates (Fin (j+5)) M inferInstance inferInstance inferInstance
      erase action
  obtain ⟨form,gain,kernels,formula⟩ := coordinateProof eraseIdem one actIdem same incidence
  have guard (x : M) (u : S.transitionMonoid) (state : u.val S.initial = x.val.val)
      (i : Fin (j+5)) (contains : towerLabel bounded i ∈ Set.range (sem u)) :
      form i x ≠ 0 :=
    actual_upper_line_source_coordinate_guard (S := S) (j := j) (bounded := bounded) p l i (target i) (base i) (form i)
      (kernels i) x u state contains
  refine ⟨form,kernels,guard,?_⟩
  intro i k ne
  obtain ⟨clear,add,keep⟩ := formula i k ne
  refine ⟨word i k ne,gain i k ne,same i k ne,?_,clear,add,keep⟩
  obtain ⟨raw,constI⟩ := S.transitionMeaning_surjective hgen Function.injective_id
    (Function.const (Fin 9) (towerLabel bounded i))
  let seed := (base k).word * raw
  have mSeed : sem seed = Function.const (Fin 9) (towerLabel bounded i) := by
    have h := actual_upper_line_merge_constant_meaning (S := S) (j := j) (bounded := bounded) p l k (target k) i (base k) raw constI
    simpa only [seed,ite_eq_right ne.symm] using h
  have hit : seed.val S.initial ∈ (base k).word.val.range :=
    LinearMap.mem_range_self (base k).word.val (raw.val S.initial)
  have corner : seed.val S.initial ∈ p.val.range := by
    refine ⟨seed.val S.initial,?_⟩
    have held := congrArg (fun t : S.transitionMonoid => t.val (raw.val S.initial)) (base k).left
    exact held
  let inside : p.val.range := ⟨seed.val S.initial,corner⟩
  let x : M := ⟨inside,(base k).projects inside hit⟩
  have absent : form k x = 0 := by
    apply LinearMap.mem_ker.mp
    rw [kernels]
    exact (actual_upper_line_merge_mem_restrict_range (S := S) (j := j) (bounded := bounded) p l k (target k) (base k) x).mpr hit
  let moved := (word i k ne).word * seed
  have mTarget : sem moved = Function.const (Fin 9) (towerLabel bounded k) := by
    have h := actual_upper_line_merge_constant_meaning (S := S) (j := j) (bounded := bounded) p l i k i (word i k ne) seed mSeed
    rw [show (if i = i then k else i) = k from ite_eq_left rfl] at h
    exact h
  have targetPresent : towerLabel bounded k ∈ Set.range (sem moved) := by
    refine ⟨0,?_⟩
    rw [mTarget]
    rfl
  have targetNZ := guard (action i k ne x) moved rfl k targetPresent
  intro zero
  exact targetNZ (by rw [add x,absent,zero,zero_mul,zero_add])

set_option maxHeartbeats 1700000 in
/-- Actual constant words isolate one coordinate at a time on the upper
line carrier. Repeatedly merging every other label into the retained label
clears the other coordinates while keeping the constant semantics. -/
theorem actual_upper_line_constant_coordinate_axes
    (j : ℕ) (bounded : j ≤ 4) (hj : 1 ≤ j)
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin (j+5) → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (move : ∀ i k : Fin (j+5), k ≠ i → ActualUpperLineMerge S j bounded p l i k)
    (clear : ∀ i k (ne : k ≠ i) x,
      form i (actualUpperLineMergeRestrict S p j bounded l i k (move i k ne) x) = 0)
    (keep : ∀ i k (ne : k ≠ i) x q, q ≠ i → q ≠ k →
      form q (actualUpperLineMergeRestrict S p j bounded l i k (move i k ne) x) = form q x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (u : S.transitionMonoid),
      u.val S.initial = x.val.val →
      ∀ i, towerLabel bounded i ∈ Set.range (sem u) → form i x ≠ 0)
    (r : Fin (j+5)) :
    ∃ (x : actualFourLineCarrier S p l) (u : S.transitionMonoid),
      u.val S.initial = x.val.val ∧
      sem u = Function.const (Fin 9) (towerLabel bounded r) ∧
      form r x ≠ 0 ∧ ∀ k, k ≠ r → form k x = 0 := by
  classical
  let M := actualFourLineCarrier S p l
  obtain ⟨t,nt⟩ : ∃ t : Fin (j+5), t ≠ r := by
    by_cases hr : r = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hr]
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero] at hv
      omega
    · exact ⟨0, fun h => hr h.symm⟩
  obtain ⟨raw,constR⟩ := S.transitionMeaning_surjective hgen Function.injective_id
    (Function.const (Fin 9) (towerLabel bounded r))
  let initialMove := move t r nt.symm
  let seed := initialMove.word * raw
  have seedMeaning : sem seed = Function.const (Fin 9) (towerLabel bounded r) := by
    have h := actual_upper_line_merge_constant_meaning (S := S) (j := j) (bounded := bounded) p l t r r initialMove raw constR
    simpa only [seed,ite_self] using h
  have hit : seed.val S.initial ∈ initialMove.word.val.range :=
    LinearMap.mem_range_self initialMove.word.val (raw.val S.initial)
  have corner : seed.val S.initial ∈ p.val.range := by
    refine ⟨seed.val S.initial,?_⟩
    exact congrArg (fun u : S.transitionMonoid => u.val (raw.val S.initial)) initialMove.left
  let inside : p.val.range := ⟨seed.val S.initial,corner⟩
  let head : M := ⟨inside,initialMove.projects inside hit⟩
  have sweep (s : Finset (Fin (j+5))) (notR : r ∉ s) :
      ∃ (x : M) (u : S.transitionMonoid), u.val S.initial = x.val.val ∧
        sem u = Function.const (Fin 9) (towerLabel bounded r) ∧
        ∀ q ∈ s, form q x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨head,seed,rfl,seedMeaning,by simp⟩
    | @insert i s fresh previous =>
      have ri : r ≠ i := fun h => notR (Finset.mem_insert.mpr (Or.inl h))
      have excludesR : r ∉ s := fun h => notR (Finset.mem_insert.mpr (Or.inr h))
      obtain ⟨x,u,state,meaning,zero⟩ := previous excludesR
      let merge := move i r ri
      let next := actualUpperLineMergeRestrict S p j bounded l i r merge x
      refine ⟨next,merge.word*u,?_,?_,?_⟩
      · change merge.word.val (u.val S.initial) = next.val.val
        rw [state]
        rfl
      · rw [actual_upper_line_merge_constant_meaning (S := S) (j := j) (bounded := bounded) p l i r r merge u meaning,ite_self]
      · intro q mem
        rcases Finset.mem_insert.mp mem with same | prior
        · subst q
          exact clear i r ri x
        · have qi : q ≠ i := fun h => fresh (h ▸ prior)
          have qr : q ≠ r := fun h => excludesR (h ▸ prior)
          exact (keep i r ri x q qi qr).trans (zero q prior)
  obtain ⟨x,u,state,meaning,zero⟩ := sweep (Finset.univ.erase r) (Finset.notMem_erase _ _)
  have present : towerLabel bounded r ∈ Set.range (sem u) := by
    refine ⟨0,?_⟩
    rw [meaning]
    rfl
  refine ⟨x,u,state,meaning,guard x u state r present,?_⟩
  intro q different
  exact zero q (Finset.mem_erase.mpr ⟨different,Finset.mem_univ q⟩)

private theorem actual_upper_line_merge_changes_present_label
    (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i a r : Fin (j+5)) (w : ActualUpperLineMerge S j bounded p l i a)
    (u : S.transitionMonoid)
    (present : towerLabel bounded r ∈ Set.range (sem u)) :
    towerLabel bounded (if r = i then a else r) ∈
      Set.range (sem (w.word*u)) := by
  obtain ⟨x,hx⟩ := present
  refine ⟨x,?_⟩
  rw [map_mul]
  change sem w.word (sem u x) = _
  rw [hx,w.meaning]
  change towerLabel bounded
    (if towerRead (towerLabel bounded r) = i then a
      else towerRead (towerLabel bounded r)) = _
  rw [towerRead_label]

private def actualUpperLineCarrierLiftLinear
    (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i a : Fin (j+5)) (w : ActualUpperLineMerge S j bounded p l i a) :
    w.word.val.range →ₗ[Z5] actualFourLineCarrier S p l := by
  have inside : w.word.val.range ≤ p.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨w.word.val x,congrArg (fun t : S.transitionMonoid => t.val x) w.left⟩
  exact LinearMap.codRestrict (actualFourLineCarrier S p l) (Submodule.inclusion inside)
    (fun x => w.projects (Submodule.inclusion inside x) x.prop)

private theorem actual_upper_line_lift_val
    (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i a : Fin (j+5)) (w : ActualUpperLineMerge S j bounded p l i a)
    (x : w.word.val.range) :
    (actualUpperLineCarrierLiftLinear (S := S) (j := j) (bounded := bounded) p l i a w x).val.val = x.val := rfl

private theorem upper_fiveLeaf_ne_sink (j : ℕ) (bounded : j ≤ 4) (hj : 1 ≤ j)
    (i : Fin 5) :
    (⟨i.val, by omega⟩ : Fin (j+5)) ≠ Fin.last (j+4) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_last] at hv
  omega

private abbrev upperFiveLeaf (j : ℕ) (bounded : j ≤ 4) (hj : 1 ≤ j) :
    Fin 5 ↪ Fin (j+5) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i k h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem upper_five_leaf_label (j : ℕ) (bounded : j ≤ 4) (hj : 1 ≤ j) (i : Fin 5) :
    towerLabel bounded (upperFiveLeaf j bounded hj i) =
      historicalPrefixLabel (by decide : 5 ≤ 9) i := rfl

set_option maxHeartbeats 2200000 in
/-- From a full-leaf state in the sink deletion image, successive mergers of
the five selected leaves send any nonempty subset into the sink. Its final
nonempty sink coordinate equals the corresponding subset sum, so the five
weights are zero-sum-free. -/
theorem actual_upper_line_five_weights_are_zero_sum_free
    (j : ℕ) (bounded : j ≤ 4)
    (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin (j+5) → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (sink : Fin (j+5))
    (leaf : Fin 5 ↪ Fin (j+5))
    (move : ∀ i : Fin 5, ActualUpperLineMerge S j bounded p l (leaf i) sink)
    (scale : Fin 5 → Z5)
    (adds : ∀ (i : Fin 5) x, form sink
      (actualUpperLineMergeRestrict S p j bounded l (leaf i) sink (move i) x) =
      form sink x + scale i * form (leaf i) x)
    (keeps : ∀ (i k : Fin 5) x, k ≠ i →
      form (leaf k) (actualUpperLineMergeRestrict S p j bounded l (leaf i) sink (move i) x) =
        form (leaf k) x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (u : S.transitionMonoid),
      u.val S.initial = x.val.val → ∀ i, towerLabel bounded i ∈ Set.range (sem u) → form i x ≠ 0)
    (x : actualFourLineCarrier S p l) (u : S.transitionMonoid)
    (state : u.val S.initial = x.val.val) (zeroSink : form sink x = 0)
    (full : ∀ i : Fin 5, towerLabel bounded (leaf i) ∈ Set.range (sem u)) :
    HistoricalZeroSumFreeWeights (fun i => scale i * form (leaf i) x) := by
  classical
  let M := actualFourLineCarrier S p l
  let present (v : S.transitionMonoid) (r : Fin (j+5)) : Prop :=
    towerLabel bounded r ∈ Set.range (sem v)
  let weights (i : Fin 5) := scale i * form (leaf i) x
  have sweep (s : Finset (Fin 5)) :
      ∃ (y : M) (v : S.transitionMonoid), v.val S.initial = y.val.val ∧
        form sink y = ∑ i ∈ s, weights i ∧
        (∀ k, k ∉ s → form (leaf k) y = form (leaf k) x ∧ present v (leaf k)) ∧
        (s.Nonempty → present v sink) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,u,state,by simp [zeroSink],fun k _ => ⟨rfl,full k⟩,by simp⟩
    | @insert i s fresh previous =>
      obtain ⟨y,v,aligned,total,remaining,_⟩ := previous
      let deletion := move i
      let next := actualUpperLineMergeRestrict S p j bounded l (leaf i) sink deletion y
      let word := deletion.word * v
      have alignedNext : word.val S.initial = next.val.val := by
        change deletion.word.val (v.val S.initial) = next.val.val
        rw [aligned]
        rfl
      obtain ⟨iValue,iPresent⟩ := remaining i fresh
      have reachesSink : present word sink := by
        have h := actual_upper_line_merge_changes_present_label (S := S) (j := j) (bounded := bounded) p l (leaf i) sink
          (leaf i) deletion v iPresent
        have hif : (if leaf i = leaf i then sink else leaf i) = sink := ite_eq_left rfl
        rw [hif] at h
        exact h
      refine ⟨next,word,alignedNext,?_,?_,fun _ => reachesSink⟩
      · change form sink
          (actualUpperLineMergeRestrict S p j bounded l (leaf i) sink (move i) y) =
          ∑ k ∈ insert i s, weights k
        rw [adds i y,total,iValue,Finset.sum_insert fresh]
        change (∑ k ∈ s, weights k) + weights i = weights i + _
        exact add_comm _ _
      · intro k outside
        have different : k ≠ i := fun h => outside (Finset.mem_insert.mpr (Or.inl h))
        have previouslyOutside : k ∉ s := fun h => outside (Finset.mem_insert.mpr (Or.inr h))
        obtain ⟨kValue,kPresent⟩ := remaining k previouslyOutside
        refine ⟨(keeps i k y different).trans kValue,?_⟩
        have h := actual_upper_line_merge_changes_present_label (S := S) (j := j) (bounded := bounded) p l (leaf i) sink
          (leaf k) deletion v kPresent
        have hif : (if leaf k = leaf i then sink else leaf k) = leaf k :=
          ite_eq_right (leaf.injective.ne different)
        rw [hif] at h
        exact h
  intro s nonempty
  obtain ⟨y,v,aligned,total,_,reachesSink⟩ := sweep s
  rw [← total]
  exact guard y v aligned sink (reachesSink nonempty)

set_option maxHeartbeats 2200000 in
/-- The exactly two-dimensional forbidden branch at a tight `(j+5)`-label
rank-`11+2j` corner is impossible for `j ≥ 1`: common-line coordinates
produce five zero-sum-free leaf weights, contradicting the five-element
group pigeonhole. -/
theorem actual_upper_excludes_two_dim_forbidden
    (j : ℕ) (bounded : j ≤ 4) (hj : 1 ≤ j)
    (hLower : ∀ (a : S.transitionMonoid), sem a = prefixRetraction (by decide) (j+4) →
      a*a=a → rnk(a)=9+2*j →
      Module.finrank Z5 (forbiddenRestrictionSpace S a.val.range) ≤ 1)
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) (j+5)) (hpp : p*p=p)
    (hpRank : rnk(p)=11+2*j)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    False := by
  classical
  obtain ⟨l,_,onLine⟩ :=
    actual_upper_all_merges_on_one_line (S := S) (j := j) (bounded := bounded) hj hLower hgen hD p hp hpp hpRank dimTwo phi avoidPhi
  let alt (i : Fin (j+5)) : Fin (j+5) := if i = 0 then 1 else 0
  have different (i : Fin (j+5)) : alt i ≠ i := by
    intro hi
    by_cases h0 : i = 0
    · subst i
      have hv := congrArg Fin.val hi
      simp [alt] at hv
    · have hv := congrArg Fin.val hi
      have hval : (alt i).val = 0 := by simp [alt, h0]
      have hival : i.val = 0 := by omega
      exact h0 (Fin.ext (by simpa using hival))
  let base (i : Fin (j+5)) : ActualUpperLineMerge S j bounded p l i (alt i) :=
    (onLine i (alt i) (different i)).some
  obtain ⟨form,kernels,guard,actions⟩ :=
    actual_upper_line_merge_coordinates (S := S) j bounded hgen p hp hpp hpRank dimTwo l alt base
  choose move gain same gainNZ clear add keep using actions
  let sink : Fin (j+5) := Fin.last (j+4)
  let leaf : Fin 5 ↪ Fin (j+5) := upperFiveLeaf j bounded hj
  have leafNe (i : Fin 5) : leaf i ≠ sink :=
    upper_fiveLeaf_ne_sink j bounded hj i
  let leafMove (i : Fin 5) : ActualUpperLineMerge S j bounded p l (leaf i) sink :=
    move (leaf i) sink (leafNe i).symm
  let scale (i : Fin 5) : Z5 := gain (leaf i) sink (leafNe i).symm
  let seed : ActualUpperLineMerge S j bounded p l sink (alt sink) := base sink
  have altSink : alt sink = 0 := by
    change (if Fin.last (j+4) = 0 then (1 : Fin (j+5)) else 0) = 0
    have hne : Fin.last (j+4) ≠ (0 : Fin (j+5)) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_zero] at hv
      omega
    rw [ite_eq_right hne]
  have seedSemantic : sem seed.word = prefixRetraction (by decide : 0 < 9) (j+4) := by
    rw [seed.meaning, altSink]
    exact (prefix_eq_towerMerge_last j bounded).symm
  have fixFull : sem seed.word * prefixRetraction (by decide : 0 < 9) (j+4) =
      prefixRetraction (by decide : 0 < 9) (j+4) := by
    rw [seedSemantic]
    exact prefixRetraction_idempotent (by decide : 0 < 9) (j+4)
  obtain ⟨xReach,hxReach⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    seed.word (prefixRetraction (by decide : 0 < 9) (j+4)) fixFull
  have xMeaning := hxReach
  have xp' : xReach.val.val ∈ p.val.range := by
    obtain ⟨z, hz⟩ := xReach.val.prop
    refine ⟨seed.word.val z, ?_⟩
    have hleft : p.val (seed.word.val z) = seed.word.val z := by
      have h := congrArg (fun t : S.transitionMonoid => t.val z) seed.left
      change p.val (seed.word.val z) = seed.word.val z at h
      exact h
    exact hleft.trans hz
  let inside : p.val.range := ⟨xReach.val.val,xp'⟩
  let y : actualFourLineCarrier S p l := ⟨inside,seed.projects inside xReach.val.prop⟩
  have yVal : y.val.val = xReach.val.val := rfl
  have zeroSink : form sink y = 0 := by
    apply LinearMap.mem_ker.mp
    rw [kernels sink]
    exact (actual_upper_line_merge_mem_restrict_range (S := S) (j := j) (bounded := bounded) p l sink (alt sink) seed y).mpr
      xReach.val.prop
  let w : S.transitionMonoid := xReach.prop.choose
  have aligned : w.val S.initial = y.val.val := xReach.prop.choose_spec.trans yVal.symm
  have meaningW : sem w = prefixRetraction (by decide : 0 < 9) (j+4) := by
    have hm := S.reachedMeaning_eq_of_actual_state Function.injective_id xReach w xReach.prop.choose_spec
    exact hm.symm.trans xMeaning
  have full : ∀ i : Fin 5, towerLabel bounded (leaf i) ∈ Set.range (sem w) := by
    intro i
    let q : Fin 9 := ⟨i.val, by omega⟩
    refine ⟨q,?_⟩
    rw [meaningW]
    have hlt : q.val < j+4 := by
      dsimp [q]
      have := i.isLt
      omega
    have hfix : prefixRetraction (by decide : 0 < 9) (j+4) q = q := by
      simp [prefixRetraction, hlt]
    rw [hfix]
    apply Fin.ext
    rfl
  have hw := actual_upper_line_five_weights_are_zero_sum_free (S := S) (j := j) (bounded := bounded)
    p l form sink leaf leafMove scale
    (fun i z => add (leaf i) sink (leafNe i).symm z)
    (fun i k z ne =>
      keep (leaf i) sink (leafNe i).symm z (leaf k) (leaf.injective.ne ne) (leafNe k))
    guard y w aligned zeroSink full
  obtain ⟨leaves, hnon, hsum⟩ :=
    finite_addCommGroup_exists_nonempty_zero_sum
      (fun i => scale i * form (leaf i) y) (by simp [ZMod.card])
  exact hw leaves hnon hsum

/-- At a tight five-label rank-eleven corner, the forbidden restriction space
has dimension at most one. -/
theorem historical_rank_eleven_forbidden_restriction_finrank_le_one_of_tight
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 5) (hpp : p*p=p) (hp11 : rnk(p)=11)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 :=
  historical_rank_eleven_forbidden_restriction_finrank_le_one S hgen hD p hp hpp hp11 phi avoidPhi

/-- Induction over tight upper corners: the rank-13 six-label restriction is
at most one, then each larger tight corner inherits at most one. -/
theorem historical_rank_thirteen_forbidden_restriction_finrank_le_one
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 6) (hpp : p*p=p) (rank : rnk(p)=13)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoid : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 := by
  have upper := historical_rank_thirteen_forbidden_restriction_finrank_le_two S hgen hD p hp hpp rank phi avoid
  by_contra! above
  have exactTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2 := by omega
  exact actual_upper_excludes_two_dim_forbidden (S := S) 1 (by decide) (by decide)
    (fun a ha haa haRank => by
      have ha11 : rnk(a) = 11 := by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] using haRank
      exact historical_rank_eleven_forbidden_restriction_finrank_le_one S hgen hD a ha haa ha11
        phi avoid)
    hgen hD p hp hpp rank exactTwo phi avoid

/-- At a tight seven-label rank-fifteen corner, the forbidden restriction
space has dimension at most one. -/
theorem historical_rank_fifteen_forbidden_restriction_finrank_le_one
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 7) (hpp : p*p=p) (rank : rnk(p)=15)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoid : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 := by
  have upper := historical_adjacent_forbidden_le_two S hgen hD 1 p hp hpp rank phi avoid
    (fun a ha haa ar => historical_rank_thirteen_forbidden_restriction_finrank_le_one S hgen hD a
      ha haa ar phi avoid)
  by_contra! above
  have exactTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2 := by omega
  exact actual_upper_excludes_two_dim_forbidden (S := S) 2 (by decide) (by decide)
    (fun a ha haa haRank => by
      have ha13 : rnk(a) = 13 := by
        omega
      have ha7 : sem a = prefixRetraction (by decide) 6 := by
        simpa only [show 2 + 4 = 6 by omega] using ha
      exact historical_rank_thirteen_forbidden_restriction_finrank_le_one S hgen hD a ha7 haa ha13
        phi avoid)
    hgen hD p hp hpp rank exactTwo phi avoid

/-- At a tight eight-label rank-seventeen corner, the forbidden restriction
space has dimension at most one. -/
theorem historical_rank_seventeen_forbidden_restriction_finrank_le_one
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 8) (hpp : p*p=p) (rank : rnk(p)=17)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoid : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 := by
  have upper := historical_adjacent_forbidden_le_two S hgen hD 2 p hp hpp rank phi avoid
    (fun a ha haa ar => by
      have ha15 : rnk(a) = 15 := by
        have := ar
        norm_num at this
        exact this
      have ha7 : sem a = prefixRetraction (by decide) 7 := by
        have hval : (2 : Fin 4).val = 2 := by decide
        simpa only [hval, show 2 + 5 = 7 by omega] using ha
      exact historical_rank_fifteen_forbidden_restriction_finrank_le_one S hgen hD a ha7 haa ha15
        phi avoid)
  by_contra! above
  have exactTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2 := by omega
  exact actual_upper_excludes_two_dim_forbidden (S := S) 3 (by decide) (by decide)
    (fun a ha haa haRank => by
      have ha15 : rnk(a) = 15 := by
        have := haRank
        norm_num at this
        exact this
      have ha7 : sem a = prefixRetraction (by decide) 7 := by
        have hval : (3 : Fin 4).val = 3 := by decide
        simpa only [hval, show 3 + 4 = 7 by omega] using ha
      exact historical_rank_fifteen_forbidden_restriction_finrank_le_one S hgen hD a ha7 haa ha15
        phi avoid)
    hgen hD p hp hpp rank exactTwo phi avoid

/-- At a tight nine-label rank-nineteen corner, the forbidden restriction
space has dimension at most one. -/
theorem historical_rank_nineteen_forbidden_restriction_finrank_le_one
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 9) (hpp : p*p=p) (rank : rnk(p)=19)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoid : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 := by
  have upper := historical_adjacent_forbidden_le_two S hgen hD 3 p hp hpp rank phi avoid
    (fun a ha haa ar => by
      have ha17 : rnk(a) = 17 := by
        have := ar
        norm_num at this
        exact this
      have ha8 : sem a = prefixRetraction (by decide) 8 := by
        have hval : (3 : Fin 4).val = 3 := by decide
        simpa only [hval, show 3 + 5 = 8 by omega] using ha
      exact historical_rank_seventeen_forbidden_restriction_finrank_le_one S hgen hD a ha8 haa ha17
        phi avoid)
  by_contra! above
  have exactTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2 := by omega
  exact actual_upper_excludes_two_dim_forbidden (S := S) 4 (by decide) (by decide)
    (fun a ha haa haRank => by
      have ha17 : rnk(a) = 17 := by
        have := haRank
        norm_num at this
        exact this
      have ha8 : sem a = prefixRetraction (by decide) 8 := by
        simpa using ha
      exact historical_rank_seventeen_forbidden_restriction_finrank_le_one S hgen hD a ha8 haa ha17
        phi avoid)
    hgen hD p hp hpp rank exactTwo phi avoid

end UpperLine

private theorem upper_dual_restriction_proportional
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) (hW : Module.finrank K W ≤ 1)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hx0 : x ≠ 0) :
    ∃ c : K, y = c • x := by
  classical
  let _ : Module.Free K V := Module.Free.of_divisionRing K V
  let _ : Module.Free K W := Module.Free.of_divisionRing K W
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := K) (V := W)).mp hW
  obtain ⟨a, ha⟩ := hv ⟨x, hx⟩
  obtain ⟨b, hb⟩ := hv ⟨y, hy⟩
  have ha' : (a • (v : V)) = x := congrArg Subtype.val ha
  have hb' : (b • (v : V)) = y := congrArg Subtype.val hb
  have ha0 : a ≠ 0 := by
    intro a0
    apply hx0
    rw [← ha', a0, zero_smul]
  refine ⟨b / a, ?_⟩
  rw [← ha', ← hb', smul_smul]
  congr 1
  field_simp

/-- No exact linear stream of dimension at most nineteen realizes the full
five-letter transformation monoid on nine points over `Z/5`. -/
theorem exact_transformation_five_nine_no_dimension_le_nineteen
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret) (hD : D ≤ 19)
    (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D) :
    False := by
  obtain ⟨p, hp, hpp, hpRank⟩ :=
    exact_transformation_five_nine_tight_upper_prefix hgen hD S 4 (by decide)
  have hp9 : S.transitionMeaning Function.injective_id p = prefixRetraction (by decide) 9 := by
    simpa only [show 4 + 5 = 9 by omega] using hp
  have hp19 : Module.finrank Z5 p.val.range = 19 := by
    simpa only [show 11 + 2 * 4 = 19 by omega] using hpRank
  obtain ⟨phi, psi, phiAvoid, psiAvoid, distinct⟩ :=
    exact_transformation_five_nine_nineteen_requires_distinct_forbidden_covectors S hgen hD
  have bound := historical_rank_nineteen_forbidden_restriction_finrank_le_one
    S hgen hD p hp9 hpp hp19 phi phiAvoid
  have rangeLE : Module.finrank Z5 p.val.range ≤ D := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (LinearMap.range p.val).finrank_le
  have hD_eq : D = 19 := by omega
  have rangeTop : p.val.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hp19, Module.finrank_pi, Fintype.card_fin, hD_eq]
  have memPhi : phi.comp p.val.range.subtype ∈ forbiddenRestrictionSpace S p.val.range :=
    Submodule.subset_span ⟨phi, phiAvoid, rfl⟩
  have memPsi : psi.comp p.val.range.subtype ∈ forbiddenRestrictionSpace S p.val.range :=
    Submodule.subset_span ⟨psi, psiAvoid, rfl⟩
  have phiNZ : phi.comp p.val.range.subtype ≠ 0 := by
    intro hzero
    have initIn : S.initial ∈ p.val.range := by
      rw [rangeTop]
      exact Submodule.mem_top
    have hval : phi S.initial = 0 := by
      have := congrArg (fun f : Module.Dual Z5 p.val.range =>
        f ⟨S.initial, initIn⟩) hzero
      simpa using this
    exact phiAvoid 1 (by simpa using hval)
  obtain ⟨c, hc⟩ := upper_dual_restriction_proportional
    (forbiddenRestrictionSpace S p.val.range) bound memPhi memPsi phiNZ
  have psiEq : psi = c • phi := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ p.val.range := by
      rw [rangeTop]
      exact Submodule.mem_top
    have hval := congrArg (fun f : Module.Dual Z5 p.val.range => f ⟨x, hx⟩) hc
    simpa [LinearMap.smul_apply] using hval
  exact distinct c psiEq

/-- The certified lower bound for arbitrary-history exact linear streams. -/
theorem exact_transformation_five_nine_lower_bound_twenty
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D) :
    20 ≤ D := by
  by_contra! h
  exact exact_transformation_five_nine_no_dimension_le_nineteen hgen (by omega) S

/-- The certified interval for the unrestricted nine-point capacity. -/
theorem exact_transformation_five_nine_dimension_bounds_twenty
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    (20 : WithTop ℕ) ≤ exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ∧
    exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D h
    obtain ⟨S⟩ := h
    exact exact_transformation_five_nine_lower_bound_twenty hgen S
  · exact (exact_transformation_five_nine_dimension_bounds_nineteen interpret hgen).2

end Fugue
