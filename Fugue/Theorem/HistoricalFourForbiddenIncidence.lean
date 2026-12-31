import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Fugue.Theorem.HistoricalForbiddenPropagation
import Fugue.Theorem.ExactTransformationHistoryFifteen
import Mathlib.Data.Fintype.Perm

namespace Fugue

private def rotateFourSupport : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private def sampleFourSupportPerm (i : Fin 4 × Bool) : Equiv.Perm (Fin 4) :=
  rotateFourSupport ^ i.1.val * (if i.2 then Equiv.swap 1 2 else 1)

private def sampleFourSupportOrbit (s : Finset (Fin 4)) : Finset (Finset (Fin 4)) :=
  Finset.univ.image fun i : Fin 4 × Bool => s.map (sampleFourSupportPerm i).toEmbedding

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem sampleFourSupportOrbit_card :
    ∀ s : Finset (Fin 4), s.Nonempty → s ≠ Finset.univ → 4 ≤ (sampleFourSupportOrbit s).card := by
  decide

/-- Three available projective lines cannot carry a nonempty proper subset
of four deletion sources if every source permutation lifts equivariantly. -/
theorem four_source_incidence_all_of_at_most_three_lines
    {X : Type*} [Fintype X] (small : Fintype.card X ≤ 3)
    (support : X → Finset (Fin 4))
    (transfer : ∀ g : Equiv.Perm (Fin 4), ∀ x, ∃ y, support y = (support x).map g.toEmbedding)
    (x : X) (hasSource : (support x).Nonempty) : support x = Finset.univ := by
  classical
  by_contra hne
  have four := sampleFourSupportOrbit_card (support x) hasSource hne
  have sub : sampleFourSupportOrbit (support x) ⊆ (Finset.univ : Finset X).image support := by
    intro s hs
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hs
    obtain ⟨y,hy⟩ := transfer (sampleFourSupportPerm i) x
    exact Finset.mem_image.mpr ⟨y,Finset.mem_univ y,hy.trans he⟩
  have count := Finset.card_le_card sub
  have upperActive := Finset.card_image_le (s := (Finset.univ : Finset X)) (f := support)
  rw [Finset.card_univ] at upperActive
  omega

/-- The two adjacent three-cycles already force a nonempty invariant set of
four deletion sources to contain every source. -/
theorem four_source_incidence_all_of_two_three_cycles :
    ∀ s : Finset (Fin 4), s.Nonempty →
      s.map ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)).toEmbedding) = s →
      s.map ((Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)).toEmbedding) = s →
      s = Finset.univ := by
  decide

local notation "Z5" => ZMod 5
local instance historicalTwoForbiddenLinesPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 850000 in
/-- A linear automorphism of a five-element plane preserving an unordered
pair of distinct lines has scalar fourth power. -/
theorem five_plane_two_lines_preserved_fourth_power_scalar
    {V : Type*} [AddCommGroup V] [Module Z5 V] [FiniteDimensional Z5 V]
    (hV : Module.finrank Z5 V = 2) (g : Module.End Z5 V) (injective : Function.Injective g)
    (a b : Submodule Z5 V) (aRank : Module.finrank Z5 a = 1) (bRank : Module.finrank Z5 b = 1)
    (different : a ≠ b)
    (preserves : (a.map g = a ∧ b.map g = b) ∨ (a.map g = b ∧ b.map g = a)) :
    ∃ c : Z5, c ≠ 0 ∧ ∀ v, (g ^ 4) v = c • v := by
  have aa := Submodule.isAtom_iff_finrank_eq_one.mpr aRank
  have bb := Submodule.isAtom_iff_finrank_eq_one.mpr bRank
  obtain ⟨x,hx,xNonzero⟩ := a.ne_bot_iff.mp aa.ne_bot
  obtain ⟨y,hy,yNonzero⟩ := b.ne_bot_iff.mp bb.ne_bot
  have xSpan := eq_span_singleton_of_mem_of_finrank_eq_one aRank hx xNonzero
  have ySpan := eq_span_singleton_of_mem_of_finrank_eq_one bRank hy yNonzero
  have disjoint := aa.disjoint_of_ne bb different
  have spans : a ⊔ b = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq a b
    rw [disjoint.eq_bot,finrank_bot,add_zero,aRank,bRank] at h
    rw [hV]
    exact h
  have coords (v : V) : ∃ s t : Z5, v = s • x + t • y := by
    have h : v ∈ a ⊔ b := spans.symm ▸ Submodule.mem_top
    obtain ⟨vx,hvx,vy,hvy,hxy⟩ := Submodule.mem_sup.mp h
    rw [xSpan] at hvx
    rw [ySpan] at hvy
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hvx
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hvy
    exact ⟨s,t,hxy.symm.trans (congrArg₂ (· + ·) hs.symm ht.symm)⟩
  have eigen (W : Submodule Z5 V) (z : V) (inW : z ∈ W)
      (line : Submodule Z5 V) (w : V) (hline : line = Submodule.span Z5 {w})
      (heq : W.map g = line) (nz : z ≠ 0) :
      ∃ c : Z5, c ≠ 0 ∧ g z = c • w := by
    have ht : g z ∈ W.map g := Submodule.mem_map_of_mem inW
    rw [heq,hline] at ht
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ht
    refine ⟨c,?_ ,hc.symm⟩
    intro hz
    rw [hz,zero_smul] at hc
    exact nz (injective (hc.symm.trans (map_zero g).symm))
  have powerOn (f : Module.End Z5 V) (z : V) (c : Z5) (initial : f z = c • z) (n : ℕ) :
      (f ^ n) z = c ^ n • z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,initial,pow_succ,smul_smul]
  have extend (c : Z5) (xp : (g ^ 4) x = c • x) (yp : (g ^ 4) y = c • y) (z : V) :
      (g ^ 4) z = c • z := by
    obtain ⟨s,t,h⟩ := coords z
    rw [h,map_add,map_smul,map_smul,xp,yp,smul_add]
    simp only [smul_smul, mul_comm s c, mul_comm t c]
  rcases preserves with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨c,nc,gx⟩ := eigen a x hx a x xSpan ha xNonzero
    obtain ⟨d,nd,gy⟩ := eigen b y hy b y ySpan hb yNonzero
    have norm : ∀ c : Z5, c ≠ 0 → c^4 = 1 := by decide
    have xp := powerOn g x c gx 4
    have yp := powerOn g y d gy 4
    rw [norm c nc] at xp
    rw [norm d nd] at yp
    exact ⟨1,one_ne_zero,extend 1 xp yp⟩
  · obtain ⟨c,nc,gx⟩ := eigen a x hx b y ySpan ha xNonzero
    obtain ⟨d,nd,gy⟩ := eigen b y hy a x xSpan hb yNonzero
    have xp : (g^2) x = (c*d) • x := by
      rw [pow_two,Module.End.mul_apply,gx,map_smul,gy,smul_smul]
    have yp : (g^2) y = (c*d) • y := by
      rw [pow_two,Module.End.mul_apply,gy,map_smul,gx,smul_smul,mul_comm d c]
    refine ⟨(c*d)^2,pow_ne_zero _ (mul_ne_zero nc nd),extend _ ?_ ?_⟩
    · simpa only [← pow_mul] using powerOn (g^2) x (c*d) xp 2
    · simpa only [← pow_mul] using powerOn (g^2) y (c*d) yp 2

section Actual
variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private abbrev labelFour : Fin 4 ↪ Fin 9 := Fin.castLEEmb (by decide)

private def collapseFour (i : Fin 9) : Fin 4 :=
  if h : i.val < 4 then ⟨i.val,h⟩ else 0

private theorem collapseFour_label (i : Fin 4) : collapseFour (labelFour i) = i := by
  change (if h : i.val < 4 then (⟨i.val,h⟩ : Fin 4) else 0) = i
  rw [dite_eq_left i.isLt]

/-- Extend a permutation of the four retained labels to the prefix teeth. -/
def fourCornerPermutationMeaning (g : Equiv.Perm (Fin 4)) : Function.End (Fin 9) :=
  fun i => labelFour (g (collapseFour i))

private theorem fourCornerPermutationMeaning_one :
    fourCornerPermutationMeaning 1 = prefixRetraction (by decide : 0 < 9) 4 := by
  funext i
  fin_cases i <;> decide

private theorem fourCornerPermutationMeaning_mul (g h : Equiv.Perm (Fin 4)) :
    fourCornerPermutationMeaning g * fourCornerPermutationMeaning h =
      fourCornerPermutationMeaning (g * h) := by
  funext i
  change labelFour (g (collapseFour (labelFour (h (collapseFour i))))) =
    labelFour (g (h (collapseFour i)))
  rw [collapseFour_label]

set_option maxHeartbeats 850000 in
/-- A four-label permutation has a two-sided actual inverse inside the
rank-nine corner. The semantic rank floor makes the sandwich full rank. -/
theorem historical_rank_nine_four_permutation_units_lift
    (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 4) (hpp : p * p = p)
    (hp9 : rnk(p) = 9) (g : Equiv.Perm (Fin 4)) :
    ∃ u v : S.transitionMonoid,
      sem u = fourCornerPermutationMeaning g ∧ sem v = fourCornerPermutationMeaning g⁻¹ ∧
      p * u = u ∧ u * p = u ∧ p * v = v ∧ v * p = v ∧ u * v = p ∧ v * u = p := by
  obtain ⟨raw,hraw⟩ := S.transitionMeaning_surjective hgen Function.injective_id (fourCornerPermutationMeaning g)
  let u := p * raw * p
  have hu : sem u = fourCornerPermutationMeaning g := by
    change sem (p * raw * p) = _
    rw [map_mul,map_mul,hp,hraw,← fourCornerPermutationMeaning_one,
      fourCornerPermutationMeaning_mul,one_mul,fourCornerPermutationMeaning_mul,mul_one]
  have huL : p * u = u := by simp only [u,← mul_assoc,hpp]
  have huR : u * p = u := by simp only [u,mul_assoc,hpp]
  have hits (i : Fin 4) : labelFour i ∈ Set.range (sem u) := by
    refine ⟨labelFour (g.symm i),?_⟩
    rw [hu]
    change labelFour (g (collapseFour (labelFour (g.symm i)))) = labelFour i
    rw [collapseFour_label,Equiv.apply_symm_apply]
  have low := exact_transformation_five_nine_four_output_rank_floor S hgen u labelFour hits
  have inside : u.val.range ≤ p.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨u.val x,congrArg (fun t : S.transitionMonoid => t.val x) huL⟩
  have rangeEq := Submodule.eq_of_le_of_finrank_le inside (hp9.le.trans low)
  obtain ⟨n,hn,hpow⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb p.val u.val
    rangeEq (congrArg Subtype.val huR)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have huPow : u ^ (k + 1) = p := Subtype.ext hpow
  let v := u ^ k * p
  have vRight : v * p = v := by simp only [v,mul_assoc,hpp]
  have uv : u * v = p := by
    change u * (u ^ k * p) = p
    rw [← mul_assoc,← pow_succ',huPow,hpp]
  have vu : v * u = p := by
    change u ^ k * p * u = p
    rw [mul_assoc,huL,← pow_succ,huPow]
  have vLeft : p * v = v := by rw [← vu,mul_assoc,uv,vRight]
  have hv : sem v = fourCornerPermutationMeaning g⁻¹ := by
    have hvKeep : sem v * sem p = sem v := by rw [← map_mul,vRight]
    have reflectInverse :
        fourCornerPermutationMeaning g * fourCornerPermutationMeaning g⁻¹ = sem p := by
      rw [fourCornerPermutationMeaning_mul,mul_inv_cancel,fourCornerPermutationMeaning_one,hp]
    calc
      sem v = sem v * sem p := hvKeep.symm
      _ = sem v * (fourCornerPermutationMeaning g * fourCornerPermutationMeaning g⁻¹) := by rw [reflectInverse]
      _ = sem p * fourCornerPermutationMeaning g⁻¹ := by rw [← mul_assoc,← hu,← map_mul,vu]
      _ = fourCornerPermutationMeaning g⁻¹ := by
        rw [hp,← fourCornerPermutationMeaning_one,fourCornerPermutationMeaning_mul,one_mul]
  exact ⟨u,v,hu,hv,huL,huR,vLeft,vRight,uv,vu⟩

/-- An elementary semantic merge within the four-label prefix. -/
def fourCornerSourceMerge (source target : Fin 4) : Function.End (Fin 9) :=
  fun i => labelFour (if collapseFour i = source then target else collapseFour i)

private theorem fourCornerSourceMerge_same_source (i j k : Fin 4) (different : k ≠ i) :
    fourCornerSourceMerge i j * fourCornerSourceMerge i k = fourCornerSourceMerge i k := by
  funext x
  let out := if collapseFour x = i then k else collapseFour x
  change labelFour (if collapseFour (labelFour out) = i then j else collapseFour (labelFour out)) =
    labelFour out
  rw [collapseFour_label]
  have h : out ≠ i := by
    dsimp [out]
    split <;> assumption
  rw [ite_eq_right h]

private theorem fourCornerSourceMerge_mul_prefix (i j : Fin 4) :
    fourCornerSourceMerge i j * prefixRetraction (by decide : 0 < 9) 4 = fourCornerSourceMerge i j := by
  rw [← fourCornerPermutationMeaning_one]
  funext x
  change labelFour (if collapseFour (labelFour (collapseFour x)) = i then j else
    collapseFour (labelFour (collapseFour x))) = labelFour (if collapseFour x = i then j else collapseFour x)
  rw [collapseFour_label]

private theorem fourCornerSourceMerge_conj (g : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    fourCornerPermutationMeaning g * fourCornerSourceMerge i j * fourCornerPermutationMeaning g⁻¹ =
      fourCornerSourceMerge (g i) (g j) := by
  funext x
  change labelFour (g (collapseFour (labelFour (if collapseFour (labelFour (g.symm (collapseFour x))) = i
    then j else collapseFour (labelFour (g.symm (collapseFour x))))))) =
    labelFour (if collapseFour x = g i then g j else collapseFour x)
  rw [collapseFour_label, collapseFour_label]
  by_cases h : g.symm (collapseFour x) = i
  · have h' := congrArg g h
    rw [Equiv.apply_symm_apply] at h'
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : collapseFour x ≠ g i := fun eq => h (by rw [eq, Equiv.symm_apply_apply])
    rw [ite_eq_right h, ite_eq_right h', Equiv.apply_symm_apply]

/-- An actual rank-seven merge image supports every target of its fixed
source. The proof saturates a same-source semantic word inside that image. -/
theorem historical_rank_seven_four_merge_same_source_same_image
    (hgen : Function.Surjective interpret)
    (p a : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) 4) (hpp : p * p = p)
    (i j k : Fin 4) (different : k ≠ i) (ha : sem a = fourCornerSourceMerge i j)
    (haa : a * a = a) (hpa : p * a = a) (ha7 : rnk(a) = 7) :
    ∃ b : S.transitionMonoid, sem b = fourCornerSourceMerge i k ∧ b * b = b ∧
      p * b = b ∧ b * p = b ∧ b.val.range = a.val.range := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let : Finite S.transitionMonoid := Finite.of_injective
    (Subtype.val : S.transitionMonoid → Module.End Z5 (Fin D → Z5)) Subtype.val_injective
  obtain ⟨b,hb,hbb,hpb,hbp,hab⟩ := finite_idempotent_corner_lift_left_absorbed sem
    (S.transitionMeaning_surjective hgen Function.injective_id) p a hpp haa hpa
    (fourCornerSourceMerge i k) (fourCornerSourceMerge_same_source i k k different)
    (by rw [ha,fourCornerSourceMerge_same_source i j k different])
    (by rw [hp,fourCornerSourceMerge_mul_prefix])
  let hitLabels : Fin 3 ↪ Fin 9 := i.succAboveEmb.trans labelFour
  have hits (x : Fin 3) : hitLabels x ∈ Set.range (sem b) := by
    refine ⟨hitLabels x,?_⟩
    rw [hb]
    change labelFour (if collapseFour (labelFour (i.succAbove x)) = i then k
      else collapseFour (labelFour (i.succAbove x))) = labelFour (i.succAbove x)
    rw [collapseFour_label,ite_eq_right (Fin.succAbove_ne i x)]
  have hcount := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S b hitLabels hits
  rw [ZMod.card] at hcount
  have lower : 7 ≤ rnk(b) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 6 < 3 ^ 9).trans hcount)
  have inside : b.val.range ≤ a.val.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨b.val x,congrArg (fun w : S.transitionMonoid => w.val x) hab⟩
  exact ⟨b,hb,hbb,hpb,hbp,Submodule.eq_of_le_of_finrank_le inside (ha7.le.trans lower)⟩

/-- A lifted permutation conjugates real merges and transports their
source and target labels together with their whole image. -/
theorem historical_rank_nine_actual_four_merge_conjugate
    (hgen : Function.Surjective interpret) (p a : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p * p = p) (hp9 : rnk(p) = 9)
    (i j : Fin 4) (g : Equiv.Perm (Fin 4)) (ha : sem a = fourCornerSourceMerge i j)
    (haa : a * a = a) (hpa : p * a = a) (hap : a * p = a) (ha7 : rnk(a) = 7) :
    ∃ u v b : S.transitionMonoid, sem u = fourCornerPermutationMeaning g ∧
      sem v = fourCornerPermutationMeaning g⁻¹ ∧ p * u = u ∧ u * p = u ∧
      p * v = v ∧ v * p = v ∧ u * v = p ∧ v * u = p ∧ b = u*a*v ∧
      sem b = fourCornerSourceMerge (g i) (g j) ∧ b*b=b ∧ p*b=b ∧ b*p=b ∧
      rnk(b) = 7 ∧ b.val.range = a.val.range.map u.val := by
  obtain ⟨u,v,hu,hv,pu,up,pv,vp,uv,vu⟩ :=
    historical_rank_nine_four_permutation_units_lift S hgen p hp hpp hp9 g
  let b := u*a*v
  obtain ⟨hbb,hbL,hbR,rankEq⟩ :=
    historical_corner_conjugation_preserves S p a u v haa hpa hap pu vp vu
  have means : sem b = fourCornerSourceMerge (g i) (g j) := by
    change sem (u*a*v) = _
    rw [map_mul,map_mul,hu,hv,ha]
    exact fourCornerSourceMerge_conj g i j
  have rangeEq : b.val.range = a.val.range.map u.val := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨a.val (v.val x),LinearMap.mem_range_self a.val _,rfl⟩
    · rintro _ ⟨y,⟨x,rfl⟩,rfl⟩
      refine ⟨u.val x,?_⟩
      change u.val (a.val (v.val (u.val x))) = u.val (a.val x)
      have h1 := congrArg (fun t : S.transitionMonoid => t.val x) vu
      have h2 := congrArg (fun t : S.transitionMonoid => t.val x) hap
      change v.val (u.val x) = p.val x at h1
      change a.val (p.val x) = a.val x at h2
      rw [h1,h2]
  exact ⟨u,v,b,hu,hv,pu,up,pv,vp,uv,vu,rfl,means,hbb,hbL,hbR,rankEq.trans ha7,rangeEq⟩

/-- Restrict an actual operator left absorbed by a corner to its image. -/
def actualCornerImageAction (p t : S.transitionMonoid) (left : p*t=t) :
    Module.End Z5 p.val.range :=
  LinearMap.codRestrict p.val.range (t.val.comp p.val.range.subtype) (fun x =>
    ⟨t.val x,congrArg (fun s : S.transitionMonoid => s.val x) left⟩)

/-- The common kernel of the forbidden covectors is invariant under every
actual word that maps back into the specified corner. -/
theorem actual_corner_action_preserves_forbidden_common_kernel
    (p t : S.transitionMonoid) (left : p*t=t) :
    let N := (forbiddenRestrictionSpace S p.val.range).dualCoannihilator
    N ≤ N.comap (actualCornerImageAction S p t left) := by
  let V := p.val.range
  let F := forbiddenRestrictionSpace S V
  let lift := actualCornerImageAction S p t left
  have stable : F.map lift.dualMap ≤ F := by
    change (forbiddenRestrictionSpace S V).map lift.dualMap ≤ F
    rw [forbiddenRestrictionSpace,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro ψ ⟨_,⟨phi,avoid,rfl⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨phi.comp t.val,fun s => avoid (t*s),?_⟩
    apply LinearMap.ext
    intro x
    rfl
  change F.dualCoannihilator ≤ F.dualCoannihilator.comap lift
  intro x hx
  have h : x ∈ F.dualCoannihilator := hx
  change lift x ∈ F.dualCoannihilator
  apply (Submodule.mem_dualCoannihilator (lift x)).mpr
  intro theta htheta
  exact (Submodule.mem_dualCoannihilator x).mp h (lift.dualMap theta)
    (stable (Submodule.mem_map_of_mem htheta))

/-- The invariant common kernel gives a linear action on the quotient. -/
def actualForbiddenQuotientAction (p t : S.transitionMonoid) (left : p*t=t) :
    let N := (forbiddenRestrictionSpace S p.val.range).dualCoannihilator
    Module.End Z5 (p.val.range ⧸ N) :=
  let N := (forbiddenRestrictionSpace S p.val.range).dualCoannihilator
  N.mapQ N (actualCornerImageAction S p t left)
    (actual_corner_action_preserves_forbidden_common_kernel S p t left)

theorem actualForbiddenQuotientAction_commutes (p t : S.transitionMonoid) (left : p*t=t)
    (x : p.val.range) :
    let N := (forbiddenRestrictionSpace S p.val.range).dualCoannihilator
    actualForbiddenQuotientAction S p t left (N.mkQ x) =
      N.mkQ (actualCornerImageAction S p t left x) := rfl

abbrev actualForbiddenCommonKernel (p : S.transitionMonoid) : Submodule Z5 p.val.range :=
  (forbiddenRestrictionSpace S p.val.range).dualCoannihilator

abbrev ActualForbiddenQuotient (p : S.transitionMonoid) : Type :=
  p.val.range ⧸ actualForbiddenCommonKernel S p

/-- A line is allowed when it contains a projected actual reachable point. -/
def actualAllowedLine (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p)) : Prop :=
  ∃ x : S.reachableIn p.val.range, (actualForbiddenCommonKernel S p).mkQ x.val ∈ l.submodule

theorem actual_forbidden_quotient_finrank (p : S.transitionMonoid) :
    Module.finrank Z5 (ActualForbiddenQuotient S p) =
      Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) := by
  have hq := (actualForbiddenCommonKernel S p).finrank_quotient_add_finrank
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (forbiddenRestrictionSpace S p.val.range)
  change Module.finrank Z5 (ActualForbiddenQuotient S p) +
    Module.finrank Z5 (actualForbiddenCommonKernel S p) = _ at hq
  change Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) +
    Module.finrank Z5 (actualForbiddenCommonKernel S p) = _ at hd
  omega

private theorem proportional_of_nonzero_form_kernel_le
    {V : Type*} [AddCommGroup V] [Module Z5 V]
    (f g : V →ₗ[Z5] Z5) (hF : f ≠ 0) (hle : f.ker ≤ g.ker) :
    ∃ c : Z5, g = c • f := by
  have existsAnchor : ∃ y, f y ≠ 0 := by
    by_contra! h
    exact hF (LinearMap.ext h)
  obtain ⟨y,hy⟩ := existsAnchor
  refine ⟨g y * (f y)⁻¹,LinearMap.ext fun x => ?_⟩
  let scale := f x * (f y)⁻¹
  have hzero : x - scale • y ∈ f.ker := LinearMap.mem_ker.mpr (by
    rw [map_sub,map_smul,smul_eq_mul]
    dsimp [scale]
    rw [mul_assoc,inv_mul_cancel₀ hy,mul_one,sub_self])
  have gon := LinearMap.mem_ker.mp (hle hzero)
  rw [map_sub,map_smul,smul_eq_mul] at gon
  change g x = (g y * (f y)⁻¹) * f x
  rw [sub_eq_zero.mp gon]
  dsimp [scale]
  ring

set_option maxHeartbeats 1700000 in
/-- The actual two-dimensional forbidden quotient has one to four allowed
projective lines. Two noncollinear generating forbidden forms exclude two
distinct lines, while an actual projected state supplies an allowed line. -/
theorem actual_forbidden_plane_allowed_line_count
    (p : S.transitionMonoid)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    let Good := {l : Projectivization Z5 (ActualForbiddenQuotient S p) // actualAllowedLine S p l}
    1 ≤ Nat.card Good ∧ Nat.card Good ≤ 4 := by
  classical
  let V := p.val.range
  let F := forbiddenRestrictionSpace S V
  let N := actualForbiddenCommonKernel S p
  let Q := ActualForbiddenQuotient S p
  let Lines := Projectivization Z5 Q
  let : Finite Q := Finite.of_surjective N.mkQ N.mkQ_surjective
  let ppoint : V := ⟨p.val S.initial, LinearMap.mem_range_self p.val _⟩
  let fr := phi.comp V.subtype
  have frNonzero : fr ≠ 0 := by
    intro h
    have eq := congrArg (fun t : V →ₗ[Z5] Z5 => t ppoint) h
    exact avoidPhi p eq
  have noncollinear : ∃ psi : (Fin D → Z5) →ₗ[Z5] Z5,
      (∀ t : S.transitionMonoid, psi (t.val S.initial) ≠ 0) ∧
        ∀ a : Z5, psi.comp V.subtype ≠ a • fr := by
    by_contra! h
    have hspan : F ≤ Submodule.span Z5 ({fr} : Set (Module.Dual Z5 V)) := by
      change forbiddenRestrictionSpace S V ≤ _
      rw [forbiddenRestrictionSpace]
      apply Submodule.span_le.mpr
      rintro f ⟨psi,hpsi,rfl⟩
      obtain ⟨a,ha⟩ := h psi hpsi
      rw [ha]
      exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))
    have hcount := Submodule.finrank_mono hspan
    rw [finrank_span_singleton frNonzero] at hcount
    change Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 at hcount
    omega
  obtain ⟨psi,avoidPsi,indep⟩ := noncollinear
  let gr := psi.comp V.subtype
  have functional_mem (theta : (Fin D → Z5) →ₗ[Z5] Z5)
      (avoid : ∀ t : S.transitionMonoid, theta (t.val S.initial) ≠ 0) :
      theta.comp V.subtype ∈ F :=
    Submodule.subset_span ⟨theta,avoid,rfl⟩
  have kills (t : Module.Dual Z5 V) (ht : t ∈ F) : N ≤ t.ker := by
    intro x hx
    exact LinearMap.mem_ker.mpr ((Submodule.mem_dualCoannihilator x).mp hx t ht)
  let f : Q →ₗ[Z5] Z5 := N.liftQ fr (kills fr (functional_mem phi avoidPhi))
  let g : Q →ₗ[Z5] Z5 := N.liftQ gr (kills gr (functional_mem psi avoidPsi))
  have fComp : f.comp N.mkQ = fr := rfl
  have gComp : g.comp N.mkQ = gr := rfl
  have fAt (x : V) : f (N.mkQ x) = phi x.val := rfl
  have gAt (x : V) : g (N.mkQ x) = psi x.val := rfl
  have fNZ : f ≠ 0 := by
    intro he
    have hr := fAt ppoint
    rw [he,LinearMap.zero_apply] at hr
    exact avoidPhi p hr.symm
  have gNZ : g ≠ 0 := by
    intro he
    have hr := gAt ppoint
    rw [he,LinearMap.zero_apply] at hr
    exact avoidPsi p hr.symm
  have notProportional (a : Z5) : g ≠ a • f := by
    intro h
    apply indep a
    apply LinearMap.ext
    intro x
    exact congrArg (fun t : Q →ₗ[Z5] Z5 => t (N.mkQ x)) h
  have diff : f.ker ≠ g.ker := by
    intro he
    obtain ⟨a,ha⟩ := proportional_of_nonzero_form_kernel_le f g fNZ (le_of_eq he)
    exact notProportional a ha
  have qDim := actual_forbidden_quotient_finrank S p
  rw [dimTwo] at qDim
  have kerOne (h : Q →ₗ[Z5] Z5) (hn : h ≠ 0) : Module.finrank Z5 h.ker = 1 := by
    have existsAnchor : ∃ x, h x ≠ 0 := by
      by_contra! nz
      exact hn (LinearMap.ext nz)
    obtain ⟨x,hx⟩ := existsAnchor
    have onto : Function.Surjective h := by
      intro a
      refine ⟨(a * (h x)⁻¹) • x,?_⟩
      rw [map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one]
    have hd := h.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self] at hd
    change 1 + Module.finrank Z5 h.ker = Module.finrank Z5 (ActualForbiddenQuotient S p) at hd
    omega
  let l0 : Lines := (Projectivization.equivSubmodule Z5 Q).symm ⟨f.ker,kerOne f fNZ⟩
  let l1 : Lines := (Projectivization.equivSubmodule Z5 Q).symm ⟨g.ker,kerOne g gNZ⟩
  have leftLine : l0.submodule = f.ker := by
    exact congrArg Subtype.val ((Projectivization.equivSubmodule Z5 Q).apply_symm_apply ⟨f.ker,kerOne f fNZ⟩)
  have rightLine : l1.submodule = g.ker := by
    exact congrArg Subtype.val ((Projectivization.equivSubmodule Z5 Q).apply_symm_apply ⟨g.ker,kerOne g gNZ⟩)
  have noLeft : ¬ actualAllowedLine S p l0 := by
    rintro ⟨x,hx⟩
    rw [leftLine] at hx
    have h := LinearMap.mem_ker.mp hx
    rw [fAt] at h
    obtain ⟨t,ht⟩ := x.prop
    exact avoidPhi t (by rw [ht]; exact h)
  have noRight : ¬ actualAllowedLine S p l1 := by
    rintro ⟨x,hx⟩
    rw [rightLine] at hx
    have h := LinearMap.mem_ker.mp hx
    rw [gAt] at h
    obtain ⟨t,ht⟩ := x.prop
    exact avoidPsi t (by rw [ht]; exact h)
  have separate : l0 ≠ l1 := fun h =>
    diff (leftLine.symm.trans ((congrArg Projectivization.submodule h).trans rightLine))
  let Bad := {l : Lines // ¬ actualAllowedLine S p l}
  let two (b : Bool) : Bad := if b then ⟨l1,noRight⟩ else ⟨l0,noLeft⟩
  have twoInj : Function.Injective two := by
    intro b c he
    have hv := congrArg (fun l : Bad => l.val) he
    cases b <;> cases c
    · rfl
    · exact (separate hv).elim
    · exact (separate hv.symm).elim
    · rfl
  have badCount := Nat.card_le_card_of_injective two twoInj
  rw [Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at badCount
  have total := Nat.card_congr (Equiv.sumCompl (actualAllowedLine S p))
  change Nat.card ({l : Lines // actualAllowedLine S p l} ⊕ Bad) = Nat.card Lines at total
  rw [Nat.card_sum] at total
  have allSix : Nat.card Lines = 6 := by
    rw [Projectivization.card_of_finrank_two Z5 Q qDim]
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have pNotZero : N.mkQ ppoint ≠ 0 := by
    intro h
    have bad := fAt ppoint
    rw [h,map_zero] at bad
    exact avoidPhi p bad.symm
  let startLine := Projectivization.mk Z5 (N.mkQ ppoint) pNotZero
  have goodStart : actualAllowedLine S p startLine := by
    refine ⟨⟨ppoint,⟨p,rfl⟩⟩,?_⟩
    change N.mkQ ppoint ∈ startLine.submodule
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  let good : {l : Lines // actualAllowedLine S p l} := ⟨startLine,goodStart⟩
  let : Nonempty {l : Lines // actualAllowedLine S p l} := ⟨good⟩
  have positive : 0 < Nat.card {l : Lines // actualAllowedLine S p l} := Nat.card_pos
  change 1 ≤ Nat.card {l : Lines // actualAllowedLine S p l} ∧
    Nat.card {l : Lines // actualAllowedLine S p l} ≤ 4
  omega

/-- The whole image of a real nested ternary corner projects onto a single
allowed projective line. The proportionality applies to all forbidden
generators, so the identity holds for every linear state in the image. -/
theorem actual_rank_seven_prefix_image_projects_to_allowed_line
    (hgen : Function.Surjective interpret) (p a : S.transitionMonoid)
    (left : p*a=a) (ha : sem a = prefixRetraction (by decide) 3)
    (haa : a*a=a) (ha7 : Module.finrank Z5 a.val.range = 7)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    ∃ (contained : a.val.range ≤ p.val.range)
      (l : Projectivization Z5 (ActualForbiddenQuotient S p)),
      actualAllowedLine S p l ∧
      ((actualForbiddenCommonKernel S p).mkQ.comp (Submodule.inclusion contained)).range =
        l.submodule := by
  let V := p.val.range
  let W := a.val.range
  let F := forbiddenRestrictionSpace S V
  let N := actualForbiddenCommonKernel S p
  have contained : W ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.val x,congrArg (fun t : S.transitionMonoid => t.val x) left⟩
  let i := Submodule.inclusion contained
  let P := N.mkQ.comp i
  let anchor : W := ⟨a.val S.initial, LinearMap.mem_range_self a.val _⟩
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
      obtain ⟨s,proportion⟩ :=
        historical_rank_seven_forbidden_covectors_restrict_proportionally S hgen a ha haa ha7
          phi psi avoidPhi avoidPsi
      apply LinearMap.mem_ker.mpr
      change psi x.val = 0
      have atX := congrArg (fun f : W →ₗ[Z5] Z5 => f x) proportion
      change psi x.val = s * phi x.val at atX
      rw [atX,hx,mul_zero]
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

theorem actualForbiddenQuotientAction_comp_eq_id
    (p u v : S.transitionMonoid) (hpp : p*p=p)
    (pu : p*u=u) (pv : p*v=v) (uv : u*v=p) :
    (actualForbiddenQuotientAction S p u pu).comp (actualForbiddenQuotientAction S p v pv) =
      LinearMap.id := by
  let N := actualForbiddenCommonKernel S p
  apply LinearMap.ext
  intro q
  obtain ⟨x,rfl⟩ := N.mkQ_surjective q
  change actualForbiddenQuotientAction S p u pu (actualForbiddenQuotientAction S p v pv
    (N.mkQ x)) = N.mkQ x
  rw [actualForbiddenQuotientAction_commutes,actualForbiddenQuotientAction_commutes]
  apply congrArg N.mkQ
  apply Subtype.ext
  have equal := congrArg (fun w : S.transitionMonoid => w.val x.val) uv
  change u.val (v.val x.val) = p.val x.val at equal
  change u.val (v.val x.val) = x.val
  rw [equal]
  exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val hpp)).mp x.prop

/-- Mutually inverse actual corner words induce a quotient automorphism. -/
noncomputable def actualForbiddenQuotientUnit (p u v : S.transitionMonoid) (hpp : p*p=p)
    (pu : p*u=u) (pv : p*v=v) (uv : u*v=p) (vu : v*u=p) :
    ActualForbiddenQuotient S p ≃ₗ[Z5] ActualForbiddenQuotient S p :=
  LinearEquiv.ofLinearMap (actualForbiddenQuotientAction S p u pu)
    (actualForbiddenQuotientAction S p v pv)
    (actualForbiddenQuotientAction_comp_eq_id S p u v hpp pu pv uv)
    (actualForbiddenQuotientAction_comp_eq_id S p v u hpp pv pu vu)

/-- An actual injective quotient action carries allowed lines to allowed lines. -/
theorem actual_forbidden_quotient_action_maps_allowed_lines (p t : S.transitionMonoid)
    (left : p*t=t) (inj : Function.Injective (actualForbiddenQuotientAction S p t left))
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) :
    actualAllowedLine S p l →
      actualAllowedLine S p (Projectivization.map (actualForbiddenQuotientAction S p t left) inj l) := by
  induction l using Projectivization.ind with
  | h q hn =>
    rintro ⟨x,hx⟩
    let N := actualForbiddenCommonKernel S p
    let L := actualCornerImageAction S p t left
    let y := S.actOnReachable t (fun z : p.val.range => (L z).prop) x
    refine ⟨y,?_⟩
    rw [Projectivization.map_mk,Projectivization.submodule_mk]
    rw [Projectivization.submodule_mk] at hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    change N.mkQ (L x.val) ∈ Submodule.span Z5 {actualForbiddenQuotientAction S p t left q}
    rw [← actualForbiddenQuotientAction_commutes,← hc,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A concrete three-label projection in the four-label corner whose whole
image projects into the specified quotient line. -/
structure ActualFourLineMerge (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4) where
  word : S.transitionMonoid
  different : j ≠ i
  meaning : sem word = fourCornerSourceMerge i j
  idempotent : word * word = word
  left : p * word = word
  right : word * p = word
  rank : rnk(word) = 7
  projects : ∀ x : p.val.range, x.val ∈ word.val.range →
    (actualForbiddenCommonKernel S p).mkQ x ∈ l.submodule

def actualFourSourceSupportsLine (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i : Fin 4) : Prop :=
  ∃ j : Fin 4, Nonempty (ActualFourLineMerge S p l i j)

private theorem projective_submodule_of_injective_linear_map
    {V : Type*} [AddCommGroup V] [Module Z5 V]
    (f : Module.End Z5 V) (inj : Function.Injective f) (l : Projectivization Z5 V) :
    (Projectivization.map f inj l).submodule = l.submodule.map f := by
  induction l using Projectivization.ind with
  | h q hn =>
    rw [Projectivization.map_mk,Projectivization.submodule_mk,
      Projectivization.submodule_mk,Submodule.map_span,Set.image_singleton]

private theorem corner_projective_maps_comp_eq_self
    (p u v : S.transitionMonoid) (hpp : p*p=p) (pu : p*u=u) (pv : p*v=v) (vu : v*u=p)
    (hinjU : Function.Injective (actualForbiddenQuotientAction S p u pu))
    (hinjV : Function.Injective (actualForbiddenQuotientAction S p v pv))
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) :
    Projectivization.map (actualForbiddenQuotientAction S p v pv) hinjV
      (Projectivization.map (actualForbiddenQuotientAction S p u pu) hinjU l) = l := by
  apply Projectivization.submodule_injective
  rw [projective_submodule_of_injective_linear_map,projective_submodule_of_injective_linear_map,
    ← Submodule.map_comp,actualForbiddenQuotientAction_comp_eq_id S p v u hpp pv pu vu,
    Submodule.map_id]

/-- Specified actual inverse words carry a concrete deletion witness to a
concrete deletion witness on the corresponding quotient line. -/
def actual_four_line_merge_conjugate
    (p u v : S.transitionMonoid) (g : Equiv.Perm (Fin 4))
    (hu : sem u = fourCornerPermutationMeaning g) (hv : sem v = fourCornerPermutationMeaning g⁻¹)
    (pu : p*u=u) (vp : v*p=v) (vu : v*u=p)
    (inj : Function.Injective (actualForbiddenQuotientAction S p u pu))
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (a : ActualFourLineMerge S p l i j) :
    ActualFourLineMerge S p (Projectivization.map (actualForbiddenQuotientAction S p u pu) inj l)
      (g i) (g j) := by
  let b := u*a.word*v
  obtain ⟨hbb,hbL,hbR,rankEq⟩ :=
    historical_corner_conjugation_preserves S p a.word u v a.idempotent a.left a.right pu vp vu
  have means : sem b = fourCornerSourceMerge (g i) (g j) := by
    change sem (u*a.word*v) = _
    rw [map_mul,map_mul,hu,hv,a.meaning]
    exact fourCornerSourceMerge_conj g i j
  refine ⟨b,g.injective.ne a.different,means,hbb,hbL,hbR,rankEq.trans a.rank,?_⟩
  intro x hx
  obtain ⟨w,hw⟩ := hx
  let y : p.val.range := ⟨a.word.val (v.val w),⟨a.word.val (v.val w),
    congrArg (fun t : S.transitionMonoid => t.val (v.val w)) a.left⟩⟩
  have mapped : actualCornerImageAction S p u pu y = x := Subtype.ext hw
  rw [projective_submodule_of_injective_linear_map,← mapped,
    ← actualForbiddenQuotientAction_commutes]
  exact Submodule.mem_map_of_mem (a.projects y (LinearMap.mem_range_self a.word.val (v.val w)))

/-- For a specified actual inverse lift, deletion-source incidence is
equivariant in both directions. -/
theorem actual_four_source_support_equivariant
    (p u v : S.transitionMonoid) (g : Equiv.Perm (Fin 4))
    (hu : sem u = fourCornerPermutationMeaning g) (hv : sem v = fourCornerPermutationMeaning g⁻¹)
    (hpp : p*p=p) (pu : p*u=u) (up : u*p=u) (pv : p*v=v) (vp : v*p=v)
    (uv : u*v=p) (vu : v*u=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i : Fin 4) :
    let inj := (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
    actualFourSourceSupportsLine S p (Projectivization.map (actualForbiddenQuotientAction S p u pu) inj l)
      (g i) ↔ actualFourSourceSupportsLine S p l i := by
  let hU : Function.Injective (actualForbiddenQuotientAction S p u pu) :=
    (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
  let hV : Function.Injective (actualForbiddenQuotientAction S p v pv) :=
    (actualForbiddenQuotientUnit S p v u hpp pv pu vu uv).injective
  let lU := Projectivization.map (actualForbiddenQuotientAction S p u pu) hU l
  change actualFourSourceSupportsLine S p lU (g i) ↔ actualFourSourceSupportsLine S p l i
  constructor
  · rintro ⟨j,⟨a⟩⟩
    have a' := actual_four_line_merge_conjugate S p v u g⁻¹ hv (by simpa only [inv_inv] using hu)
      pv up uv hV lU (g i) j a
    refine ⟨g⁻¹ j,⟨?_⟩⟩
    have eqLine := corner_projective_maps_comp_eq_self S p u v hpp pu pv vu hU hV l
    have gi : g⁻¹ (g i) = i := g.symm_apply_apply i
    simpa only [lU,eqLine,gi] using a'
  · rintro ⟨j,⟨a⟩⟩
    exact ⟨g j,⟨actual_four_line_merge_conjugate S p u v g hu hv pu vp vu hU l i j a⟩⟩

/-- One occupied deletion-source line supports all targets of that source. -/
theorem actual_four_source_has_every_target
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4) (ne : j ≠ i)
    (supported : actualFourSourceSupportsLine S p l i) :
    Nonempty (ActualFourLineMerge S p l i j) := by
  obtain ⟨k,⟨a⟩⟩ := supported
  obtain ⟨b,meaning,bb,pb,bp,himage⟩ := historical_rank_seven_four_merge_same_source_same_image S
    hgen p a.word hp hpp i k j ne a.meaning a.idempotent a.left a.rank
  exact ⟨⟨b,ne,meaning,bb,pb,bp,(congrArg (fun W : Submodule Z5 (Fin D → Z5) =>
    Module.finrank Z5 W) himage).trans a.rank,
    fun x hx => a.projects x (himage ▸ hx)⟩⟩

/-- The actual nested ternary prefix supplies a first deletion source on
an allowed line. -/
theorem actual_nested_four_corner_has_source_on_allowed_line
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p) = 9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    ∃ l, actualAllowedLine S p l ∧ actualFourSourceSupportsLine S p l 3 := by
  obtain ⟨a,ma,aa,pa,ap,rank⟩ :=
    historical_nested_rank_seven_prefix_in_rank_nine_corner S hgen p hp hpp hp9
  obtain ⟨inside,l,allowed,image⟩ :=
    actual_rank_seven_prefix_image_projects_to_allowed_line S hgen p a pa ma aa rank phi avoidPhi
  have prefixIsMerge :
      prefixRetraction (by decide : 0 < 9) 3 = fourCornerSourceMerge 3 0 := by
    funext i
    fin_cases i <;> decide
  refine ⟨l,allowed,0,⟨⟨a,by decide,ma.trans prefixIsMerge,aa,pa,ap,rank,?_⟩⟩⟩
  intro x hx
  rw [← image]
  exact ⟨⟨x.val,hx⟩, rfl⟩

set_option maxHeartbeats 1600000 in
/-- With at most three actually allowed lines, all twelve directed deletions
can be realized by real rank-seven projections on one and the same line. -/
theorem actual_rank_nine_four_all_merges_on_one_line_of_at_most_three_allowed
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p) = 9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (few : Nat.card {l : Projectivization Z5 (ActualForbiddenQuotient S p) //
      actualAllowedLine S p l} ≤ 3) :
    ∃ l, actualAllowedLine S p l ∧ ∀ i j : Fin 4, j ≠ i →
      Nonempty (ActualFourLineMerge S p l i j) := by
  classical
  let Q := ActualForbiddenQuotient S p
  let Good := {l : Projectivization Z5 Q // actualAllowedLine S p l}
  let N := actualForbiddenCommonKernel S p
  let : Finite Q := Finite.of_surjective N.mkQ N.mkQ_surjective
  let : Fintype Good := Fintype.ofFinite Good
  let support (x : Good) : Finset (Fin 4) :=
    Finset.univ.filter fun i => actualFourSourceSupportsLine S p x.val i
  have memSupport (x : Good) (i : Fin 4) :
      i ∈ support x ↔ actualFourSourceSupportsLine S p x.val i := by simp [support]
  have transfer (g : Equiv.Perm (Fin 4)) (x : Good) :
      ∃ y : Good, support y = (support x).map g.toEmbedding := by
    obtain ⟨u,v,hu,hv,pu,up,pv,vp,uv,vu⟩ :=
      historical_rank_nine_four_permutation_units_lift S hgen p hp hpp hp9 g
    let hU : Function.Injective (actualForbiddenQuotientAction S p u pu) :=
      (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
    let y : Good := ⟨Projectivization.map (actualForbiddenQuotientAction S p u pu) hU x.val,
      actual_forbidden_quotient_action_maps_allowed_lines S p u pu hU x.val x.prop⟩
    refine ⟨y,?_⟩
    have equivariance (i : Fin 4) :
        actualFourSourceSupportsLine S p y.val (g i) ↔ actualFourSourceSupportsLine S p x.val i :=
      actual_four_source_support_equivariant S p u v g hu hv hpp pu up pv vp uv vu x.val i
    ext i
    rw [memSupport,Finset.mem_map]
    constructor
    · intro hi
      refine ⟨g.symm i,(memSupport x _).mpr ((equivariance _).mp ?_),g.apply_symm_apply i⟩
      rw [Equiv.apply_symm_apply]
      exact hi
    · rintro ⟨j,hj,rfl⟩
      exact (equivariance j).mpr ((memSupport x j).mp hj)
  obtain ⟨start,allowed,inhabited⟩ :=
    actual_nested_four_corner_has_source_on_allowed_line S hgen p hp hpp hp9 phi avoidPhi
  let line : Good := ⟨start,allowed⟩
  have cardinality : Fintype.card Good ≤ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact few
  have all := four_source_incidence_all_of_at_most_three_lines cardinality support transfer line
    ⟨3,(memSupport line 3).mpr inhabited⟩
  refine ⟨start,allowed,fun i j ne => actual_four_source_has_every_target S hgen p hp hpp
    start i j ne ((memSupport line i).mp ?_)⟩
  rw [all]
  exact Finset.mem_univ i
set_option maxHeartbeats 1300000 in
/-- If actual reachability uses exactly four lines of the forbidden plane,
the two remaining lines force the fourth power of every actual unit's
quotient action to be scalar. -/
theorem actual_four_allowed_lines_force_quotient_unit_fourth_scalar
    (p u v : S.transitionMonoid) (hpp : p*p=p)
    (pu : p*u=u) (pv : p*v=v) (uv : u*v=p) (vu : v*u=p)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (four : Nat.card {l : Projectivization Z5 (ActualForbiddenQuotient S p) //
      actualAllowedLine S p l} = 4) :
    ∃ c : Z5, c ≠ 0 ∧ ∀ x : ActualForbiddenQuotient S p,
      (actualForbiddenQuotientAction S p u pu ^ 4) x = c • x := by
  classical
  let Q := ActualForbiddenQuotient S p
  let N := actualForbiddenCommonKernel S p
  let Lines := Projectivization Z5 Q
  let Good := {l : Lines // actualAllowedLine S p l}
  let Bad := {l : Lines // ¬ actualAllowedLine S p l}
  let : Finite Q := Finite.of_surjective N.mkQ N.mkQ_surjective
  let action := actualForbiddenQuotientAction S p u pu
  have injective : Function.Injective action := (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
  let step := Projectivization.map action injective
  have stepInj : Function.Injective step :=
    Projectivization.map_injective (τ := RingHom.id Z5) action injective
  let goodStep (l : Good) : Good := ⟨step l.val,
    actual_forbidden_quotient_action_maps_allowed_lines S p u pu injective l.val l.prop⟩
  have goodOnto : Function.Surjective goodStep := Finite.surjective_of_injective fun x y h =>
    Subtype.ext (stepInj (congrArg (fun a : Good => a.val) h))
  let badStep (l : Bad) : Bad := ⟨step l.val, by
    intro allowed
    obtain ⟨x,hx⟩ := goodOnto ⟨step l.val,allowed⟩
    have equal : x.val = l.val := stepInj (congrArg (fun a : Good => a.val) hx)
    exact l.prop (equal ▸ x.prop)⟩
  have qDim : Module.finrank Z5 Q = 2 :=
    (actual_forbidden_quotient_finrank S p).trans dimTwo
  have hSix : Nat.card Lines = 6 := by
    rw [Projectivization.card_of_finrank_two Z5 Q qDim]
    rw [Nat.card_eq_fintype_card,ZMod.card]
  have total := Nat.card_congr (Equiv.sumCompl (actualAllowedLine S p))
  change Nat.card (Good ⊕ Bad) = Nat.card Lines at total
  rw [Nat.card_sum,hSix] at total
  have badTwo : Nat.card Bad = 2 := by
    change Nat.card Good = 4 at four
    omega
  obtain ⟨a,b,distinct,every⟩ := Nat.card_eq_two_iff.mp badTwo
  have splits (x : Bad) : x = a ∨ x = b := by
    have h : x ∈ ({a,b} : Set Bad) := by rw [every]; trivial
    simpa using h
  have badStepInj : Function.Injective badStep := fun x y h =>
    Subtype.ext (stepInj (congrArg (fun a : Bad => a.val) h))
  have submodulesDifferent : a.val.submodule ≠ b.val.submodule := fun h =>
    distinct (Subtype.ext (Projectivization.submodule_injective h))
  have submoduleStep (x : Bad) : (badStep x).val.submodule = x.val.submodule.map action :=
    projective_submodule_of_injective_linear_map action injective x.val
  apply five_plane_two_lines_preserved_fourth_power_scalar qDim action injective
    a.val.submodule b.val.submodule a.val.finrank_submodule b.val.finrank_submodule submodulesDifferent
  rcases splits (badStep a) with ha | ha
  · have hb : badStep b = b := (splits (badStep b)).resolve_left fun hb =>
      distinct (badStepInj (ha.trans hb.symm))
    exact Or.inl ⟨(submoduleStep a).symm.trans (congrArg (fun x : Bad => x.val.submodule) ha),
      (submoduleStep b).symm.trans (congrArg (fun x : Bad => x.val.submodule) hb)⟩
  · have hb : badStep b = a := (splits (badStep b)).resolve_right fun hb =>
      distinct (badStepInj (ha.trans hb.symm))
    exact Or.inr ⟨(submoduleStep a).symm.trans (congrArg (fun x : Bad => x.val.submodule) ha),
      (submoduleStep b).symm.trans (congrArg (fun x : Bad => x.val.submodule) hb)⟩
/-- For four allowed lines, a three-cycle transports an actual supported
source inside the same line. Four applications restore the line and retain
the semantic three-cycle. -/
theorem actual_four_source_supported_same_line_of_three_cycle_of_four_allowed
    (p u v : S.transitionMonoid) (g : Equiv.Perm (Fin 4))
    (three : g^3 = 1)
    (hu : sem u = fourCornerPermutationMeaning g) (hv : sem v = fourCornerPermutationMeaning g⁻¹)
    (hpp : p*p=p) (pu : p*u=u) (up : u*p=u) (pv : p*v=v) (vp : v*p=v)
    (uv : u*v=p) (vu : v*u=p)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (four : Nat.card {l : Projectivization Z5 (ActualForbiddenQuotient S p) //
      actualAllowedLine S p l} = 4)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i : Fin 4) :
    actualFourSourceSupportsLine S p l (g i) ↔ actualFourSourceSupportsLine S p l i := by
  let f := actualForbiddenQuotientAction S p u pu
  let hf : Function.Injective f := (actualForbiddenQuotientUnit S p u v hpp pu pv uv vu).injective
  let step := Projectivization.map f hf
  obtain ⟨c,_,scalar⟩ := actual_four_allowed_lines_force_quotient_unit_fourth_scalar S p u v
    hpp pu pv uv vu dimTwo four
  have projectiveFixed (q : Projectivization Z5 (ActualForbiddenQuotient S p)) :
      step (step (step (step q))) = q := by
    induction q using Projectivization.ind with
    | h x hx =>
      simp only [step,Projectivization.map_mk]
      apply (Projectivization.mk_eq_mk_iff' Z5 _ _ _ _).mpr
      refine ⟨c,?_⟩
      change c • x = (f^4) x
      exact (scalar x).symm
  have sameSource : g (g (g (g i))) = g i := by
    change (g^4) i = g i
    have power : g^4 = g := calc
      g^4 = g^3 * g := pow_succ g 3
      _ = g := by rw [three,one_mul]
    exact congrArg (fun h : Equiv.Perm (Fin 4) => h i) power
  have transports (q : Projectivization Z5 (ActualForbiddenQuotient S p)) (j : Fin 4) :
      actualFourSourceSupportsLine S p (step q) (g j) ↔ actualFourSourceSupportsLine S p q j :=
    actual_four_source_support_equivariant S p u v g hu hv hpp pu up pv vp uv vu q j
  have fourSteps :=
    (transports (step (step (step l))) (g (g (g i)))).trans
      ((transports (step (step l)) (g (g i))).trans
        ((transports (step l) (g i)).trans (transports l i)))
  rwa [projectiveFixed,sameSource] at fourSteps

set_option maxHeartbeats 1300000 in
/-- With four actually allowed lines, actual cyclic lifts and the two
forbidden lines again force all twelve deletions onto one line. -/
theorem actual_rank_nine_four_all_merges_on_one_line_of_four_allowed
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p)
    (hp9 : rnk(p) = 9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (four : Nat.card {l : Projectivization Z5 (ActualForbiddenQuotient S p) //
      actualAllowedLine S p l} = 4) :
    ∃ l, actualAllowedLine S p l ∧ ∀ i j : Fin 4, j ≠ i →
      Nonempty (ActualFourLineMerge S p l i j) := by
  classical
  obtain ⟨l,allowed,source⟩ :=
    actual_nested_four_corner_has_source_on_allowed_line S hgen p hp hpp hp9 phi avoidPhi
  let support : Finset (Fin 4) := Finset.univ.filter (actualFourSourceSupportsLine S p l)
  have memSupport (i : Fin 4) : i ∈ support ↔ actualFourSourceSupportsLine S p l i := by simp [support]
  have invariant (g : Equiv.Perm (Fin 4)) (three : g^3 = 1) :
      support.map g.toEmbedding = support := by
    obtain ⟨u,v,hu,hv,pu,up,pv,vp,uv,vu⟩ :=
      historical_rank_nine_four_permutation_units_lift S hgen p hp hpp hp9 g
    have keeps (i : Fin 4) : actualFourSourceSupportsLine S p l (g i) ↔
        actualFourSourceSupportsLine S p l i :=
      actual_four_source_supported_same_line_of_three_cycle_of_four_allowed S p u v g three
        hu hv hpp pu up pv vp uv vu dimTwo four l i
    ext i
    rw [Finset.mem_map,memSupport]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (keeps j).mpr ((memSupport j).mp hj)
    · intro hi
      refine ⟨g.symm i,(memSupport _).mpr ((keeps _).mp ?_),g.apply_symm_apply i⟩
      rwa [Equiv.apply_symm_apply]
  have all := four_source_incidence_all_of_two_three_cycles support ⟨3,(memSupport 3).mpr source⟩
    (invariant _ (by decide)) (invariant _ (by decide))
  refine ⟨l,allowed,fun i j ne => actual_four_source_has_every_target S hgen p hp hpp l i j ne
    ((memSupport i).mp ?_)⟩
  rw [all]
  exact Finset.mem_univ i

set_option maxHeartbeats 2500000 in
/-- With different sources and destination away from the second source, the
actual product loses rank. This gives the cross-coordinate incidence on any
common eight-dimensional inverse image of the projective line. -/
theorem actual_four_line_merges_rank_drop
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j k m : Fin 4) (distinct : i ≠ k) (targetAway : j ≠ k)
    (a : ActualFourLineMerge S p l i j) (b : ActualFourLineMerge S p l k m) :
    rnk(a.word * b.word) < 7 := by
  let : Finite (Module.End Z5 (Fin D → Z5)) := Finite.of_injective
    (fun T : Module.End Z5 (Fin D → Z5) => (T : (Fin D → Z5) → Fin D → Z5))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let g : Equiv.Perm (Fin 4) := Equiv.swap i k
  obtain ⟨u,v,hu,_,_,_,_,_,_,_⟩ :=
    historical_rank_nine_four_permutation_units_lift S hgen p hp hpp hp9 g
  have permI : g i = k := Equiv.swap_apply_left i k
  have permK : g k = i := Equiv.swap_apply_right i k
  let out (x : Fin 9) := if collapseFour x = i then j else collapseFour x
  have outNotI (x : Fin 9) : out x ≠ i := by
    dsimp [out]
    split
    · exact a.different
    · assumption
  let aligned := b.word * u * a.word
  have alignedAt (x : Fin 9) : sem aligned x = labelFour (g (out x)) := by
    have away : g (out x) ≠ k := fun h => outNotI x (g.injective (h.trans permI.symm))
    change sem (b.word*u*a.word) x = _
    rw [map_mul,map_mul,b.meaning,hu,a.meaning]
    change labelFour (if collapseFour (labelFour (g (collapseFour (labelFour (out x))))) = k then
      m else collapseFour (labelFour (g (collapseFour (labelFour (out x)))))) = _
    rw [collapseFour_label,collapseFour_label,ite_eq_right away]
  let labels : Fin 3 ↪ Fin 9 := k.succAboveEmb.trans labelFour
  have hits (h : Fin 3) : labels h ∈ Set.range (sem aligned) := by
    let r := g.symm (k.succAbove h)
    have hr : r ≠ i := by
      intro he
      have atR := congrArg g he
      change g (g.symm (k.succAbove h)) = g i at atR
      rw [Equiv.apply_symm_apply,permI] at atR
      exact Fin.succAbove_ne k h atR
    refine ⟨labelFour r,?_⟩
    rw [alignedAt]
    change labelFour (g (if collapseFour (labelFour r) = i then j else
      collapseFour (labelFour r))) = labelFour (k.succAbove h)
    rw [collapseFour_label,ite_eq_right hr]
    exact congrArg labelFour (g.apply_symm_apply _)
  have cnt := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S aligned labels hits
  rw [ZMod.card] at cnt
  have low : 7 ≤ rnk(aligned) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 6 < 3 ^ 9).trans cnt)
  have upper : rnk(aligned) ≤ rnk(b.word) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_range_self b.word.val (u.val (a.word.val x))
  have eqRank : rnk(aligned) = rnk(b.word) := le_antisymm upper (by simpa only [b.rank] using low)
  have fixed : sem b.word (labelFour i) = labelFour i := by
    rw [b.meaning]
    change labelFour (if collapseFour (labelFour i) = k then m else
      collapseFour (labelFour i)) = labelFour i
    rw [collapseFour_label,ite_eq_right distinct]
  have missing (x : Fin 9) : sem (aligned*b.word) x ≠ labelFour i := by
    rw [map_mul]
    change sem aligned (sem b.word x) ≠ _
    rw [alignedAt, b.meaning]
    let start := if collapseFour x = k then m else collapseFour x
    have startAway : start ≠ k := by
      dsimp [start]
      split
      · exact b.different
      · assumption
    have outAway : (if start = i then j else start) ≠ k := by
      split
      · exact targetAway
      · exact startAway
    change labelFour (g (if collapseFour (labelFour start) = i then j else
      collapseFour (labelFour start))) ≠ labelFour i
    rw [collapseFour_label]
    intro he
    exact outAway (g.injective ((labelFour.injective he).trans permK.symm))
  have drop := finite_linear_cover_rank_drop_of_rotated_missing _ sem b.word a.word u
     b.idempotent eqRank (labelFour i) fixed missing
  simpa only [a.rank] using drop

/-- Three weights are legal when all nonempty sub-sums are nonzero. -/
def ThreeZeroSumFreeWeights (w : Fin 3 → Z5) : Prop :=
  ∀ s : Finset (Fin 3), s.Nonempty → ∑ i ∈ s, w i ≠ 0

instance (w : Fin 3 → Z5) : Decidable (ThreeZeroSumFreeWeights w) := by
  unfold ThreeZeroSumFreeWeights
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem historical_three_zero_sum_free_weight_count :
    Fintype.card {w : Fin 3 → Z5 // ThreeZeroSumFreeWeights w} = 16 := by decide

set_option maxHeartbeats 1300000 in
/-- Once there are three surjective zero-sum-free weights on a real rank-seven
ternary prefix, its full-label meanings require more than 10,000 states. -/
theorem actual_rank_seven_ternary_no_three_zero_sum_free_weights
    (hgen : Function.Surjective interpret) (a : S.transitionMonoid)
    (ma : sem a = prefixRetraction (by decide) 3) (ha7 : rnk(a) = 7)
    (weight : a.val.range →ₗ[Z5] (Fin 3 → Z5)) (onto : Function.Surjective weight)
    (legal : ∀ x : S.reachableIn a.val.range,
      (∀ j : Fin 3, historicalPrefixLabel (by decide : 3 ≤ 9) j ∈
        Set.range (S.reachedMeaning Function.injective_id x)) →
      ThreeZeroSumFreeWeights (weight x.val)) : False := by
  classical
  let label := historicalPrefixLabel (by decide : 3 ≤ 9)
  let semantic (f : NineTernarySurjections) : Function.End (Fin 9) := label ∘ f.val
  have source (f : NineTernarySurjections) : ∃ x : S.reachableIn a.val.range,
      S.reachedMeaning Function.injective_id x = semantic f := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id hgen
    funext i
    change sem a (label (f.val i)) = label (f.val i)
    rw [ma]
    exact ite_eq_left (f.val i).isLt
  let encode (f : NineTernarySurjections) := (source f).choose.val
  have injective : Function.Injective encode := by
    intro f g h
    have points : (source f).choose = (source g).choose := Subtype.ext h
    have means : semantic f = semantic g := (source f).choose_spec.symm.trans
      ((congrArg (S.reachedMeaning Function.injective_id) points).trans (source g).choose_spec)
    apply Subtype.ext
    funext i
    exact (Fin.castLE_injective (by decide : 3 ≤ 9)) (congrFun means i)
  have qualifies (f : NineTernarySurjections) : ThreeZeroSumFreeWeights (weight (encode f)) := by
    apply legal (source f).choose
    intro j
    obtain ⟨i, hi⟩ := f.prop j
    exact ⟨i, (congrFun (source f).choose_spec i).trans (congrArg label hi)⟩
  let : Fintype NineTernarySurjections := Fintype.ofFinite _
  have cap := card_le_of_injective_prefix_weights ThreeZeroSumFreeWeights weight onto encode injective qualifies
  rw [historical_three_zero_sum_free_weight_count, ZMod.card, ha7] at cap
  have lower := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  rw [Nat.card_eq_fintype_card] at lower
  exact (by decide : ¬ 18147 ≤ 16 * 5 ^ (7 - 3)) (lower.trans cap)

/-- The inverse image of a projective line in the actual forbidden quotient. -/
abbrev actualFourLineCarrier (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) : Submodule Z5 p.val.range :=
  l.submodule.comap (actualForbiddenCommonKernel S p).mkQ

theorem finrank_preimage_of_surjective_linear_map
    {K E Q : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K E]
    (f : E →ₗ[K] Q) (surjective : Function.Surjective f) (L : Submodule K Q) :
    Module.finrank K (L.comap f) = Module.finrank K L + Module.finrank K f.ker := by
  let M := L.comap f
  have contains : f.ker ≤ M := by
    intro x hx
    change f x ∈ L
    rw [LinearMap.mem_ker.mp hx]
    exact L.zero_mem
  let proj : M →ₗ[K] L :=
    LinearMap.codRestrict L (f.comp M.subtype) (fun x => x.prop)
  have onto : Function.Surjective proj := by
    intro y
    obtain ⟨x,hx⟩ := surjective y.val
    have xin : x ∈ M := by
      change f x ∈ L
      rw [hx]
      exact y.prop
    exact ⟨⟨x,xin⟩,Subtype.ext hx⟩
  have hker : proj.ker = f.ker.comap M.subtype := by
    ext x
    rw [LinearMap.mem_ker,Submodule.mem_comap,LinearMap.mem_ker]
    exact ⟨fun hx => congrArg Subtype.val hx,fun hx => Subtype.ext hx⟩
  have rankNull := proj.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,hker,
    (Submodule.comapSubtypeEquivOfLe contains).finrank_eq] at rankNull
  exact rankNull.symm

set_option maxHeartbeats 500000 in
/-- In the rank-nine, two-dimensional quotient case, the common-line
restriction leaves eight dimensions for the actual operators. -/
theorem actual_four_line_carrier_finrank
    (p : S.transitionMonoid) (hp9 : rnk(p)=9)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) :
    Module.finrank Z5 (actualFourLineCarrier S p l) = 8 := by
  let N := actualForbiddenCommonKernel S p
  have dual := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (forbiddenRestrictionSpace S p.val.range)
  change Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) +
    Module.finrank Z5 N = Module.finrank Z5 p.val.range at dual
  change Module.finrank Z5 p.val.range = 9 at hp9
  have kernel : Module.finrank Z5 N = 7 := by omega
  change Module.finrank Z5 (l.submodule.comap N.mkQ) = 8
  rw [finrank_preimage_of_surjective_linear_map (K := Z5) N.mkQ N.mkQ_surjective,
    l.finrank_submodule,N.ker_mkQ,kernel]

/-- Restrict a concrete rank-seven merge to the common eight-dimensional
carrier. Its whole image is inside the carrier by construction. -/
def actualFourLineMergeRestrict (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4)
    (a : ActualFourLineMerge S p l i j) : Module.End Z5 (actualFourLineCarrier S p l) :=
  LinearMap.codRestrict (actualFourLineCarrier S p l)
    ((actualCornerImageAction S p a.word a.left).comp (actualFourLineCarrier S p l).subtype)
    (fun x => a.projects (actualCornerImageAction S p a.word a.left x.val)
      (LinearMap.mem_range_self a.word.val x.val.val))

theorem actual_four_line_merge_restrict_isIdempotent (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4)
    (a : ActualFourLineMerge S p l i j) :
    IsIdempotentElem (actualFourLineMergeRestrict S p l i j a) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w : S.transitionMonoid => w.val x.val.val) a.idempotent

theorem actual_four_line_merge_mem_restrict_range (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4)
    (a : ActualFourLineMerge S p l i j) (x : actualFourLineCarrier S p l) :
    x ∈ (actualFourLineMergeRestrict S p l i j a).range ↔ x.val.val ∈ a.word.val.range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact LinearMap.mem_range_self a.word.val y.val.val
  · intro hx
    refine ⟨x,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val a.idempotent)).mp hx

theorem actual_four_line_merge_restrict_range_finrank (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4)
    (a : ActualFourLineMerge S p l i j) :
    Module.finrank Z5 (actualFourLineMergeRestrict S p l i j a).range = 7 := by
  let V := p.val.range
  let M := actualFourLineCarrier S p l
  let W := a.word.val.range
  have WV : W ≤ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨a.word.val x,congrArg (fun w : S.transitionMonoid => w.val x) a.left⟩
  have WM : W.comap V.subtype ≤ M := fun x hx => a.projects x hx
  have shape : (actualFourLineMergeRestrict S p l i j a).range = (W.comap V.subtype).comap M.subtype := by
    ext x
    exact actual_four_line_merge_mem_restrict_range S p l i j a x
  rw [shape, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe WM),
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe WV)]
  exact a.rank

theorem actual_four_line_merge_restrict_ker_finrank (p : S.transitionMonoid) (hp9 : rnk(p)=9)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (i j : Fin 4)
    (a : ActualFourLineMerge S p l i j) :
    Module.finrank Z5 (actualFourLineMergeRestrict S p l i j a).ker = 1 := by
  let T := actualFourLineMergeRestrict S p l i j a
  have dim := LinearMap.finrank_range_add_finrank_ker (K := Z5)
    (V := actualFourLineCarrier S p l) (V₂ := actualFourLineCarrier S p l) T
  dsimp only [T] at dim
  rw [actual_four_line_merge_restrict_range_finrank S p l i j a,
    actual_four_line_carrier_finrank S p hp9 dimTwo l] at dim
  omega


set_option maxHeartbeats 900000 in
/-- Real same-source target changes preserve the entire image of the
restricted projection, so the source coordinate can be chosen once. -/
theorem actual_four_line_merge_change_target_preserves_restrict_range
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j k : Fin 4) (different : k ≠ i) (a : ActualFourLineMerge S p l i j) :
    ∃ b : ActualFourLineMerge S p l i k,
      (actualFourLineMergeRestrict S p l i k b).range =
        (actualFourLineMergeRestrict S p l i j a).range := by
  obtain ⟨w,meaning,ww,pw,wp,himage⟩ := historical_rank_seven_four_merge_same_source_same_image S
    hgen p a.word hp hpp i j k different a.meaning a.idempotent a.left a.rank
  let b : ActualFourLineMerge S p l i k := ⟨w,different,meaning,ww,pw,wp,
    (congrArg (fun W : Submodule Z5 (Fin D → Z5) => Module.finrank Z5 W) himage).trans a.rank,
    fun x hx => a.projects x (himage ▸ hx)⟩
  refine ⟨b,?_⟩
  ext x
  rw [actual_four_line_merge_mem_restrict_range,actual_four_line_merge_mem_restrict_range]
  change x.val.val ∈ w.val.range ↔ x.val.val ∈ a.word.val.range
  rw [himage]

/-- Both possible allowed-line counts imply one actual line with every
directed deletion, using the same rank-seven merge predicate. -/
theorem actual_rank_nine_four_all_merges_on_one_line_of_dim_two
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2) :
    ∃ l, actualAllowedLine S p l ∧ ∀ i j : Fin 4, j ≠ i →
      Nonempty (ActualFourLineMerge S p l i j) := by
  let Good := {l : Projectivization Z5 (ActualForbiddenQuotient S p) // actualAllowedLine S p l}
  have bound := (actual_forbidden_plane_allowed_line_count S p dimTwo phi avoidPhi).2
  change Nat.card Good ≤ 4 at bound
  by_cases few : Nat.card Good ≤ 3
  · exact actual_rank_nine_four_all_merges_on_one_line_of_at_most_three_allowed S hgen p hp hpp hp9
      phi avoidPhi few
  · have four : Nat.card Good = 4 := by omega
    exact actual_rank_nine_four_all_merges_on_one_line_of_four_allowed S hgen p hp hpp hp9
      phi avoidPhi dimTwo four
theorem nonzero_killed_in_image_of_rank_drop
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (a b : Module.End K V)
    (drop : Module.finrank K (a*b).range < Module.finrank K b.range) :
    ∃ x : V, x ∈ b.range ∧ x ≠ 0 ∧ a x = 0 := by
  let test : b.range →ₗ[K] V := a.comp b.range.subtype
  have same : test.range = (a*b).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := x.prop
      exact ⟨y,congrArg a hy⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨⟨b y,LinearMap.mem_range_self b y⟩,rfl⟩
  have nontrivialKer : test.ker ≠ ⊥ := by
    intro h
    have dims := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h)
    rw [same] at dims
    exact (lt_irrefl _ (dims ▸ drop))
  obtain ⟨x,hx,nz⟩ := test.ker.ne_bot_iff.mp nontrivialKer
  refine ⟨x.val,x.prop,Subtype.coe_injective.ne nz,?_⟩
  exact LinearMap.mem_ker.mp hx

set_option maxHeartbeats 900000 in
/-- Witness of actual cross-column leakage obstruction, in the ambient
linear state space. The second image contains a nonzero point killed by the
first deletion. -/
theorem actual_four_line_merge_nonzero_killed_image
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j k m : Fin 4) (distinct : i ≠ k) (targetAway : j ≠ k)
    (a : ActualFourLineMerge S p l i j) (b : ActualFourLineMerge S p l k m) :
    ∃ x : Fin D → Z5, x ∈ b.word.val.range ∧ x ≠ 0 ∧ a.word.val x = 0 := by
  have bound := actual_four_line_merges_rank_drop S hgen p hp hpp hp9 l i j k m distinct targetAway a b
  have drop : Module.finrank Z5 (a.word.val*b.word.val).range <
      Module.finrank Z5 b.word.val.range := by
    rw [b.rank]
    exact bound
  exact nonzero_killed_in_image_of_rank_drop (K := Z5) (V := Fin D → Z5) a.word.val b.word.val drop

/-- The deleted image is a subspace of the actual common line carrier. -/
def actualFourLineCarrierLift
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (b : ActualFourLineMerge S p l i j) (x : b.word.val.range) :
    actualFourLineCarrier S p l :=
  let v : p.val.range := ⟨x.val,by
    obtain ⟨z,hz⟩ := x.prop
    exact ⟨b.word.val z,(congrArg (fun t : S.transitionMonoid => t.val z) b.left).trans hz⟩⟩
  ⟨v,b.projects v x.prop⟩

theorem actual_four_line_lift_val
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (b : ActualFourLineMerge S p l i j) (x : b.word.val.range) :
    (actualFourLineCarrierLift S p l i j b x).val.val = x.val := rfl

theorem actual_four_line_restrict_val
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (b : ActualFourLineMerge S p l i j) (x : actualFourLineCarrier S p l) :
    (actualFourLineMergeRestrict S p l i j b x).val.val = b.word.val x.val.val := rfl

set_option maxHeartbeats 1000000 in
/-- Actual cross-column rank loss forces the first one-dimensional
restricted kernel into the second restricted image. -/
theorem actual_four_line_merge_kernel_le_other_range
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j k m : Fin 4) (distinct : i ≠ k) (targetAway : j ≠ k)
    (a : ActualFourLineMerge S p l i j) (b : ActualFourLineMerge S p l k m) :
    (actualFourLineMergeRestrict S p l i j a).ker ≤
      (actualFourLineMergeRestrict S p l k m b).range := by
  let M := actualFourLineCarrier S p l
  let A : Module.End Z5 M := actualFourLineMergeRestrict S p l i j a
  let B : Module.End Z5 M := actualFourLineMergeRestrict S p l k m b
  obtain ⟨x,hx,nz,kill⟩ :=
    actual_four_line_merge_nonzero_killed_image S hgen p hp hpp hp9 l i j k m distinct targetAway a b
  let q : M := actualFourLineCarrierLift S p l k m b ⟨x,hx⟩
  have lift : q.val.val = x := actual_four_line_lift_val S p l k m b ⟨x,hx⟩
  have qNZ : q ≠ 0 := by
    intro h
    have hv := congrArg (fun y : M => y.val.val) h
    exact nz (lift.symm.trans hv)
  have qA : q ∈ A.ker := by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (Subtype.ext (by
      change (actualFourLineMergeRestrict S p l i j a q).val.val = 0
      rw [actual_four_line_restrict_val,lift]
      exact kill))
  have qB : q ∈ B.range := (actual_four_line_merge_mem_restrict_range S p l k m b q).mpr (lift.symm ▸ hx)
  have dim : Module.finrank Z5 A.ker = 1 :=
    actual_four_line_merge_restrict_ker_finrank S p hp9 dimTwo l i j a
  have span : A.ker = Submodule.span Z5 ({q} : Set M) :=
    eq_span_singleton_of_mem_of_finrank_eq_one (K := Z5) (V := M) dim qA qNZ
  change A.ker ≤ B.range
  rw [span,Submodule.span_singleton_le_iff_mem]
  exact qB

set_option maxHeartbeats 500000 in
/-- A deletion leaves the source coordinate of any unaffected label
unchanged. Its update difference lies in the corresponding other image. -/
theorem actual_four_line_merge_preserves_other_coordinate
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j k m : Fin 4) (distinct : i ≠ k) (targetAway : j ≠ k)
    (a : ActualFourLineMerge S p l i j) (b : ActualFourLineMerge S p l k m)
    (form : actualFourLineCarrier S p l →ₗ[Z5] Z5)
    (kernel : form.ker = (actualFourLineMergeRestrict S p l k m b).range)
    (x : actualFourLineCarrier S p l) :
    form (actualFourLineMergeRestrict S p l i j a x) = form x := by
  let M := actualFourLineCarrier S p l
  let A : Module.End Z5 M := actualFourLineMergeRestrict S p l i j a
  let B : Module.End Z5 M := actualFourLineMergeRestrict S p l k m b
  have idem : IsIdempotentElem A := actual_four_line_merge_restrict_isIdempotent S p l i j a
  have inc : A.ker ≤ B.range :=
    actual_four_line_merge_kernel_le_other_range S hgen p hp hpp hp9 dimTwo l i j k m distinct targetAway a b
  have fixed : A (A x) = A x :=
    (LinearMap.IsIdempotentElem.mem_range_iff idem).mp (LinearMap.mem_range_self A x)
  have difference : x - A x ∈ A.ker := by
    exact LinearMap.mem_ker.mpr ((map_sub A x (A x)).trans (sub_eq_zero.mpr fixed.symm))
  have zero : form (x - A x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [kernel]
    exact inc difference
  have equal : form x - form (A x) = 0 := (map_sub form x (A x)).symm.trans zero
  change form (A x) = form x
  exact (sub_eq_zero.mp equal).symm
theorem rank_one_directed_merge_coordinates
    {ι V : Type*} [AddCommGroup V] [Module Z5 V] [FiniteDimensional Z5 V]
    (erase : ι → Module.End Z5 V)
    (action : ∀ i j : ι, j ≠ i → Module.End Z5 V)
    (eraseIdem : ∀ i, IsIdempotentElem (erase i))
    (one : ∀ i, Module.finrank Z5 (erase i).ker = 1)
    (actIdem : ∀ i j (ne : j ≠ i), IsIdempotentElem (action i j ne))
    (same : ∀ i j (ne : j ≠ i), (action i j ne).range = (erase i).range)
    (inc : ∀ i j (ne : j ≠ i) k, k ≠ i → k ≠ j → (action i j ne).ker ≤ (erase k).range) :
    ∃ (form : ι → (V →ₗ[Z5] Z5)) (gain : ∀ i j : ι, j ≠ i → Z5),
      (∀ i, (form i).ker = (erase i).range) ∧
      ∀ i j (ne : j ≠ i),
        (∀ x, form i (action i j ne x) = 0) ∧
        (∀ x, form j (action i j ne x) = form j x + gain i j ne * form i x) ∧
        (∀ x k, k ≠ i → k ≠ j → form k (action i j ne x) = form k x) := by
  classical
  choose form vector vectorKer vectorNorm kernels split using fun i =>
    idempotent_one_dimensional_kernel_coordinate (K := Z5) (V := V)
      (erase i) (eraseIdem i) (one i)
  let gain (i j : ι) (ne : j ≠ i) := -form j (vector i - action i j ne (vector i))
  refine ⟨form,gain,kernels,?_⟩
  intro i j ne
  let next := action i j ne
  obtain ⟨newKer,formula⟩ := same_range_idempotent_coordinate (K := Z5) (V := V)
    (erase i) next (actIdem i j ne) (same i j ne) (form i) (vector i) (split i)
  refine ⟨?_,?_,?_⟩
  · intro x
    apply LinearMap.mem_ker.mp
    rw [kernels,← same i j ne]
    exact LinearMap.mem_range_self next x
  · intro x
    change form j (next x) = _
    rw [formula,map_sub,map_smul,smul_eq_mul]
    dsimp only [gain,next]
    ring
  · intro x k ki kj
    have zero : form k (vector i - next (vector i)) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [kernels]
      exact inc i j ne k ki kj newKer
    change form k (next x) = form k x
    rw [formula,map_sub,map_smul,zero,smul_zero,sub_zero]

private theorem actual_four_line_source_coordinate_guard
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (a : ActualFourLineMerge S p l i j)
    (form : actualFourLineCarrier S p l →ₗ[Z5] Z5)
    (hker : form.ker = (actualFourLineMergeRestrict S p l i j a).range)
    (x : actualFourLineCarrier S p l) (w : S.transitionMonoid)
    (state : w.val S.initial = x.val.val) (hasSource : labelFour i ∈ Set.range (sem w)) :
    form x ≠ 0 := by
  intro zero
  have inRange : x ∈ (actualFourLineMergeRestrict S p l i j a).range := by
    rw [← hker]
    exact LinearMap.mem_ker.mpr zero
  have fixed :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (actual_four_line_merge_restrict_isIdempotent S p l i j a)).mp inRange
  have eval : (a.word*w).val S.initial = w.val S.initial := by
    change a.word.val (w.val S.initial) = w.val S.initial
    rw [state]
    exact congrArg (fun y : actualFourLineCarrier S p l => y.val.val) fixed
  have sound := S.transitionMeaning_eq_of_state_eq Function.injective_id eval
  obtain ⟨z,hz⟩ := hasSource
  have atZ := congrFun sound z
  have localFixed : sem a.word (labelFour i) = labelFour i := by
    rw [map_mul] at atZ
    change sem a.word (sem w z) = sem w z at atZ
    rwa [hz] at atZ
  rw [a.meaning] at localFixed
  change labelFour (if collapseFour (labelFour i) = i then j else
    collapseFour (labelFour i)) = labelFour i at localFixed
  rw [collapseFour_label,ite_eq_left rfl] at localFixed
  exact a.different (labelFour.injective localFixed)

set_option maxHeartbeats 900000 in
/-- Real common-line deletions carry shared source covectors and the complete
directed update. A reachable state containing a source has nonzero covector. -/
theorem actual_four_line_merge_coordinates
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p)) (target : Fin 4 → Fin 4)
    (base : ∀ i, ActualFourLineMerge S p l i (target i)) :
    let M := actualFourLineCarrier S p l
    ∃ form : Fin 4 → (M →ₗ[Z5] Z5),
      (∀ i, (form i).ker = (actualFourLineMergeRestrict S p l i (target i) (base i)).range) ∧
      (∀ (x : M) (w : S.transitionMonoid), w.val S.initial = x.val.val →
        ∀ i, labelFour i ∈ Set.range (sem w) → form i x ≠ 0) ∧
      ∀ (i j : Fin 4), j ≠ i → ∃ (a : ActualFourLineMerge S p l i j) (gain : Z5),
        let act := actualFourLineMergeRestrict S p l i j a
        act.range = (actualFourLineMergeRestrict S p l i (target i) (base i)).range ∧
        (∀ x, form i (act x) = 0) ∧
        (∀ x, form j (act x) = form j x + gain * form i x) ∧
        (∀ x k, k ≠ i → k ≠ j → form k (act x) = form k x) := by
  classical
  let M := actualFourLineCarrier S p l
  let erase (i : Fin 4) : Module.End Z5 M :=
    actualFourLineMergeRestrict S p l i (target i) (base i)
  let choice (i j : Fin 4) (ne : j ≠ i) :=
    actual_four_line_merge_change_target_preserves_restrict_range S hgen p hp hpp l
      i (target i) j ne (base i)
  let word (i j : Fin 4) (ne : j ≠ i) := (choice i j ne).choose
  let action (i j : Fin 4) (ne : j ≠ i) : Module.End Z5 M :=
    actualFourLineMergeRestrict S p l i j (word i j ne)
  have eraseIdem (i : Fin 4) : IsIdempotentElem (erase i) :=
    actual_four_line_merge_restrict_isIdempotent S p l i (target i) (base i)
  have one (i : Fin 4) : Module.finrank Z5 (erase i).ker = 1 :=
    actual_four_line_merge_restrict_ker_finrank S p hp9 dimTwo l i (target i) (base i)
  have actIdem (i j : Fin 4) (ne : j ≠ i) : IsIdempotentElem (action i j ne) :=
    actual_four_line_merge_restrict_isIdempotent S p l i j (word i j ne)
  have same (i j : Fin 4) (ne : j ≠ i) : (action i j ne).range = (erase i).range :=
    (choice i j ne).choose_spec
  have incidence (i j : Fin 4) (ne : j ≠ i) (k : Fin 4) (ki : k ≠ i) (kj : k ≠ j) :
      (action i j ne).ker ≤ (erase k).range :=
    actual_four_line_merge_kernel_le_other_range S hgen p hp hpp hp9 dimTwo l
      i j k (target k) ki.symm kj.symm (word i j ne) (base k)
  let coordinateProof :=
    @rank_one_directed_merge_coordinates (Fin 4) M inferInstance inferInstance inferInstance erase action
  obtain ⟨form,gain,kernels,formula⟩ := coordinateProof eraseIdem one actIdem same incidence
  refine ⟨form,kernels,?_,?_⟩
  · intro x w state i contains
    exact actual_four_line_source_coordinate_guard S p l i (target i) (base i) (form i)
      (kernels i) x w state contains
  · intro i j ne
    exact ⟨word i j ne,gain i j ne,same i j ne,formula i j ne⟩

private abbrev threeOfFour : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private theorem threeOfFour_ne_last (j : Fin 3) : threeOfFour j ≠ 3 := by
  intro h
  have hv := congrArg Fin.val h
  change j.val = 3 at hv
  omega

private theorem actual_four_line_merge_constant_meaning
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j r : Fin 4) (a : ActualFourLineMerge S p l i j)
    (w : S.transitionMonoid) (hw : sem w = Function.const (Fin 9) (labelFour r)) :
    sem (a.word * w) = Function.const (Fin 9) (labelFour (if r = i then j else r)) := by
  rw [map_mul,a.meaning,hw]
  funext x
  change labelFour (if collapseFour (labelFour r) = i then j else
        collapseFour (labelFour r)) = labelFour (if r = i then j else r)
  rw [collapseFour_label]

set_option maxHeartbeats 1450000 in
/-- Real constant words isolate the three leaf coordinates within the
rank-seven range omitting the fourth label. -/
theorem actual_four_line_ternary_axes
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (a : ActualFourLineMerge S p l 3 0)
    (form : Fin 4 → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (lastKernel : (form 3).ker = (actualFourLineMergeRestrict S p l 3 0 a).range)
    (move : ∀ i j : Fin 4, j ≠ i → ActualFourLineMerge S p l i j)
    (clear : ∀ i j (ne : j ≠ i) x,
      form i (actualFourLineMergeRestrict S p l i j (move i j ne) x) = 0)
    (keep : ∀ i j (ne : j ≠ i) x k, k ≠ i → k ≠ j →
      form k (actualFourLineMergeRestrict S p l i j (move i j ne) x) = form k x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val → ∀ i, labelFour i ∈ Set.range (sem w) → form i x ≠ 0)
    (r : Fin 3) :
    ∃ x : (actualFourLineMergeRestrict S p l 3 0 a).range, ∃ w : S.transitionMonoid,
      w.val S.initial = x.val.val.val ∧ sem w = Function.const (Fin 9) (labelFour (threeOfFour r)) ∧
      form (threeOfFour r) x.val ≠ 0 ∧
      ∀ j : Fin 3, j ≠ r → form (threeOfFour j) x.val = 0 := by
  let M := actualFourLineCarrier S p l
  let seed := actualFourLineMergeRestrict S p l 3 0 a
  let t := threeOfFour r
  let i₁ := threeOfFour (r.succAbove 0)
  let i₂ := threeOfFour (r.succAbove 1)
  have tNeI₁ : t ≠ i₁ := fun same => Fin.succAbove_ne r 0 (threeOfFour.injective same).symm
  have tNeI₂ : t ≠ i₂ := fun same => Fin.succAbove_ne r 1 (threeOfFour.injective same).symm
  have i₁NeI₂ : i₁ ≠ i₂ := fun same =>
    (by decide : (0 : Fin 2) ≠ 1) (r.succAboveEmb.injective (threeOfFour.injective same))
  obtain ⟨c,hc⟩ := S.transitionMeaning_surjective hgen Function.injective_id
    (Function.const (Fin 9) (labelFour t))
  let w₀ := a.word * c
  have hW₀ : w₀.val S.initial ∈ a.word.val.range :=
    LinearMap.mem_range_self a.word.val (c.val S.initial)
  let x₀ : M := actualFourLineCarrierLift S p l 3 0 a ⟨w₀.val S.initial,hW₀⟩
  have state₀ : x₀.val.val = w₀.val S.initial :=
    actual_four_line_lift_val S p l 3 0 a ⟨w₀.val S.initial,hW₀⟩
  have mean₀ : sem w₀ = Function.const (Fin 9) (labelFour t) := by
    have hc0 := actual_four_line_merge_constant_meaning S p l 3 0 t a c hc
    have tl : t ≠ 3 := threeOfFour_ne_last r
    simpa only [w₀,ite_eq_right tl] using hc0
  let a₁ := move i₁ t tNeI₁
  let a₂ := move i₂ t tNeI₂
  let x₁ : M := actualFourLineMergeRestrict S p l i₁ t a₁ x₀
  let x₂ : M := actualFourLineMergeRestrict S p l i₂ t a₂ x₁
  let w₁ := a₁.word * w₀
  let w₂ := a₂.word * w₁
  have state₁ : x₁.val.val = w₁.val S.initial := by
    change (actualFourLineMergeRestrict S p l i₁ t a₁ x₀).val.val =
      a₁.word.val (w₀.val S.initial)
    exact (actual_four_line_restrict_val S p l i₁ t a₁ x₀).trans (congrArg a₁.word.val state₀)
  have state₂ : x₂.val.val = w₂.val S.initial := by
    change (actualFourLineMergeRestrict S p l i₂ t a₂ x₁).val.val =
      a₂.word.val (w₁.val S.initial)
    exact (actual_four_line_restrict_val S p l i₂ t a₂ x₁).trans (congrArg a₂.word.val state₁)
  have mean₁ : sem w₁ = Function.const (Fin 9) (labelFour t) := by
    have h₁ := actual_four_line_merge_constant_meaning S p l i₁ t t a₁ w₀ mean₀
    simpa only [w₁,ite_eq_right tNeI₁] using h₁
  have mean₂ : sem w₂ = Function.const (Fin 9) (labelFour t) := by
    have h₂ := actual_four_line_merge_constant_meaning S p l i₂ t t a₂ w₁ mean₁
    simpa only [w₂,ite_eq_right tNeI₂] using h₂
  have inside₀ : x₀ ∈ seed.range :=
    (actual_four_line_merge_mem_restrict_range S p l 3 0 a x₀).mpr (state₀.symm ▸ hW₀)
  have zero₀ : form 3 x₀ = 0 := LinearMap.mem_ker.mp (lastKernel.symm ▸ inside₀)
  have zero₁ : form 3 x₁ = 0 :=
    (keep i₁ t tNeI₁ x₀ 3 (threeOfFour_ne_last _).symm (threeOfFour_ne_last r).symm).trans zero₀
  have zero₂ : form 3 x₂ = 0 :=
    (keep i₂ t tNeI₂ x₁ 3 (threeOfFour_ne_last _).symm (threeOfFour_ne_last r).symm).trans zero₁
  have inside₂ : x₂ ∈ seed.range := lastKernel ▸ LinearMap.mem_ker.mpr zero₂
  have present : labelFour t ∈ Set.range (sem w₂) := ⟨0,by rw [mean₂]; rfl⟩
  have target : form t x₂ ≠ 0 := guard x₂ w₂ state₂.symm t present
  have clear₁ : form i₁ x₂ = 0 :=
    (keep i₂ t tNeI₂ x₁ i₁ i₁NeI₂ tNeI₁.symm).trans (clear i₁ t tNeI₁ x₀)
  have clear₂ : form i₂ x₂ = 0 := clear i₂ t tNeI₂ x₁
  refine ⟨⟨x₂,inside₂⟩,w₂,state₂.symm,mean₂,target,?_⟩
  intro j ne
  have alternatives : j = r.succAbove 0 ∨ j = r.succAbove 1 := by
    fin_cases r <;> fin_cases j <;> first | exact (ne rfl).elim | decide
  rcases alternatives with h | h
  · rw [h]; exact clear₁
  · rw [h]; exact clear₂

theorem coordinate_weight_surjective_of_axes
    {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module Z5 V] (weight : V →ₗ[Z5] (ι → Z5))
    (axes : ∀ i : ι, ∃ x, weight x i ≠ 0 ∧ ∀ j, j ≠ i → weight x j = 0) :
    Function.Surjective weight := by
  classical
  choose x nonzero otherZero using axes
  intro target
  refine ⟨∑ i : ι, (target i * (weight (x i) i)⁻¹) • x i,?_⟩
  funext j
  rw [map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [mul_assoc,inv_mul_cancel₀ (nonzero j),mul_one]
  · intro i _ ne
    rw [otherZero i j ne.symm,mul_zero]
  · simp

def actualFourLineThreeWeights
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin 4 → (actualFourLineCarrier S p l →ₗ[Z5] Z5)) (scale : Fin 3 → Z5) :
    actualFourLineCarrier S p l →ₗ[Z5] (Fin 3 → Z5) :=
  LinearMap.pi (fun i : Fin 3 => scale i • form (threeOfFour i))

private theorem actual_four_line_three_weight_apply
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin 4 → (actualFourLineCarrier S p l →ₗ[Z5] Z5)) (scale : Fin 3 → Z5)
    (x : actualFourLineCarrier S p l) (i : Fin 3) :
    actualFourLineThreeWeights S p l form scale x i = scale i * form (threeOfFour i) x := rfl

set_option maxHeartbeats 950000 in
/-- Every nonzero rescaling of the three leaf forms is surjective on the
actual rank-seven range, because each axis has a real constant-word witness. -/
theorem actual_four_line_ternary_weights_surjective
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (a : ActualFourLineMerge S p l 3 0)
    (form : Fin 4 → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (lastKernel : (form 3).ker = (actualFourLineMergeRestrict S p l 3 0 a).range)
    (move : ∀ i j : Fin 4, j ≠ i → ActualFourLineMerge S p l i j)
    (clear : ∀ i j (ne : j ≠ i) x,
      form i (actualFourLineMergeRestrict S p l i j (move i j ne) x) = 0)
    (keep : ∀ i j (ne : j ≠ i) x k, k ≠ i → k ≠ j →
      form k (actualFourLineMergeRestrict S p l i j (move i j ne) x) = form k x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val → ∀ i, labelFour i ∈ Set.range (sem w) → form i x ≠ 0)
    (scale : Fin 3 → Z5) (nonzero : ∀ i, scale i ≠ 0) :
    let W := (actualFourLineMergeRestrict S p l 3 0 a).range
    Function.Surjective ((actualFourLineThreeWeights S p l form scale).comp W.subtype) := by
  let W := (actualFourLineMergeRestrict S p l 3 0 a).range
  let weight : W →ₗ[Z5] (Fin 3 → Z5) :=
    (actualFourLineThreeWeights S p l form scale).comp W.subtype
  have eval (x : W) (i : Fin 3) : weight x i = scale i * form (threeOfFour i) x.val := rfl
  have axes (i : Fin 3) : ∃ x : W, weight x i ≠ 0 ∧ ∀ j, j ≠ i → weight x j = 0 := by
    obtain ⟨x,w,_,_,focus,elsewhere⟩ :=
      actual_four_line_ternary_axes S hgen p l a form lastKernel move clear keep guard i
    refine ⟨x,?_,?_⟩
    · rw [eval]
      exact mul_ne_zero (nonzero i) focus
    · intro j ne
      rw [eval,elsewhere j ne,mul_zero]
  change Function.Surjective weight
  let complete := @coordinate_weight_surjective_of_axes (Fin 3) W inferInstance W.addCommMonoid W.module weight
  exact complete axes
private theorem ternary_finset_cases (s : Finset (Fin 3)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0,1} ∨ s = {0,2} ∨
      s = {1,2} ∨ s = {0,1,2} := by
  revert s
  decide

private theorem three_zero_sum_free_of_seven_checks (w : Fin 3 → Z5)
    (one₀ : w 0 ≠ 0) (one₁ : w 1 ≠ 0) (one₂ : w 2 ≠ 0)
    (pair₀₁ : w 0 + w 1 ≠ 0) (pair₀₂ : w 0 + w 2 ≠ 0)
    (pair₁₂ : w 1 + w 2 ≠ 0) (all : w 0 + w 1 + w 2 ≠ 0) :
    ThreeZeroSumFreeWeights w := by
  intro s nonempty
  rcases ternary_finset_cases s with h | h | h | h | h | h | h | h
  · exact False.elim (Finset.not_nonempty_empty (h ▸ nonempty))
  · simpa [h] using one₀
  · simpa [h] using one₁
  · simpa [h] using one₂
  · simpa [h,Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] using pair₀₁
  · simpa [h,Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] using pair₀₂
  · simpa [h,Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] using pair₁₂
  · have excluded : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3)) := by decide
    simpa [h,Finset.sum_insert excluded,Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),add_assoc] using all

/-- Three additive forms have no nonempty zero sum when the two transfers
can put each subset at the hub. Clearing the hub witnesses the only pair
that does not contain it. -/
private theorem three_weight_legality_from_transfers
    {X : Type*} (weight : X → Fin 3 → Z5) (reachable : X → Prop)
    (present : X → Fin 3 → Prop) (move₁ move₂ clear₀ : X → X)
    (guard : ∀ x, reachable x → ∀ i, present x i → weight x i ≠ 0)
    (closed₁ : ∀ x, reachable x → reachable (move₁ x))
    (closed₂ : ∀ x, reachable x → reachable (move₂ x))
    (closed₀ : ∀ x, reachable x → reachable (clear₀ x))
    (target₁ : ∀ x, present x 0 ∨ present x 1 → present (move₁ x) 0)
    (target₂ : ∀ x, present x 0 ∨ present x 2 → present (move₂ x) 0)
    (clearKeepsOne : ∀ x, present x 1 → present (clear₀ x) 1)
    (add₁ : ∀ x, weight (move₁ x) 0 = weight x 0 + weight x 1)
    (add₂ : ∀ x, weight (move₂ x) 0 = weight x 0 + weight x 2)
    (moveOneKeepsTwo : ∀ x, weight (move₁ x) 2 = weight x 2)
    (clears : ∀ x, weight (clear₀ x) 0 = 0)
    (clearOne : ∀ x, weight (clear₀ x) 1 = weight x 1)
    (clearTwo : ∀ x, weight (clear₀ x) 2 = weight x 2)
    (start : X) (hs : reachable start) (full : ∀ i, present start i) :
    ThreeZeroSumFreeWeights (weight start) := by
  have seen₁ := target₁ start (Or.inl (full 0))
  have seen₂ := target₂ start (Or.inl (full 0))
  have seen₁₂ := target₂ (move₁ start) (Or.inl seen₁)
  have seenRest₁ := target₁ (clear₀ start) (Or.inr (clearKeepsOne start (full 1)))
  have seenRest₁₂ := target₂ (move₁ (clear₀ start)) (Or.inl seenRest₁)
  have r₁ := closed₁ start hs
  have r₂ := closed₂ start hs
  have r₁₂ := closed₂ (move₁ start) r₁
  have rr := closed₀ start hs
  have rr₁ := closed₁ (clear₀ start) rr
  have rr₁₂ := closed₂ (move₁ (clear₀ start)) rr₁
  refine three_zero_sum_free_of_seven_checks (weight start)
    (guard start hs 0 (full 0)) (guard start hs 1 (full 1)) (guard start hs 2 (full 2))
    (add₁ start ▸ guard (move₁ start) r₁ 0 seen₁)
    (add₂ start ▸ guard (move₂ start) r₂ 0 seen₂) ?_ ?_
  · have value : weight (move₂ (move₁ (clear₀ start))) 0 =
        weight start 1 + weight start 2 := by
      rw [add₂,add₁,moveOneKeepsTwo,clears,clearOne,clearTwo,zero_add]
    exact value ▸ guard (move₂ (move₁ (clear₀ start))) rr₁₂ 0 seenRest₁₂
  · have value : weight (move₂ (move₁ start)) 0 =
        weight start 0 + weight start 1 + weight start 2 := by
      rw [add₂,add₁,moveOneKeepsTwo]
    exact value ▸ guard (move₂ (move₁ start)) r₁₂ 0 seen₁₂

private theorem actual_four_line_merge_word_updates_label
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (a : ActualFourLineMerge S p l i j) (w : S.transitionMonoid)
    (r : Fin 4) (present : labelFour r ∈ Set.range (sem w)) :
    labelFour (if r = i then j else r) ∈ Set.range (sem (a.word*w)) := by
  obtain ⟨x,hx⟩ := present
  refine ⟨x,?_⟩
  rw [map_mul]
  change sem a.word (sem w x) = _
  rw [hx,a.meaning]
  change labelFour (if collapseFour (labelFour r) = i then j else collapseFour (labelFour r)) = _
  rw [collapseFour_label]

private theorem actual_four_line_merge_word_updates_state
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (a : ActualFourLineMerge S p l i j)
    (x : actualFourLineCarrier S p l) (w : S.transitionMonoid)
    (aligned : w.val S.initial = x.val.val) :
    (a.word*w).val S.initial = (actualFourLineMergeRestrict S p l i j a x).val.val :=
  (congrArg a.word.val aligned).trans (actual_four_line_restrict_val S p l i j a x).symm

private def normalizedFourLineScale (first second : Z5) (i : Fin 3) : Z5 :=
  if i = 0 then 1 else if i = 1 then first else second

private theorem normalized_four_line_scale_nonzero (first second : Z5)
    (firstNZ : first ≠ 0) (secondNZ : second ≠ 0) (i : Fin 3) :
    normalizedFourLineScale first second i ≠ 0 := by
  fin_cases i
  · exact one_ne_zero
  · exact firstNZ
  · exact secondNZ

set_option maxHeartbeats 1100000 in
/-- The normalized forms of a reachable full ternary state pass all seven
nonempty subset checks. The words read the stored actual semantics. -/
theorem actual_four_line_normalized_weights_legal
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (form : Fin 4 → (actualFourLineCarrier S p l →ₗ[Z5] Z5))
    (moveOne : ActualFourLineMerge S p l 1 0) (moveTwo : ActualFourLineMerge S p l 2 0)
    (clearHub : ActualFourLineMerge S p l 0 3) (c₁ c₂ : Z5)
    (c₁NZ : c₁ ≠ 0) (c₂NZ : c₂ ≠ 0)
    (addOne : ∀ x, form 0 (actualFourLineMergeRestrict S p l 1 0 moveOne x) =
      form 0 x + c₁ * form 1 x)
    (addTwo : ∀ x, form 0 (actualFourLineMergeRestrict S p l 2 0 moveTwo x) =
      form 0 x + c₂ * form 2 x)
    (oneKeepsTwo : ∀ x, form 2 (actualFourLineMergeRestrict S p l 1 0 moveOne x) = form 2 x)
    (hubGone : ∀ x, form 0 (actualFourLineMergeRestrict S p l 0 3 clearHub x) = 0)
    (oneKept : ∀ x, form 1 (actualFourLineMergeRestrict S p l 0 3 clearHub x) = form 1 x)
    (twoKept : ∀ x, form 2 (actualFourLineMergeRestrict S p l 0 3 clearHub x) = form 2 x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val → ∀ i, labelFour i ∈ Set.range (sem w) → form i x ≠ 0)
    (x : actualFourLineCarrier S p l) (w : S.transitionMonoid) (hx : w.val S.initial = x.val.val)
    (full : ∀ i : Fin 3, labelFour (threeOfFour i) ∈ Set.range (sem w)) :
    ThreeZeroSumFreeWeights (actualFourLineThreeWeights S p l form
      (normalizedFourLineScale c₁ c₂) x) := by
  let M := actualFourLineCarrier S p l
  let Pair := M × S.transitionMonoid
  let weight (z : Pair) := actualFourLineThreeWeights S p l form (normalizedFourLineScale c₁ c₂) z.1
  let aligned (z : Pair) := z.2.val S.initial = z.1.val.val
  let present (z : Pair) (i : Fin 3) := labelFour (threeOfFour i) ∈ Set.range (sem z.2)
  let step (i j : Fin 4) (a : ActualFourLineMerge S p l i j) (z : Pair) : Pair :=
    ⟨actualFourLineMergeRestrict S p l i j a z.1,a.word*z.2⟩
  let go₁ := step 1 0 moveOne
  let go₂ := step 2 0 moveTwo
  let cut := step 0 3 clearHub
  have guard' (z : Pair) (h : aligned z) (i : Fin 3) (seen : present z i) : weight z i ≠ 0 := by
    change actualFourLineThreeWeights S p l form (normalizedFourLineScale c₁ c₂) z.1 i ≠ 0
    rw [actual_four_line_three_weight_apply]
    exact mul_ne_zero (normalized_four_line_scale_nonzero c₁ c₂ c₁NZ c₂NZ i)
      (guard z.1 z.2 h (threeOfFour i) seen)
  have closed (i j : Fin 4) (a : ActualFourLineMerge S p l i j) (z : Pair) (h : aligned z) :
      aligned (step i j a z) :=
    actual_four_line_merge_word_updates_state S p l i j a z.1 z.2 h
  have reach₁ (z : Pair) (h : present z 0 ∨ present z 1) : present (go₁ z) 0 := by
    change labelFour 0 ∈ Set.range (sem (moveOne.word*z.2))
    rcases h with hz | ho
    · have next := actual_four_line_merge_word_updates_label S p l 1 0 moveOne z.2 0 hz
      simpa only [ite_eq_right (by decide : (0 : Fin 4) ≠ 1)] using next
    · have next := actual_four_line_merge_word_updates_label S p l 1 0 moveOne z.2 1 ho
      have same : (if (1 : Fin 4) = 1 then (0 : Fin 4) else 1) = 0 := by decide
      rw [same] at next
      exact next
  have reach₂ (z : Pair) (h : present z 0 ∨ present z 2) : present (go₂ z) 0 := by
    change labelFour 0 ∈ Set.range (sem (moveTwo.word*z.2))
    rcases h with hz | ht
    · have next := actual_four_line_merge_word_updates_label S p l 2 0 moveTwo z.2 0 hz
      simpa only [ite_eq_right (by decide : (0 : Fin 4) ≠ 2)] using next
    · have next := actual_four_line_merge_word_updates_label S p l 2 0 moveTwo z.2 2 ht
      have same : (if (2 : Fin 4) = 2 then (0 : Fin 4) else 2) = 0 := by decide
      rw [same] at next
      exact next
  have reachCut (z : Pair) (h : present z 1) : present (cut z) 1 := by
    change labelFour 1 ∈ Set.range (sem (clearHub.word*z.2))
    have next := actual_four_line_merge_word_updates_label S p l 0 3 clearHub z.2 1 h
    simpa only [ite_eq_right (by decide : (1 : Fin 4) ≠ 0)] using next
  have val₀ (z : Pair) : weight z 0 = form 0 z.1 :=
    (actual_four_line_three_weight_apply S p l form (normalizedFourLineScale c₁ c₂) z.1 0).trans
      (one_mul _)
  have val₁ (z : Pair) : weight z 1 = c₁ * form 1 z.1 := rfl
  have val₂ (z : Pair) : weight z 2 = c₂ * form 2 z.1 := rfl
  have one (z : Pair) : weight (go₁ z) 0 = weight z 0 + weight z 1 := by
    rw [val₀ (go₁ z),val₀ z,val₁ z]
    exact addOne z.1
  have two (z : Pair) : weight (go₂ z) 0 = weight z 0 + weight z 2 := by
    rw [val₀ (go₂ z),val₀ z,val₂ z]
    exact addTwo z.1
  have keeps₂ (z : Pair) : weight (go₁ z) 2 = weight z 2 :=
    (val₂ (go₁ z)).trans ((congrArg (fun a : Z5 => c₂*a) (oneKeepsTwo z.1)).trans (val₂ z).symm)
  have cut₀ (z : Pair) : weight (cut z) 0 = 0 := (val₀ (cut z)).trans (hubGone z.1)
  have cut₁ (z : Pair) : weight (cut z) 1 = weight z 1 :=
    (val₁ (cut z)).trans ((congrArg (fun a : Z5 => c₁*a) (oneKept z.1)).trans (val₁ z).symm)
  have cut₂ (z : Pair) : weight (cut z) 2 = weight z 2 :=
    (val₂ (cut z)).trans ((congrArg (fun a : Z5 => c₂*a) (twoKept z.1)).trans (val₂ z).symm)
  change ThreeZeroSumFreeWeights (weight (x,w))
  let finish := @three_weight_legality_from_transfers Pair weight aligned present go₁ go₂ cut
  exact finish guard' (closed 1 0 moveOne) (closed 2 0 moveTwo) (closed 0 3 clearHub)
    reach₁ reach₂ reachCut one two keeps₂ cut₀ cut₁ cut₂ (x,w) hx full
private theorem actual_four_line_transfer_gain_ne_zero
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (a : ActualFourLineMerge S p l i j)
    (form : Fin 4 → (actualFourLineCarrier S p l →ₗ[Z5] Z5)) (gain : Z5)
    (add : ∀ x, form j (actualFourLineMergeRestrict S p l i j a x) =
      form j x + gain * form i x)
    (guard : ∀ (x : actualFourLineCarrier S p l) (w : S.transitionMonoid),
      w.val S.initial = x.val.val → ∀ k, labelFour k ∈ Set.range (sem w) → form k x ≠ 0)
    (x : actualFourLineCarrier S p l) (w : S.transitionMonoid)
    (aligned : w.val S.initial = x.val.val) (source : labelFour i ∈ Set.range (sem w))
    (absentTarget : form j x = 0) :
    gain ≠ 0 := by
  have present : labelFour j ∈ Set.range (sem (a.word*w)) := by
    have h := actual_four_line_merge_word_updates_label S p l i j a w i source
    have identity : (if i = i then j else i) = j := by simp
    rw [identity] at h
    exact h
  have state := actual_four_line_merge_word_updates_state S p l i j a x w aligned
  have nz := guard (actualFourLineMergeRestrict S p l i j a x) (a.word*w) state j present
  intro empty
  exact nz (by rw [add x,absentTarget,empty,zero_mul,zero_add])

private def actualFourLineCarrierLiftLinear
    (p : S.transitionMonoid) (l : Projectivization Z5 (ActualForbiddenQuotient S p))
    (i j : Fin 4) (b : ActualFourLineMerge S p l i j) :
    b.word.val.range →ₗ[Z5] actualFourLineCarrier S p l where
  toFun := actualFourLineCarrierLift S p l i j b
  map_add' := fun x y => Subtype.ext (Subtype.ext (by rfl))
  map_smul' := fun c x => Subtype.ext (Subtype.ext (by rfl))

set_option maxHeartbeats 2600000 in
/-- Two independent forbidden directions in the actual rank-nine corner are
impossible. All directed mergers have a common carrier; their actual words
supply three surjective and zero-sum-free ternary weights. -/
theorem actual_rank_nine_four_excludes_two_dim_forbidden
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (dimTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2) :
    False := by
  classical
  obtain ⟨l,_,onLine⟩ := actual_rank_nine_four_all_merges_on_one_line_of_dim_two S hgen p hp hpp hp9
    phi avoidPhi dimTwo
  let alt (i : Fin 4) : Fin 4 := if i = 0 then 1 else 0
  have altDifferent (i : Fin 4) : alt i ≠ i := by
    fin_cases i <;> decide
  let base (i : Fin 4) := (onLine i (alt i) (altDifferent i)).some
  let seed : ActualFourLineMerge S p l 3 0 := base 3
  let M := actualFourLineCarrier S p l
  let W := (actualFourLineMergeRestrict S p l 3 0 seed).range
  obtain ⟨form,kernels,guard,actions⟩ :=
    actual_four_line_merge_coordinates S hgen p hp hpp hp9 dimTwo l alt base
  choose move gain same clear add keep using actions
  have lastKernel : (form 3).ker = W := kernels 3
  let a₁ := move 1 0 (by decide)
  let a₂ := move 2 0 (by decide)
  let a₀ := move 0 3 (by decide)
  let c₁ := gain 1 0 (by decide)
  let c₂ := gain 2 0 (by decide)
  have gain₁ : c₁ ≠ 0 := by
    obtain ⟨x,w,align,meaning,_,other⟩ :=
      actual_four_line_ternary_axes S hgen p l seed form lastKernel move clear keep guard 1
    have present : labelFour (1 : Fin 4) ∈ Set.range (sem w) := ⟨0,by rw [meaning]; rfl⟩
    exact actual_four_line_transfer_gain_ne_zero S p l 1 0 a₁ form c₁ (add 1 0 (by decide))
      guard x.val w align present (other 0 (by decide))
  have gain₂ : c₂ ≠ 0 := by
    obtain ⟨x,w,align,meaning,_,other⟩ :=
      actual_four_line_ternary_axes S hgen p l seed form lastKernel move clear keep guard 2
    have present : labelFour (2 : Fin 4) ∈ Set.range (sem w) := ⟨0,by rw [meaning]; rfl⟩
    exact actual_four_line_transfer_gain_ne_zero S p l 2 0 a₂ form c₂ (add 2 0 (by decide))
      guard x.val w align present (other 0 (by decide))
  let scales := normalizedFourLineScale c₁ c₂
  let weightIn : M →ₗ[Z5] (Fin 3 → Z5) := actualFourLineThreeWeights S p l form scales
  let embed := actualFourLineCarrierLiftLinear S p l 3 0 seed
  let weight : seed.word.val.range →ₗ[Z5] (Fin 3 → Z5) := weightIn.comp embed
  have ontoLocal : Function.Surjective (weightIn.comp W.subtype) :=
    actual_four_line_ternary_weights_surjective S hgen p l seed form lastKernel move clear keep guard
      scales (normalized_four_line_scale_nonzero c₁ c₂ gain₁ gain₂)
  have onto : Function.Surjective weight := by
    intro target
    obtain ⟨x,hx⟩ := ontoLocal target
    have inside : x.val.val.val ∈ seed.word.val.range :=
      (actual_four_line_merge_mem_restrict_range S p l 3 0 seed x.val).mp x.prop
    let y : seed.word.val.range := ⟨x.val.val.val,inside⟩
    have genuine : embed y = x.val := Subtype.ext (Subtype.ext (by rfl))
    refine ⟨y,?_⟩
    change weightIn (embed y) = target
    rw [genuine]
    exact hx
  have semantic : sem seed.word = prefixRetraction (by decide) 3 := by
    rw [seed.meaning]
    funext j
    fin_cases j <;> decide
  apply actual_rank_seven_ternary_no_three_zero_sum_free_weights S hgen seed.word semantic seed.rank weight onto
  intro x full
  let w := x.prop.choose
  let y := embed x.val
  have aligned : w.val S.initial = y.val.val := x.prop.choose_spec
  have has (i : Fin 3) : labelFour (threeOfFour i) ∈ Set.range (sem w) := full i
  change ThreeZeroSumFreeWeights (weightIn y)
  exact actual_four_line_normalized_weights_legal S p l form a₁ a₂ a₀ c₁ c₂ gain₁ gain₂
    (add 1 0 (by decide)) (add 2 0 (by decide)) (keep 1 0 (by decide) · 2 (by decide) (by decide))
    (clear 0 3 (by decide)) (keep 0 3 (by decide) · 1 (by decide) (by decide))
    (keep 0 3 (by decide) · 2 (by decide) (by decide)) guard y w aligned has
/-- At an actual rank-nine four-label prefix, global forbidden covectors
restrict to at most one dimension. -/
theorem historical_rank_nine_forbidden_restriction_finrank_le_one
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 4) (hpp : p*p=p) (hp9 : rnk(p)=9)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoidPhi : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 1 := by
  have bound := historical_rank_nine_forbidden_restriction_finrank_le_two S hgen p hp hpp hp9 phi avoidPhi
  by_contra! more
  have exactlyTwo : Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) = 2 := by omega
  exact actual_rank_nine_four_excludes_two_dim_forbidden S hgen p hp hpp hp9 phi avoidPhi exactlyTwo

end Actual

end Fugue
