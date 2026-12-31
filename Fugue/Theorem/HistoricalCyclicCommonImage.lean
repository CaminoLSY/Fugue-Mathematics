import Fugue.Theorem.HistoricalActualCyclicLifts

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

/-- The actual constant word from the first two cyclic erasures loses at
least one dimension of the first erasure image. -/
theorem historical_cyclic_first_constant_word_rank_le_four
    (p : S.transitionMonoid) (d : HistoricalCyclicRankFiveErasures S p) :
    let w := d.first.word * d.second.word * d.first.word
    sem w = transformationConstant 1 ∧ rnk(w) ≤ 4 := by
  let a := d.first.word
  let b := d.second.word
  let w := a * b * a
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have hb : sem b = ternaryErasure 0 2 := d.second.meaning
  have haa : a * a = a := d.first.idempotent
  have hw : sem w = transformationConstant 1 := by
    simp only [w, map_mul, ha, hb]
    funext i
    fin_cases i <;> decide
  have haL : a * w = w := by simp only [w, ← mul_assoc, haa]
  have haR : w * a = w := by simp only [w, mul_assoc, haa]
  have hr : w.val.range ≤ a.val.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨w.val x, congrArg (fun t : S.transitionMonoid => t.val x) haL⟩
  refine ⟨hw, ?_⟩
  by_contra hn
  change ¬ rnk(w) ≤ 4 at hn
  have ha5 : rnk(a) = 5 := d.first.imageRank
  have lower : rnk(a) ≤ rnk(w) := by omega
  have eq := Submodule.eq_of_le_of_finrank_le hr lower
  obtain ⟨n, hn, hpow⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb
    a.val w.val eq (congrArg Subtype.val haR)
  have hword : w ^ n = a := Subtype.ext hpow
  have hconst : IsIdempotentElem (transformationConstant (1 : Fin 9)) := by
    funext i
    rfl
  have words := congrArg sem hword
  rw [map_pow, ha, hw, hconst.pow_eq hn.ne'] at words
  have bad := congrFun words (0 : Fin 9)
  change (1 : Fin 9) = 0 at bad
  exact (by decide : (1 : Fin 9) ≠ 0) bad


set_option maxHeartbeats 850000 in
/-- The common erasure image is at most three-dimensional. If its codimension
in the first constant word's image is at most one, some linear functional is
nonzero on every actual history state. -/
theorem historical_cyclic_common_image_ceiling_and_forbidden_hyperplane
    (p : S.transitionMonoid) (d : HistoricalCyclicRankFiveErasures S p) :
    let w := d.first.word * d.second.word * d.first.word
    let common := d.first.word.val.range ⊓ d.second.word.val.range ⊓ d.third.word.val.range
    Module.finrank Z5 common ≤ 3 ∧
      (rnk(w) ≤ Module.finrank Z5 common + 1 →
        ∃ phi : (Fin D → Z5) →ₗ[Z5] Z5,
          phi ≠ 0 ∧ ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) := by
  classical
  let a := d.first.word
  let b := d.second.word
  let c := d.third.word
  let w := a * b * a
  let C := a.val.range ⊓ b.val.range ⊓ c.val.range
  let R := w.val.range
  let gap := (c.val - 1).comp R.subtype
  change Module.finrank Z5 C ≤ 3 ∧ (Module.finrank Z5 R ≤ Module.finrank Z5 C + 1 → _)
  have hw := historical_cyclic_first_constant_word_rank_le_four S p d
  change sem w = transformationConstant 1 ∧ Module.finrank Z5 R ≤ 4 at hw
  have hFix (t : S.transitionMonoid) (ht : t * t = t) {x} (hx : x ∈ t.val.range) :
      t.val x = x :=
    (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val ht)).mp hx
  have hCR : C ≤ R := by
    intro x hx
    obtain ⟨⟨ha, hb⟩, _⟩ := (show x ∈ (a.val.range ⊓ b.val.range) ⊓ c.val.range from hx)
    refine ⟨x, ?_⟩
    change a.val (b.val (a.val x)) = x
    rw [hFix a d.first.idempotent ha, hFix b d.second.idempotent hb,
      hFix a d.first.idempotent ha]
  let atWord (t : S.transitionMonoid) : R :=
    ⟨w.val (t.val S.initial), LinearMap.mem_range_self w.val _⟩
  have avoids (t : S.transitionMonoid) : gap (atWord t) ≠ 0 := by
    intro hbad
    have hzero : c.val (w.val (t.val S.initial)) = w.val (t.val S.initial) :=
      sub_eq_zero.mp hbad
    have hstate : ((c * w) * t).val S.initial = (w * t).val S.initial := hzero
    have hmeaning := S.transitionMeaning_eq_of_state_eq Function.injective_id hstate
    have hC : sem c = ternaryErasure 1 0 := d.third.meaning
    have hLeft : sem ((c * w) * t) =
        ternaryErasure 1 0 * transformationConstant 1 * sem t := by
      rw [map_mul sem (c * w) t, map_mul sem c w, hw.1, hC]
    have hRight : sem (w * t) = transformationConstant 1 * sem t := by
      rw [map_mul sem w t, hw.1]
    rw [hLeft, hRight] at hmeaning
    have bad := congrFun hmeaning (0 : Fin 9)
    change (0 : Fin 9) = 1 at bad
    exact (by decide : (0 : Fin 9) ≠ 1) bad
  let intoKer : C →ₗ[Z5] gap.ker := (Submodule.inclusion hCR).codRestrict gap.ker fun x => by
    apply LinearMap.mem_ker.mpr
    change c.val x.val - x.val = 0
    have hC : x.val ∈ c.val.range := (Submodule.mem_inf.mp x.prop).2
    rw [hFix c d.third.idempotent hC, sub_self]
  have hInj : Function.Injective intoKer := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : gap.ker => z.val.val) h)
  have nullLarge := LinearMap.finrank_le_finrank_of_injective hInj
  have counts := gap.finrank_range_add_finrank_ker
  have positive : 0 < Module.finrank Z5 gap.range := by
    have nz : (⟨gap (atWord 1), LinearMap.mem_range_self gap _⟩ : gap.range) ≠ 0 := by
      intro he
      exact avoids 1 (congrArg Subtype.val he)
    let : Nontrivial gap.range := ⟨_, 0, nz⟩
    exact Module.finrank_pos
  refine ⟨by omega, ?_⟩
  intro hLarge
  have hSmall : Module.finrank Z5 gap.range ≤ 1 := by omega
  obtain ⟨i, hi⟩ : ∃ i, (gap (atWord 1)) i ≠ 0 := by
    by_contra hn
    apply avoids 1
    funext j
    by_contra hj
    exact hn ⟨j, hj⟩
  let project : gap.range →ₗ[Z5] Z5 := (LinearMap.proj i).comp gap.range.subtype
  let v : gap.range := ⟨gap (atWord 1), LinearMap.mem_range_self gap _⟩
  have hv : project v ≠ 0 := hi
  have onto : Function.Surjective project := by
    intro z
    refine ⟨(z * (project v)⁻¹) • v, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
  have hdim : Module.finrank Z5 gap.range = Module.finrank Z5 Z5 := by
    rw [Module.finrank_self]
    omega
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr onto
  let phi : (Fin D → Z5) →ₗ[Z5] Z5 := (LinearMap.proj i).comp ((c.val - 1) * w.val)
  have hAvoid (t : S.transitionMonoid) : phi (t.val S.initial) ≠ 0 := by
    intro hz
    let image : gap.range := ⟨gap (atWord t), LinearMap.mem_range_self gap _⟩
    have he : project image = project 0 := by
      rw [map_zero]
      exact hz
    exact avoids t (congrArg (fun x : gap.range => x.val) (hinj he))
  exact ⟨phi, fun hz => hAvoid 1 (by rw [hz, LinearMap.zero_apply]), hAvoid⟩


/-- The same constant word preserves a surjection onto the three-dimensional
pair quotient, so its actual rank lies between three and four. -/
theorem historical_cyclic_first_constant_word_rank_ge_three
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) :
    3 ≤ rnk(d.first.word * d.second.word * d.first.word) := by
  let a := d.first.word
  let b := d.second.word
  let w := a * b * a
  let J := a.val.ker ⊔ b.val.ker
  have kerPair := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp
    d.first.meaning d.second.meaning d.first.rightAbsorbed d.second.rightAbsorbed hp7
  have rankQ := finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7
    d.first.imageRank d.second.imageRank kerPair
  have qA := idempotent_preserves_kernel_quotient a.val
    (congrArg Subtype.val d.first.idempotent) J le_sup_left
  have qB := idempotent_preserves_kernel_quotient b.val
    (congrArg Subtype.val d.second.idempotent) J le_sup_right
  let record := J.mkQ.comp w.val.range.subtype
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨x, rfl⟩ := J.mkQ_surjective q
    refine ⟨⟨w.val x, LinearMap.mem_range_self w.val x⟩, ?_⟩
    change J.mkQ (a.val (b.val (a.val x))) = J.mkQ x
    rw [qA, qB, qA]
  change 3 ≤ Module.finrank Z5 w.val.range
  have counts := record.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, rankQ] at counts
  omega

end Actual

end Fugue
