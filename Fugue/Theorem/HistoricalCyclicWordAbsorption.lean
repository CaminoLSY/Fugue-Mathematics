import Fugue.Theorem.HistoricalActualConstantFirstRank

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" a ")" => Module.finrank Z5 (LinearMap.range (Subtype.val a))

set_option maxHeartbeats 1200000 in
/-- First-step rank three forces a word absorption directly on the actual
transition monoid. No coordinate normal form or order-three lift is used. -/
theorem historical_cyclic_word_absorption_of_first_constant_rank_three
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p)
    (rankABA : rnk(d.first.word * d.second.word * d.first.word) = 3) :
    d.first.word * d.second.word * d.first.word = d.first.word * d.second.word ∧
    d.second.word * d.third.word * d.second.word = d.second.word * d.third.word := by
  let a := d.first.word
  let b := d.second.word
  let c := d.third.word
  let u := d.advance
  let v := d.reverse
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have hb : sem b = ternaryErasure 0 2 := d.second.meaning
  have haP : a * p = a := d.first.rightAbsorbed
  have hbP : b * p = b := d.second.rightAbsorbed
  have hTwo := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  let labels : Fin 2 ↪ Fin 9 := ⟨fun i => if i = 0 then 2 else 1, by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hit(i : Fin 2) : labels i ∈ Set.range (sem (b * a)) := by
    refine ⟨i.castLE (by decide),?_⟩
    rw [map_mul sem b a,hb,ha]
    fin_cases i <;> decide
  have rBA : 5 ≤ rnk(b * a) := hTwo _ labels hit
  have bRange : (b * a).val.range = b.val.range :=
    Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range a.val b.val)
      (d.second.imageRank.le.trans rBA)
  have wordRanges : (a * b * a).val.range = (a * b).val.range := by
    rw [mul_assoc]
    change (a.val.comp (b * a).val).range = (a.val.comp b.val).range
    rw [LinearMap.range_comp, LinearMap.range_comp, bRange]
  have rAB : rnk(a*b) = 3 := by rw [← wordRanges]; exact rankABA
  have kerPair := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb haP hbP hp7
  have hQ : Module.finrank Z5 Q = 3 := finrank_pair_kernel_quotient_of_relative_ranks
    p.val a.val b.val hp7 d.first.imageRank d.second.imageRank kerPair
  have qA := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val d.first.idempotent)
    J le_sup_left
  have qB := idempotent_preserves_kernel_quotient b.val (congrArg Subtype.val d.second.idempotent)
    J le_sup_right
  let R := (a*b).val.range
  let project := J.mkQ.comp R.subtype
  have onto : Function.Surjective project := by
    intro q
    obtain ⟨x,rfl⟩ := J.mkQ_surjective q
    refine ⟨⟨(a*b).val x,LinearMap.mem_range_self _ _⟩,?_⟩
    change J.mkQ (a.val (b.val x)) = J.mkQ x
    rw [qA,qB]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rAB.trans hQ.symm)).mpr onto
  have hAbs : a*b*a = a*b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hy : (a*b*a).val x ∈ R := by
      change (a*b*a).val x ∈ (a*b).val.range
      rw [← wordRanges]
      exact LinearMap.mem_range_self _ x
    let y : R := ⟨(a*b*a).val x,hy⟩
    let z : R := ⟨(a*b).val x,LinearMap.mem_range_self _ x⟩
    have hEq : project y = project z := by
      change J.mkQ (a.val (b.val (a.val x))) = J.mkQ (a.val (b.val x))
      rw [qA,qB,qA,qA,qB]
    exact congrArg (fun y : R => y.val) (hinj hEq)
  have conj (x y : S.transitionMonoid) (hx : x*p=x) :
      (u*x*v) * (u*y*v) = u*(x*y)*v := by
    calc
      _ = u*x*(v*u)*y*v := by simp only [mul_assoc]
      _ = _ := by rw [show v*u=p from d.reverseAdvance,mul_assoc u x p,hx,mul_assoc u x y]
  have abP : a*b*p = a*b := by rw [mul_assoc,hbP]
  have bForm : b = u*a*v := d.firstToSecond.symm
  have cForm : c = u*b*v := d.secondToThird.symm
  refine ⟨hAbs,?_⟩
  calc
    b*c*b = (u*a*v)*(u*b*v)*(u*a*v) :=
      congrArg₂ (·*·) (congrArg₂ (·*·) bForm cForm) bForm
    _ = u*(a*b*a)*v := by rw [conj a b haP,conj (a*b) a abP]
    _ = u*(a*b)*v := by rw [hAbs]
    _ = b*c := (conj a b haP).symm.trans (congrArg₂ (·*·) bForm.symm cForm.symm)


/-- The selected actual cyclic erasures satisfy word absorption, using the
certified first-step rank without an additional rank hypothesis. -/
theorem historical_cyclic_word_absorption_from_actual_erasures
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) :
    d.first.word * d.second.word * d.first.word = d.first.word * d.second.word ∧
    d.second.word * d.third.word * d.second.word = d.second.word * d.third.word :=
  historical_cyclic_word_absorption_of_first_constant_rank_three S hgen p hp hpp hp7 d
    (historical_cyclic_first_constant_word_rank_three S hgen p hp hpp hp7 d)

end Actual

end Fugue
