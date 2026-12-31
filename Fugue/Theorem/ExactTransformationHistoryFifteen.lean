/-
# Exact transformation history: rank-one obstructions in prefix corners

The star takes up to five leaves in each prefix from size four to nine.
The discarded label is 0 and the transfer sink is 1. All semantic maps act
on the original nine-point input set.
Checked finite calculations supply the rank-alignment witnesses.
-/

import Fugue.Theorem.HistoricalTransformationCorner
import Fugue.Theorem.HistoricalStarCount

namespace Fugue

private def cornerProjection (stage : Fin 6) : Function.End (Fin 9) :=
  prefixRetraction (by decide) (stage.val + 4)

private def leafCount (stage : Fin 6) : ℕ := min (stage.val + 3) 5

local instance (stage : Fin 6) : NeZero (leafCount stage) :=
  ⟨by simp [leafCount]⟩

private def leafLabel (stage : Fin 6) (j : Fin (leafCount stage)) : Fin 9 :=
  ⟨j.val + 1, by
    have h := Nat.min_le_right (stage.val + 3) 5
    have hj := j.isLt
    unfold leafCount at hj
    omega⟩

private def readLeaf (stage : Fin 6) (x : Fin 9) : Option (Fin (leafCount stage)) :=
  if h : 1 ≤ x.val ∧ x.val < leafCount stage + 1 then some ⟨x.val - 1, by omega⟩ else none

private def collapseLeaf (stage : Fin 6) (dest : Fin 9) (source : Fin (leafCount stage)) : Function.End (Fin 9) :=
  fun x => if cornerProjection stage x = leafLabel stage source then dest else cornerProjection stage x

private def eraseLeaf (stage : Fin 6) (j : Fin (leafCount stage)) : Function.End (Fin 9) := collapseLeaf stage 0 j

private def liftLeaf (stage : Fin 6) (j : Fin (leafCount stage)) : Function.End (Fin 9) := collapseLeaf stage (leafLabel stage 0) j

private def skipLabel (stage : Fin 6) (missing : Fin (leafCount stage)) (position : Fin (stage.val + 3)) : Fin 9 :=
  if position.val < (leafLabel stage missing).val then ⟨position.val, by have := stage.isLt; omega⟩
  else ⟨position.val + 1, by have := stage.isLt; omega⟩

private theorem skipLabel_injective :
    ∀ (stage : Fin 6) (j : Fin (leafCount stage)), Function.Injective (skipLabel stage j) := by
  have check : ∀ (stage : Fin 6) (j : Fin (leafCount stage)) (i k : Fin (stage.val + 3)),
      skipLabel stage j i = skipLabel stage j k → i = k := by decide
  exact fun stage j _ _ h => check stage j _ _ h

private def keptLabels (stage : Fin 6) (missing : Fin (leafCount stage)) : Fin (stage.val + 3) ↪ Fin 9 :=
  ⟨skipLabel stage missing, skipLabel_injective stage missing⟩

private theorem projected_of_small (stage : Fin 6) (x : Fin 9) (hx : x.val < stage.val + 4) : cornerProjection stage x = x :=
  ite_eq_left hx

private theorem project_twice (stage : Fin 6) (x : Fin 9) : cornerProjection stage (cornerProjection stage x) = cornerProjection stage x := by
  by_cases hx : x.val < stage.val + 4
  · exact congrArg (cornerProjection stage) (projected_of_small stage x hx)
  · have hzero : cornerProjection stage x = 0 := ite_eq_right hx
    exact (congrArg (cornerProjection stage) hzero).trans
      ((projected_of_small stage 0 (by omega)).trans hzero.symm)

private theorem collapse_idem (stage : Fin 6) (dest : Fin 9) (j : Fin (leafCount stage)) (hd : dest.val < stage.val + 4) :
    collapseLeaf stage dest j * collapseLeaf stage dest j = collapseLeaf stage dest j := by
  funext x
  change collapseLeaf stage dest j (collapseLeaf stage dest j x) = collapseLeaf stage dest j x
  by_cases hx : cornerProjection stage x = leafLabel stage j
  · simp [collapseLeaf, hx, projected_of_small stage dest hd]
  · simp [collapseLeaf, hx, project_twice stage]

private theorem collapse_left (stage : Fin 6) (dest : Fin 9) (j : Fin (leafCount stage)) (hd : dest.val < stage.val + 4) :
    cornerProjection stage * collapseLeaf stage dest j = collapseLeaf stage dest j := by
  funext x
  change cornerProjection stage (collapseLeaf stage dest j x) = collapseLeaf stage dest j x
  by_cases hx : cornerProjection stage x = leafLabel stage j
  · simp [collapseLeaf, hx, projected_of_small stage dest hd]
  · simp [collapseLeaf, hx, project_twice stage]

private theorem collapse_right (stage : Fin 6) (dest : Fin 9) (j : Fin (leafCount stage)) :
    collapseLeaf stage dest j * cornerProjection stage = collapseLeaf stage dest j := by
  funext x
  change collapseLeaf stage dest j (cornerProjection stage x) = collapseLeaf stage dest j x
  simp [collapseLeaf, project_twice stage]

private theorem collapse_retains : ∀ (stage : Fin 6) (dest : Fin 9) (j : Fin (leafCount stage)) (i : Fin (stage.val + 3)),
    collapseLeaf stage dest j (skipLabel stage j i) = skipLabel stage j i := by decide

private theorem collapse_omits : ∀ (stage : Fin 6) (dest : Fin 9) (j : Fin (leafCount stage)) (x : Fin 9),
    dest ≠ leafLabel stage j → collapseLeaf stage dest j x ≠ leafLabel stage j := by
  intro stage dest j x hne
  unfold collapseLeaf
  split <;> assumption

private theorem leaf_in_prefix : ∀ (stage : Fin 6) (j : Fin (leafCount stage)), (leafLabel stage j).val < stage.val + 4 := by decide

private theorem zero_ne_leaf : ∀ (stage : Fin 6) (j : Fin (leafCount stage)), (0 : Fin 9) ≠ leafLabel stage j := by decide

private theorem sink_ne_leaf : ∀ (stage : Fin 6) (j : Fin (leafCount stage)), j ≠ 0 → leafLabel stage 0 ≠ leafLabel stage j := by decide

private theorem erase_absorbs_lift (stage : Fin 6) (j : Fin (leafCount stage)) (hj : j ≠ 0) :
    eraseLeaf stage j * liftLeaf stage j = liftLeaf stage j := by
  funext x
  have hleft : cornerProjection stage (liftLeaf stage j x) = liftLeaf stage j x :=
    congrFun (collapse_left stage _ j (leaf_in_prefix stage 0)) x
  have hne : liftLeaf stage j x ≠ leafLabel stage j := collapse_omits stage _ j x (sink_ne_leaf stage j hj)
  change (if cornerProjection stage (liftLeaf stage j x) = leafLabel stage j then (0 : Fin 9) else _) = _
  rw [hleft, ite_eq_right hne]

private theorem erase_fixes_other_leaf : ∀ (stage : Fin 6) (j k : Fin (leafCount stage)), j ≠ k →
    eraseLeaf stage k (leafLabel stage j) = leafLabel stage j := by decide

private def alignmentInput (stage : Fin 6) (j k : Fin (leafCount stage)) (x : Fin 9) : Fin 9 :=
  if x = leafLabel stage j then leafLabel stage k else x

-- On the image that omits j, moving k to j aligns it with the image omitting k.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem aligned_retains : ∀ (stage : Fin 6) (dest : Fin 9) (j k : Fin (leafCount stage))
    (i : Fin (stage.val + 3)), j ≠ k →
    eraseLeaf stage k (collapseLeaf stage (leafLabel stage j) k
      (collapseLeaf stage dest j (alignmentInput stage j k (skipLabel stage k i)))) = skipLabel stage k i := by decide

private theorem rotated_omits : ∀ (stage : Fin 6) (dest : Fin 9) (j k : Fin (leafCount stage)) (x : Fin 9),
    j ≠ k → dest ≠ leafLabel stage j → dest ≠ leafLabel stage k →
    eraseLeaf stage k (collapseLeaf stage (leafLabel stage j) k (collapseLeaf stage dest j (eraseLeaf stage k x))) ≠
      leafLabel stage j := by decide

private theorem aligned_omits : ∀ (stage : Fin 6) (dest : Fin 9) (j k : Fin (leafCount stage)) (x : Fin 9),
    eraseLeaf stage k (collapseLeaf stage (leafLabel stage j) k (collapseLeaf stage dest j x)) ≠ leafLabel stage k := by decide

private theorem projected_leaf : ∀ (stage : Fin 6) (j : Fin (leafCount stage)), cornerProjection stage (leafLabel stage j) = leafLabel stage j := by decide

private theorem read_leaf_value : ∀ (stage : Fin 6) (j : Fin (leafCount stage)), readLeaf stage (leafLabel stage j) = some j := by decide

private theorem collapse_read : ∀ (stage : Fin 6) (d : Fin 9) (j : Fin (leafCount stage)) (x : Fin 9),
    readLeaf stage (collapseLeaf stage d j x) = if readLeaf stage x = some j then readLeaf stage d else readLeaf stage x := by decide

private theorem read_zero : ∀ stage : Fin 6, readLeaf stage 0 = none := by decide

private theorem leafLabel_injective (stage : Fin 6) : Function.Injective (leafLabel stage) := by
  intro i j h
  apply Fin.ext
  have heq : i.val + 1 = j.val + 1 := congrArg Fin.val h
  omega

private theorem meaning_at {f g : Function.End (Fin 9)} (h : f = g) (x : Fin 9) :
    f x = g x := congrArg (fun t : Function.End (Fin 9) => t x) h

private theorem meaning_mul_at (f g : Function.End (Fin 9)) (x : Fin 9) :
    (f * g) x = f (g x) := rfl

private theorem keptLabels_apply (stage : Fin 6) (j : Fin (leafCount stage)) (i : Fin (stage.val + 3)) : keptLabels stage j i = skipLabel stage j i := rfl

private theorem aligned_range (stage : Fin 6) (dest : Fin 9) (j k : Fin (leafCount stage)) (hjk : j ≠ k) (i : Fin (stage.val + 3)) :
    keptLabels stage k i ∈ Set.range (eraseLeaf stage k * collapseLeaf stage (leafLabel stage j) k * collapseLeaf stage dest j) := by
  refine ⟨alignmentInput stage j k (skipLabel stage k i), ?_⟩
  rw [meaning_mul_at, meaning_mul_at, keptLabels_apply stage]
  exact aligned_retains stage dest j k i hjk

private theorem aligned_product_avoids (stage : Fin 6) (dest : Fin 9) (j k : Fin (leafCount stage)) (x : Fin 9) :
    (eraseLeaf stage k * collapseLeaf stage (leafLabel stage j) k * collapseLeaf stage dest j) x ≠ leafLabel stage k := by
  rw [meaning_mul_at, meaning_mul_at]
  exact aligned_omits stage dest j k x

private theorem rotated_product_avoids (stage : Fin 6) (dest : Fin 9) (j k : Fin (leafCount stage)) (x : Fin 9)
    (hjk : j ≠ k) (hdj : dest ≠ leafLabel stage j) (hdk : dest ≠ leafLabel stage k) :
    (eraseLeaf stage k * collapseLeaf stage (leafLabel stage j) k * collapseLeaf stage dest j * eraseLeaf stage k) x ≠
      leafLabel stage j := by
  rw [meaning_mul_at, meaning_mul_at, meaning_mul_at]
  exact rotated_omits stage dest j k x hjk hdj hdk

private theorem restricted_incidence_of_drop
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p a b : Module.End K V) (hal : p * a = a)
    (hbl : p * b = b) (hbr : b * p = b)
    (hker : Module.finrank K (linearCornerRestrict p a hal).ker = 1)
    (hdrop : Module.finrank K (a * b).range < Module.finrank K b.range) :
    (linearCornerRestrict p a hal).ker ≤ (linearCornerRestrict p b hbl).range := by
  have hABl : p * (a * b) = a * b := by rw [← mul_assoc, hal]
  have hABr : (a * b) * p = a * b := by rw [mul_assoc, hbr]
  have hrank := linearCornerRestrict_finrank_range p (a * b) hABl hABr
  rw [linearCornerRestrict_mul p a b hal hbl] at hrank
  apply (one_dimensional_kernel_le_range_iff_comp_finrank_lt _ _ hker).mpr
  change Module.finrank K (linearCornerRestrict p a hal * linearCornerRestrict p b hbl).range < _
  rw [hrank, linearCornerRestrict_finrank_range p b hbl hbr]
  exact hdrop

section Corner

variable (stage : Fin 6)

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
local notation "Z5" => ZMod 5
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "meaning" => S.transitionMeaning (fun _ _ h => h)
local notation "oprank(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

/-- Uniform lower bound for all lifts with at least `stage + 3` image labels. -/
private def CornerLowerBound (r : ℕ) : Prop :=
  ∀ (q : S.transitionMonoid) (labels : Fin (stage.val + 3) ↪ Fin 9),
    (∀ i, labels i ∈ Set.range (meaning q)) → r ≤ oprank(q)

private theorem corner_rank
    (r : ℕ) (low : CornerLowerBound stage S r)
    (p q : S.transitionMonoid) (hp : meaning p = cornerProjection stage)
    (hpdim : oprank(p) = r + 1) (hl : p * q = q) (hr : q * p = q)
    (labels : Fin (stage.val + 3) ↪ Fin 9) (hlabels : ∀ i, labels i ∈ Set.range (meaning q))
    (missing : Fin 9) (hm : missing.val < stage.val + 4) (hmiss : ∀ x, meaning q x ≠ missing) :
    oprank(q) = r := by
  exact linear_corner_rank_eq_of_missing _ meaning p q r hpdim hl hr (low q labels hlabels)
    missing ((meaning_at hp missing).trans (projected_of_small stage missing hm)) hmiss

private theorem exists_collapse_in_corner (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1) (dest : Fin 9) (j : Fin (leafCount stage))
    (hd : dest.val < stage.val + 4) (hdj : dest ≠ leafLabel stage j) :
    ∃ a : S.transitionMonoid, meaning a = collapseLeaf stage dest j ∧ a * a = a ∧
      p * a = a ∧ a * p = a ∧ oprank(a) = r := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  obtain ⟨a, ha, haa, hal, har⟩ := finite_idempotent_corner_lift
    meaning (S.transitionMeaning_surjective hgen (fun _ _ h => h))
    p hpp (collapseLeaf stage dest j) (collapse_idem stage dest j hd)
    (hp.symm ▸ collapse_left stage dest j hd) (hp.symm ▸ collapse_right stage dest j)
  refine ⟨a, ha, haa, hal, har, ?_⟩
  exact corner_rank stage S r low p a hp hpdim hal har
    (keptLabels stage j) (by
      rw [ha]
      exact fun i => ⟨skipLabel stage j i, collapse_retains stage dest j i⟩)
    (leafLabel stage j) (leaf_in_prefix stage j) (by rw [ha]; exact fun t => collapse_omits stage dest j t hdj)

private theorem exists_transfer_matching_erase (hgen : Function.Surjective interpret)
    (p a : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1) (j : Fin (leafCount stage)) (hj : j ≠ 0)
    (ha : meaning a = eraseLeaf stage j) (haa : a * a = a) (hal : p * a = a) (hadim : oprank(a) = r) :
    ∃ q : S.transitionMonoid, meaning q = liftLeaf stage j ∧ q * q = q ∧
      p * q = q ∧ q * p = q ∧ q.val.range = a.val.range := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  obtain ⟨q, hq, hqq, hpq, hqp, haq⟩ := finite_idempotent_corner_lift_left_absorbed
    meaning (S.transitionMeaning_surjective hgen (fun _ _ h => h))
    p a hpp haa hal (liftLeaf stage j) (collapse_idem stage _ j (leaf_in_prefix stage 0))
    (ha.symm ▸ erase_absorbs_lift stage j hj) (hp.symm ▸ collapse_right stage _ j)
  have hdim := corner_rank stage S r low p q hp hpdim hpq hqp (keptLabels stage j)
    (fun i => ⟨skipLabel stage j i, (meaning_at hq _).trans (collapse_retains stage _ j i)⟩)
    (leafLabel stage j) (leaf_in_prefix stage j)
    (fun x h => collapse_omits stage _ j x (sink_ne_leaf stage j hj) ((meaning_at hq x).symm.trans h))
  have hle : q.val.range ≤ a.val.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨q.val x, congrArg (fun t : S.transitionMonoid => t.val x) haq⟩
  exact ⟨q, hq, hqq, hpq, hqp, Submodule.eq_of_le_of_finrank_le hle (by rw [hdim, hadim])⟩

set_option maxHeartbeats 400000 in
private theorem concrete_product_drop (hgen : Function.Surjective interpret)
    (p a b : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1) (dest : Fin 9) (j k : Fin (leafCount stage))
    (hjk : j ≠ k) (hdj : dest ≠ leafLabel stage j) (hdk : dest ≠ leafLabel stage k)
    (ha : meaning a = collapseLeaf stage dest j) (hb : meaning b = eraseLeaf stage k)
    (har : a * p = a) (hbl : p * b = b) (hbb : b * b = b)
    (hadim : oprank(a) = r) (hbdim : oprank(b) = r) :
    oprank(a * b) < oprank(b) := by
  obtain ⟨u, hu, _, _, _, _⟩ := exists_collapse_in_corner stage S hgen p hp hpp r low hpdim
    (leafLabel stage j) k (leaf_in_prefix stage j) (fun h => hjk (leafLabel_injective stage h))
  have hleft : p * (b * u * a) = b * u * a := by
    calc
      p * (b * u * a) = p * b * u * a := by simp only [mul_assoc]
      _ = b * u * a := by rw [hbl]
  have hright : (b * u * a) * p = b * u * a := by rw [mul_assoc, har]
  have hsem : meaning (b * u * a) = eraseLeaf stage k * collapseLeaf stage (leafLabel stage j) k *
      collapseLeaf stage dest j := by rw [map_mul, map_mul, hb, hu, ha]
  have hlabels (i : Fin (stage.val + 3)) : keptLabels stage k i ∈ Set.range (meaning (b * u * a)) := by
    rw [hsem]
    exact aligned_range stage dest j k hjk i
  have homits (x : Fin 9) : meaning (b * u * a) x ≠ leafLabel stage k := fun h =>
    aligned_product_avoids stage dest j k x ((meaning_at hsem x).symm.trans h)
  have hAlign : oprank(b * u * a) = r := corner_rank
    stage S r low p (b * u * a) hp hpdim hleft hright (keptLabels stage k) hlabels (leafLabel stage k)
    (leaf_in_prefix stage k) homits
  have hfix : meaning b (leafLabel stage j) = leafLabel stage j :=
    (meaning_at hb (leafLabel stage j)).trans (erase_fixes_other_leaf stage j k hjk)
  have hrotated : meaning (b * u * a * b) =
      (eraseLeaf stage k * collapseLeaf stage (leafLabel stage j) k * collapseLeaf stage dest j) * eraseLeaf stage k :=
    (map_mul meaning (b * u * a) b).trans
      (congrArg₂ (fun f g : Function.End (Fin 9) => f * g) hsem hb)
  have hmissing (x : Fin 9) : meaning (b * u * a * b) x ≠ leafLabel stage j := fun h =>
    rotated_product_avoids stage dest j k x hjk hdj hdk ((meaning_at hrotated x).symm.trans h)
  have hdrop : oprank(a * b) < oprank(a) := finite_linear_cover_rank_drop_of_rotated_missing
    (MonoidHom.mrange (FreeMonoid.lift S.step)) meaning b a u hbb (hAlign.trans hbdim.symm)
    (leafLabel stage j) hfix hmissing
  exact hdrop.trans_le (le_of_eq (hadim.trans hbdim.symm))

private theorem decode_operator (q : S.transitionMonoid) :
    S.decode (q.val S.initial) = meaning q := by
  obtain ⟨w, hw⟩ := q.property
  have hq : (FreeMonoid.lift S.step).mrangeRestrict w = q := Subtype.ext hw
  have hstate := congrArg (fun f : Module.End Z5 (Fin D → Z5) => S.decode (f S.initial)) hw.symm
  have hread : S.decode ((FreeMonoid.lift S.step) w S.initial) =
      (interpret w : Fin 9 → Fin 9) := S.exact_observation w
  have hsem := (S.transitionMeaning_word (fun _ _ h => h) w).symm.trans (congrArg meaning hq)
  exact hstate.trans (hread.trans
    (congrArg (fun f : Function.End (Fin 9) => (f : Fin 9 → Fin 9)) hsem))

private def cornerReachable (p : S.transitionMonoid) (y : p.val.range) : Prop :=
  ∃ w : S.transitionMonoid, w.val S.initial = (y : Fin D → Z5)

private theorem corner_action (p q : S.transitionMonoid) (hleft : p * q = q)
    (y : p.val.range) (hy : cornerReachable S p y) :
    let next := linearCornerRestrict p.val q.val (congrArg Subtype.val hleft) y
    cornerReachable S p next ∧ S.decode next = fun t => meaning q (S.decode y t) := by
  obtain ⟨w, hw⟩ := hy
  have hprod : (q * w).val S.initial = q.val y := by
    change q.val (w.val S.initial) = q.val y
    rw [hw]
  refine ⟨⟨q * w, hprod⟩, ?_⟩
  change S.decode (q.val y) = fun t => meaning q (S.decode y t)
  have hread : S.decode y = meaning w :=
    (congrArg S.decode hw).symm.trans (decode_operator S w)
  have hwords : (meaning (q * w) : Fin 9 → Fin 9) = fun t => meaning q (meaning w t) :=
    congrArg (fun f : Function.End (Fin 9) => (f : Fin 9 → Fin 9)) (map_mul meaning q w)
  exact (congrArg S.decode hprod.symm).trans ((decode_operator S _).trans
    (hwords.trans (congrArg (fun f : Fin 9 → Fin 9 => fun t => meaning q (f t)) hread.symm)))

private theorem prefix_has_all_leaves (p : S.transitionMonoid) (hp : meaning p = cornerProjection stage) :
    ∃ x : p.val.range, cornerReachable S p x ∧
      ∀ j : Fin (leafCount stage), ∃ t : Fin 9, readLeaf stage (S.decode x t) = some j := by
  let x : p.val.range := ⟨p.val S.initial, LinearMap.mem_range_self p.val S.initial⟩
  refine ⟨x, ⟨p, rfl⟩, ?_⟩
  intro j
  use leafLabel stage j
  change readLeaf stage (S.decode (p.val S.initial) (leafLabel stage j)) = some j
  have hdecode : S.decode (p.val S.initial) = (cornerProjection stage : Fin 9 → Fin 9) :=
    (decode_operator S p).trans (congrArg (fun f : Function.End (Fin 9) => (f : Fin 9 → Fin 9)) hp)
  exact (congrArg (readLeaf stage) (congrFun hdecode _)).trans
    ((congrArg (readLeaf stage) (projected_leaf stage j)).trans (read_leaf_value stage j))

private theorem prefix_weight_coordinates (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1) :
    ∃ w : p.val.range →ₗ[Z5] (Fin (leafCount stage) → Z5), Function.Surjective w ∧
      ∀ y, cornerReachable S p y →
        (∀ j : Fin (leafCount stage), ∃ t : Fin 9, readLeaf stage (S.decode y t) = some j) →
        StarNonzeroSubsets (w y) := by
  classical
  choose e he heIdem heL heR heRank using
    fun j : Fin (leafCount stage) => exists_collapse_in_corner stage S hgen p hp hpp r low hpdim 0 j (by omega) (zero_ne_leaf stage j)
  choose t ht htIdem htL htR htRange using fun (j : Fin (leafCount stage)) (hj : j ≠ 0) =>
    exists_transfer_matching_erase stage S hgen p (e j) hp hpp r low hpdim j hj
      (he j) (heIdem j) (heL j) (heRank j)
  let move (j : Fin (leafCount stage)) : S.transitionMonoid := if hj : j ≠ 0 then t j hj else e j
  have hm (j : Fin (leafCount stage)) (hj : j ≠ 0) : move j = t j hj := by simp [move, hj]
  have hmL (j : Fin (leafCount stage)) : p * move j = move j := by
    by_cases hj : j ≠ 0
    · rw [hm j hj]; exact htL j hj
    · have hmove : move j = e j := dite_eq_right hj
      rw [hmove]
      exact heL j
  have hmR (j : Fin (leafCount stage)) (hj : j ≠ 0) : move j * p = move j := by
    rw [hm j hj]; exact htR j hj
  have hmIdem (j : Fin (leafCount stage)) (hj : j ≠ 0) : move j * move j = move j := by
    rw [hm j hj]; exact htIdem j hj
  have hmSem (j : Fin (leafCount stage)) (hj : j ≠ 0) : meaning (move j) = liftLeaf stage j := by
    rw [hm j hj]; exact ht j hj
  have hmRange (j : Fin (leafCount stage)) (hj : j ≠ 0) : (move j).val.range = (e j).val.range := by
    rw [hm j hj]; exact htRange j hj
  have hmRank (j : Fin (leafCount stage)) (hj : j ≠ 0) : oprank(move j) = r := by
    rw [hmRange j hj, heRank]
  let erase (j : Fin (leafCount stage)) : Module.End Z5 p.val.range :=
    linearCornerRestrict p.val (e j).val (congrArg Subtype.val (heL j))
  let transfer (j : Fin (leafCount stage)) : Module.End Z5 p.val.range :=
    linearCornerRestrict p.val (move j).val (congrArg Subtype.val (hmL j))
  have eraseKer (j : Fin (leafCount stage)) : Module.finrank Z5 (erase j).ker = 1 :=
    linearCornerRestrict_finrank_ker_one p.val (e j).val (congrArg Subtype.val (heL j))
      (congrArg Subtype.val (heR j)) (by rw [heRank, hpdim])
  have transferKer (j : Fin (leafCount stage)) (hj : j ≠ 0) : Module.finrank Z5 (transfer j).ker = 1 :=
    linearCornerRestrict_finrank_ker_one p.val (move j).val (congrArg Subtype.val (hmL j))
      (congrArg Subtype.val (hmR j hj)) (by rw [hmRank j hj, hpdim])
  have eraseInc (j k : Fin (leafCount stage)) (hkj : k ≠ j) : (erase j).ker ≤ (erase k).range :=
    restricted_incidence_of_drop p.val (e j).val (e k).val (congrArg Subtype.val (heL j))
      (congrArg Subtype.val (heL k))
      (congrArg Subtype.val (heR k)) (eraseKer j)
      (concrete_product_drop stage S hgen p (e j) (e k) hp hpp r low hpdim 0 j k hkj.symm
        (zero_ne_leaf stage j) (zero_ne_leaf stage k) (he j) (he k) (heR j) (heL k)
        (heIdem k) (heRank j) (heRank k))
  have transferInc (j k : Fin (leafCount stage)) (hj : j ≠ 0) (hkj : k ≠ j) (hk : k ≠ 0) :
      (transfer j).ker ≤ (erase k).range :=
    restricted_incidence_of_drop p.val (move j).val (e k).val (congrArg Subtype.val (hmL j))
      (congrArg Subtype.val (heL k))
      (congrArg Subtype.val (heR k)) (transferKer j hj)
      (concrete_product_drop stage S hgen p (move j) (e k) hp hpp r low hpdim (leafLabel stage 0) j k hkj.symm
        (sink_ne_leaf stage j hj) (sink_ne_leaf stage k hk) (hmSem j hj) (he k) (hmR j hj) (heL k)
        (heIdem k) (hmRank j hj) (heRank k))
  have sourceRange (j : Fin (leafCount stage)) (hj : j ≠ 0) : (transfer j).range = (erase j).range := by
    ext y
    change y ∈ (linearCornerRestrict p.val (move j).val _).range ↔
      y ∈ (linearCornerRestrict p.val (e j).val _).range
    rw [mem_linearCornerRestrict_range_iff _ _ _ (congrArg Subtype.val (hmR j hj)),
      mem_linearCornerRestrict_range_iff _ _ _ (congrArg Subtype.val (heR j)), hmRange j hj]
  obtain ⟨x, hx, labelAll⟩ := prefix_has_all_leaves stage S p hp
  refine rank_one_star_weight_coordinates (0 : Fin (leafCount stage))
    erase transfer
    (fun j => linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val (heIdem j)))
    eraseKer eraseInc
    (fun j hj => linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val (hmIdem j hj)))
    sourceRange transferInc (cornerReachable S p)
    (fun y t => readLeaf stage (S.decode y t)) ?_ ?_ ?_ ?_ x hx labelAll
  · exact fun y hy => (corner_action S p (e 0) (heL 0) y hy).1
  · exact fun j _ y hy => (corner_action S p (move j) (hmL j) y hy).1
  · intro y hy i
    have h := (corner_action S p (e 0) (heL 0) y hy).2
    rw [he] at h
    change readLeaf stage (S.decode (erase 0 y) i) = _
    rw [h]
    exact (collapse_read stage 0 0 (S.decode y i)).trans (by rw [read_zero stage])
  · intro j hj y hy i
    have h := (corner_action S p (move j) (hmL j) y hy).2
    rw [hmSem j hj] at h
    change readLeaf stage (S.decode (transfer j y) i) = _
    rw [h]
    exact (collapse_read stage (leafLabel stage 0) j (S.decode y i)).trans (by rw [read_leaf_value stage])

private theorem no_rank_one_prefix_corner (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1)
    (hcount : 5 ≤ leafCount stage) : False := by
  obtain ⟨w, _, hgood⟩ := prefix_weight_coordinates stage S hgen p hp hpp r low hpdim
  obtain ⟨x, hx, hall⟩ := prefix_has_all_leaves stage S p hp
  obtain ⟨selected, hselected, hzero⟩ := finite_addCommGroup_exists_nonempty_zero_sum (w x)
    (by simpa only [ZMod.card] using hcount)
  exact hgood x hx hall selected hselected hzero

private theorem corner_rank_step_of (hgen : Function.Surjective interpret)
    (r : ℕ) (low : CornerLowerBound stage S r)
    (exclude : ∀ p : S.transitionMonoid, meaning p = cornerProjection stage → p * p = p →
      oprank(p) = r + 1 → False)
    (b : S.transitionMonoid) (labels : Fin (stage.val + 4) ↪ Fin 9)
    (hlabels : ∀ i, labels i ∈ Set.range (meaning b)) : r + 2 ≤ oprank(b) := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  have hstage := stage.isLt
  obtain ⟨p, hp, hpp, hpb⟩ := exact_transformation_prefix_below_semantic_embedding
    (by omega) (by omega) hgen S b labels hlabels
  let e : Function.End (Fin 9) := prefixRetraction (by decide) (stage.val + 3)
  have he : e * e = e := prefixRetraction_idempotent _ _
  have habsorb : e * cornerProjection stage = e ∧ cornerProjection stage * e = e :=
    prefixRetraction_absorb _ (by omega)
  obtain ⟨q, hq, hqq, hpq, hqp⟩ := finite_idempotent_corner_lift
    meaning (S.transitionMeaning_surjective hgen (fun _ _ h => h)) p hpp e he
    (hp.symm ▸ habsorb.2) (hp.symm ▸ habsorb.1)
  let prefixLabels : Fin (stage.val + 3) ↪ Fin 9 :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  have hqlo : r ≤ oprank(q) := low q prefixLabels (by
    intro i
    refine ⟨prefixLabels i, ?_⟩
    rw [meaning_at hq]
    exact ite_eq_left i.isLt)
  have hne : p.val ≠ q.val := by
    intro h
    have hsem : cornerProjection stage = e :=
      hp.symm.trans ((congrArg meaning (Subtype.ext h)).trans hq)
    apply prefixRetraction_adjacent_ne (by decide : 0 < 9) (by omega) (by omega) hsem
  have hranklt := nested_linear_range_finrank_lt
    (congrArg Subtype.val hqq) (congrArg Subtype.val hpq) (congrArg Subtype.val hqp) hne
  have hpbound : r + 2 ≤ oprank(p) := by
    by_contra h
    exact exclude p hp hpp (by omega)
  exact hpbound.trans hpb

private theorem corner_rank_step (hgen : Function.Surjective interpret)
    (r : ℕ) (low : CornerLowerBound stage S r) (hcount : 5 ≤ leafCount stage)
    (b : S.transitionMonoid) (labels : Fin (stage.val + 4) ↪ Fin 9)
    (hlabels : ∀ i, labels i ∈ Set.range (meaning b)) : r + 2 ≤ oprank(b) :=
  corner_rank_step_of stage S hgen r low
    (fun p hp hpp hdim => no_rank_one_prefix_corner stage S hgen p hp hpp r low hdim hcount)
    b labels hlabels

private theorem block_weight_capacity (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1)
    (front tail : ℕ) (hsplit : front + tail = 9) :
    Fintype.card (HistoricalLeafBlock front (leafCount stage)) * (leafCount stage + 1)^tail ≤
      Fintype.card {w : Fin (leafCount stage) → Z5 // StarNonzeroSubsets w} *
        5^(r + 1 - leafCount stage) := by
  classical
  have hstage := stage.isLt
  have hleaves := Nat.min_le_left (stage.val + 3) 5
  have hlabel : leafCount stage + 1 ≤ stage.val + 4 := by unfold leafCount; omega
  let embed : Fin (leafCount stage + 1) ↪ Fin 9 :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let split : Fin front ⊕ Fin tail ≃ Fin 9 := finSumFinEquiv.trans (finCongr hsplit)
  let Input := HistoricalLeafBlock front (leafCount stage) × (Fin tail → Fin (leafCount stage + 1))
  let f (a : Input) : Function.End (Fin 9) :=
    fun t => embed ((split.symm t).elim a.1.val a.2)
  let pick (a : Input) := Function.surjInv
    (S.transitionMeaning_surjective hgen (fun _ _ h => h)) (f a)
  let encode (a : Input) : p.val.range :=
    ⟨(p * pick a).val S.initial, ⟨(pick a).val S.initial, rfl⟩⟩
  have hsem (a : Input) : meaning (p * pick a) = f a := by
    have hpick : meaning (pick a) = f a := Function.surjInv_eq _ _
    rw [map_mul, hpick, hp]
    funext t
    change cornerProjection stage (f a t) = f a t
    refine projected_of_small stage _ ?_
    change ((split.symm t).elim a.1.val a.2).val < stage.val + 4
    exact (Fin.isLt _).trans_le hlabel
  have hread (a : Input) : S.decode (encode a) = (f a : Fin 9 → Fin 9) :=
    (decode_operator S (p * pick a)).trans (congrArg (fun t : Function.End (Fin 9) =>
      (t : Fin 9 → Fin 9)) (hsem a))
  have hinj : Function.Injective encode := by
    intro a b h
    have hab : (f a : Fin 9 → Fin 9) = f b :=
      (hread a).symm.trans ((congrArg (fun y : p.val.range => S.decode y) h).trans (hread b))
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply embed.injective
      simpa only [f, split.symm_apply_apply, Sum.elim_inl] using congrFun hab (split (Sum.inl i))
    · funext i
      apply embed.injective
      simpa only [f, split.symm_apply_apply, Sum.elim_inr] using congrFun hab (split (Sum.inr i))
  have hall (a : Input) (j : Fin (leafCount stage)) :
      ∃ t : Fin 9, readLeaf stage (S.decode (encode a) t) = some j := by
    obtain ⟨i, hi⟩ := a.1.property j
    use split (Sum.inl i)
    have hval : f a (split (Sum.inl i)) = leafLabel stage j := by
      simp only [f, split.symm_apply_apply, Sum.elim_inl, hi]
      rfl
    rw [hread, hval]
    exact read_leaf_value stage j
  obtain ⟨w, hw, hgood⟩ := prefix_weight_coordinates stage S hgen p hp hpp r low hpdim
  have hcard := card_le_of_injective_star_weights w hw encode hinj
    (fun a => hgood _ ⟨p * pick a, rfl⟩ (hall a))
  simpa only [Input, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, hpdim] using hcard

private theorem prefix_weight_capacity (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : meaning p = cornerProjection stage) (hpp : p * p = p)
    (r : ℕ) (low : CornerLowerBound stage S r) (hpdim : oprank(p) = r + 1) :
    Fintype.card (HistoricalLeafPrefix (leafCount stage)) * (leafCount stage + 1)^5 ≤
      Fintype.card {w : Fin (leafCount stage) → Z5 // StarNonzeroSubsets w} *
        5^(r + 1 - leafCount stage) :=
  block_weight_capacity stage S hgen p hp hpp r low hpdim 4 5 rfl

private theorem three_image_rank_seven (hgen : Function.Surjective interpret) :
    CornerLowerBound 0 S 7 := by
  intro b labels hlabels
  have hc := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S b labels hlabels
  rw [ZMod.card] at hc
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
    ((by decide : 5 ^ 6 < 3 ^ 9).trans hc)

private theorem four_image_rank_nine (hgen : Function.Surjective interpret) :
    CornerLowerBound 1 S 9 := by
  intro b labels hlabels
  apply corner_rank_step_of 0 S hgen 7 (three_image_rank_seven S hgen) ?_ b labels hlabels
  intro p hp hpp hdim
  have hc := prefix_weight_capacity 0 S hgen p hp hpp 7 (three_image_rank_seven S hgen) hdim
  change Fintype.card (HistoricalLeafPrefix 3) * 4^5 ≤
    Fintype.card {w : Fin 3 → Z5 // StarNonzeroSubsets w} * 5^5 at hc
  rw [historical_three_leaf_prefix_count, historical_three_leaf_weight_count] at hc
  exact (by decide : ¬ (60 * 4^5 ≤ 16 * 5^5)) hc

/-- Every actual operator with at least four output labels has rank at least nine. -/
theorem exact_transformation_five_nine_four_output_rank_floor
    (hgen : Function.Surjective interpret) (b : S.transitionMonoid) (labels : Fin 4 ↪ Fin 9)
    (hit : ∀ i, labels i ∈ Set.range (meaning b)) : 9 ≤ oprank(b) :=
  four_image_rank_nine S hgen b labels hit

private theorem five_image_rank_eleven (hgen : Function.Surjective interpret) :
    CornerLowerBound 2 S 11 := by
  intro b labels hlabels
  apply corner_rank_step_of 1 S hgen 9 (four_image_rank_nine S hgen) ?_ b labels hlabels
  intro p hp hpp hdim
  have hc := prefix_weight_capacity 1 S hgen p hp hpp 9 (four_image_rank_nine S hgen) hdim
  change Fintype.card (HistoricalLeafPrefix 4) * 5^5 ≤
    Fintype.card {w : Fin 4 → Z5 // StarNonzeroSubsets w} * 5^6 at hc
  rw [historical_four_leaf_prefix_count, historical_four_leaf_weight_count] at hc
  exact (by decide : ¬ (24 * 5^5 ≤ 4 * 5^6)) hc

private theorem four_leaf_capacity_numeric (inputCount weightCount : ℕ)
    (hinput : 3360 ≤ inputCount) (hweight : weightCount = 4)
    (hcapacity : inputCount * (4+1)^3 ≤ weightCount * 5^(11-4)) : False := by
  change inputCount * 125 ≤ weightCount * 78125 at hcapacity
  omega

private theorem six_input_four_leaf_capacity_contradiction
    (m : ℕ) (hm : m = 4)
    (hcapacity :
      Fintype.card (HistoricalLeafBlock 6 m) * (m + 1)^3 ≤
        Fintype.card {w : Fin m → ZMod 5 // StarNonzeroSubsets w} * 5^(11-m)) :
    False := by
  subst m
  exact four_leaf_capacity_numeric
    (Fintype.card (HistoricalLeafBlock 6 4))
    (Fintype.card {w : Fin 4 → ZMod 5 // StarNonzeroSubsets w})
    historical_six_input_four_leaf_count historical_four_leaf_weight_count hcapacity

private theorem five_image_rank_twelve_of_four_floor
    (hgen : Function.Surjective interpret) (low : CornerLowerBound 1 S 10) :
    CornerLowerBound 2 S 12 := by
  intro b labels hlabels
  apply corner_rank_step_of 1 S hgen 10 low ?_ b labels hlabels
  intro p hp hpp hdim
  have hc := block_weight_capacity 1 S hgen p hp hpp 10 low hdim 6 3 rfl
  exact six_input_four_leaf_capacity_contradiction (leafCount (1 : Fin 6)) (by decide) hc

end Corner

/-- Transport a rank floor from any of the five- through nine-label
stages, retaining a two-rank increment at each subsequent stage. -/
private theorem history_rank_profile_from_upper_floor
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D)
    (start floor : ℕ)
    (low : ∀ (b : S.transitionMonoid) (labels : Fin (start + 5) ↪ Fin 9),
      (∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) b)) →
        floor ≤ Module.finrank (ZMod 5) b.val.range)
    (j : ℕ) (hj : j ≤ 4) (fromStart : start ≤ j) (b : S.transitionMonoid)
    (labels : Fin (j + 5) ↪ Fin 9)
    (hlabels : ∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) b)) :
    floor + 2 * (j - start) ≤ Module.finrank (ZMod 5) b.val.range := by
  induction j generalizing b with
  | zero =>
    have equal : start = 0 := by omega
    subst start
    simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] using low b labels hlabels
  | succ j ih =>
    by_cases equal : start = j+1
    · subst start
      simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] using low b labels hlabels
    · have previous : start ≤ j := by omega
      let stage : Fin 6 := ⟨j + 2, by omega⟩
      have hl : CornerLowerBound stage S (floor + 2 * (j - start)) := ih (by omega) previous
      have hcount : 5 ≤ leafCount stage := by simp [leafCount,stage]
      have hnext := corner_rank_step stage S hgen (floor + 2 * (j - start)) hl hcount b labels hlabels
      omega

/-- Transport a five-label rank lower bound along the verified two-step
incidences from five through all nine labels. -/
private theorem history_rank_profile_from_five_floor
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D)
    (floor : ℕ) (low : CornerLowerBound 2 S floor)
    (j : ℕ) (hj : j ≤ 4) (b : S.transitionMonoid) (labels : Fin (j + 5) ↪ Fin 9)
    (hlabels : ∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) b)) :
    floor + 2 * j ≤ Module.finrank (ZMod 5) b.val.range := by
  simpa only [Nat.sub_zero] using
    history_rank_profile_from_upper_floor hgen S 0 floor low j hj (Nat.zero_le j) b labels hlabels


/-- Any exact history-dependent linear stream for all nine-point maps over
the five-element field has dimension at least fifteen. -/
theorem exact_transformation_five_nine_lower_bound_fifteen
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D) :
    15 ≤ D := by
  by_contra h
  obtain ⟨p, hp, hpp, hpdim⟩ := exact_transformation_five_nine_six_point_corner (by omega) hgen S
  apply no_rank_one_prefix_corner 2 S hgen p hp hpp 10 ?_ hpdim (by decide)
  intro q labels hlabels
  have hc := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S q labels hlabels
  rw [ZMod.card] at hc
  change 5 ^ 9 < 5 ^ Module.finrank (ZMod 5) q.val.range at hc
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hc

/-- The current certified interval for the unrestricted nine-point capacity. -/
theorem exact_transformation_five_nine_dimension_bounds_fifteen
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    (15 : WithTop ℕ) ≤ exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ∧
    exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D h
    obtain ⟨S⟩ := h
    exact exact_transformation_five_nine_lower_bound_fifteen hgen S
  · exact (exact_transformation_five_nine_dimension_bounds_fourteen interpret hgen).2

/-- For unrestricted nine-point streams over the five-element field, each
semantic image size from five through nine contributes the two-step rank
profile `10, 12, 14, 16, 18`. The hypothesis is an embedded family of
distinct image labels, so the bound applies to every actual history lift. -/
theorem exact_transformation_five_nine_history_rank_profile
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D)
    (j : ℕ) (hj : j ≤ 4) (b : S.transitionMonoid) (labels : Fin (j + 5) ↪ Fin 9)
    (hlabels : ∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) b)) :
    10 + 2 * j ≤ Module.finrank (ZMod 5) b.val.range := by
  apply history_rank_profile_from_five_floor hgen S 10 ?_ j hj b labels hlabels
  intro t kept hkept
  have hc := exact_transformation_image_card_bound_of_semantic_embedding (by decide : 2 ≤ 9)
    hgen S t kept hkept
  rw [ZMod.card] at hc
  change 5 ^ 9 < 5 ^ Module.finrank (ZMod 5) t.val.range at hc
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hc

/-- Arbitrary-history linear updates realizing the full nine-point
transformation monoid over the five-element field need at least eighteen dimensions. -/
theorem exact_transformation_five_nine_lower_bound_eighteen
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D) :
    18 ≤ D := by
  have hsem : S.transitionMeaning (fun _ _ h => h) 1 = 1 := map_one _
  have hrank := exact_transformation_five_nine_history_rank_profile hgen S 4 (by decide) 1
    (Function.Embedding.refl (Fin 9)) (fun i => ⟨i, congrFun hsem i⟩)
  exact hrank.trans (by simpa only [Module.finrank_pi, Fintype.card_fin] using
    (LinearMap.range (1 : S.transitionMonoid).val).finrank_le)

/-- The certified interval for the unrestricted nine-point capacity. -/
theorem exact_transformation_five_nine_dimension_bounds_eighteen
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    (18 : WithTop ℕ) ≤ exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ∧
    exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D h
    obtain ⟨S⟩ := h
    exact exact_transformation_five_nine_lower_bound_eighteen hgen S
  · exact (exact_transformation_five_nine_dimension_bounds_fifteen interpret hgen).2

/-- The small-corner counting obstruction improves the unrestricted
five-to-nine-label rank profile to `11, 13, 15, 17, 19`. -/
theorem exact_transformation_five_nine_history_rank_profile_nineteen
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D)
    (j : ℕ) (hj : j ≤ 4) (b : S.transitionMonoid) (labels : Fin (j + 5) ↪ Fin 9)
    (hlabels : ∀ i, labels i ∈ Set.range (S.transitionMeaning (fun _ _ h => h) b)) :
    11 + 2 * j ≤ Module.finrank (ZMod 5) b.val.range :=
  history_rank_profile_from_five_floor hgen S 11 (five_image_rank_eleven S hgen) j hj b labels hlabels

set_option maxHeartbeats 1300000 in
/-- In a nineteen-coordinate candidate, each prefix size five through
nine is realized by an actual idempotent of the minimum possible rank.
Any missing equality raises the floor at that stage, which the two-step
rank chain carries to a contradiction on the nine-label identity. -/
theorem exact_transformation_five_nine_tight_upper_prefix
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret) (hD : D ≤ 19)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D)
    (j : ℕ) (bounded : j ≤ 4) :
    ∃ p : S.transitionMonoid,
      S.transitionMeaning (fun _ _ h => h) p = prefixRetraction (by decide) (j+5) ∧
      p*p=p ∧ Module.finrank (ZMod 5) p.val.range = 11+2*j := by
  by_contra absent
  let sem := S.transitionMeaning (fun _ _ h => h)
  have raised (b : S.transitionMonoid) (labels : Fin (j+5) ↪ Fin 9)
      (hits : ∀ i, labels i ∈ Set.range (sem b)) :
      12+2*j ≤ Module.finrank (ZMod 5) b.val.range := by
    obtain ⟨p,hp,hpp,small⟩ := exact_transformation_prefix_below_semantic_embedding
      (by omega : 0 < j+5) (by omega : j+5 ≤ 9) hgen S b labels hits
    let canonical : Fin (j+5) ↪ Fin 9 := Fin.castLEEmb (by omega)
    have fixes (i : Fin (j+5)) : canonical i ∈ Set.range (sem p) := by
      refine ⟨canonical i,?_⟩
      rw [hp]
      exact ite_eq_left i.isLt
    have low := exact_transformation_five_nine_history_rank_profile_nineteen hgen S j bounded p
      canonical fixes
    have missing : Module.finrank (ZMod 5) p.val.range ≠ 11+2*j := fun h =>
      absent ⟨p,hp,hpp,h⟩
    omega
  have hid : sem 1 = 1 := map_one _
  have full := history_rank_profile_from_upper_floor hgen S j (12+2*j) raised 4 (by decide)
    bounded 1 (Function.Embedding.refl (Fin 9)) (fun i => ⟨i,congrFun hid i⟩)
  have hle : Module.finrank (ZMod 5) (LinearMap.range (1 : S.transitionMonoid).val) ≤ D := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using
      (LinearMap.range (1 : S.transitionMonoid).val).finrank_le
  omega


/-- A nineteen-coordinate candidate has a rank-nine idempotent lifting
the four-label prefix projection. A universal rank-ten floor at four labels
would force rank twelve at five labels, then at least twenty overall. -/
theorem exact_transformation_five_nine_rank_nine_prefix_four
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret) (hD : D ≤ 19)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D) :
    ∃ p : S.transitionMonoid,
      S.transitionMeaning (fun _ _ h => h) p = prefixRetraction (by decide) 4 ∧ p * p = p ∧
        Module.finrank (ZMod 5) p.val.range = 9 := by
  by_contra hnone
  let sem := S.transitionMeaning (fun _ _ h => h)
  have lowerFour : CornerLowerBound 1 S 10 := by
    intro b labels hlabels
    obtain ⟨p, hp, hpp, hpb⟩ := exact_transformation_prefix_below_semantic_embedding
      (k := 4) (by decide) (by decide) hgen S b labels hlabels
    let prefixLabels : Fin 4 ↪ Fin 9 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
    have h9 := four_image_rank_nine S hgen p prefixLabels (by
      intro i
      refine ⟨prefixLabels i, ?_⟩
      rw [meaning_at hp]
      exact ite_eq_left i.isLt)
    have hne : Module.finrank (ZMod 5) p.val.range ≠ 9 :=
      fun h => hnone ⟨p, hp, hpp, h⟩
    omega
  have hid : sem 1 = 1 := map_one _
  have h20 := history_rank_profile_from_five_floor hgen S 12
    (five_image_rank_twelve_of_four_floor S hgen lowerFour) 4 (by decide) 1
    (Function.Embedding.refl (Fin 9)) (fun i => ⟨i, congrFun hid i⟩)
  have hle : Module.finrank (ZMod 5) (LinearMap.range (1 : S.transitionMonoid).val) ≤ D := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (LinearMap.range (1 : S.transitionMonoid).val).finrank_le
  omega

/-- The certified lower bound for arbitrary-history exact linear streams. -/
theorem exact_transformation_five_nine_lower_bound_nineteen
    {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
    (hgen : Function.Surjective interpret)
    (S : ExactLinearStream A (Function.End (Fin 9)) (ZMod 5) (Fin 9 → Fin 9) interpret id D) :
    19 ≤ D := by
  have hsem : S.transitionMeaning (fun _ _ h => h) 1 = 1 := map_one _
  have hrank := exact_transformation_five_nine_history_rank_profile_nineteen hgen S 4 (by decide) 1
    (Function.Embedding.refl (Fin 9)) (fun i => ⟨i, congrFun hsem i⟩)
  exact hrank.trans (by simpa only [Module.finrank_pi, Fintype.card_fin] using
    (LinearMap.range (1 : S.transitionMonoid).val).finrank_le)

/-- The certified interval for the unrestricted nine-point capacity. -/
theorem exact_transformation_five_nine_dimension_bounds_nineteen
    {A : Type*} (interpret : FreeMonoid A →* Function.End (Fin 9))
    (hgen : Function.Surjective interpret) :
    (19 : WithTop ℕ) ≤ exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ∧
    exactLinearStreamDimension A (Function.End (Fin 9)) (ZMod 5)
      (Fin 9 → Fin 9) interpret id ≤ (41 : WithTop ℕ) := by
  constructor
  · apply le_minimumDimension_of_feasible_bound
    intro D h
    obtain ⟨S⟩ := h
    exact exact_transformation_five_nine_lower_bound_nineteen hgen S
  · exact (exact_transformation_five_nine_dimension_bounds_eighteen interpret hgen).2

end Fugue
