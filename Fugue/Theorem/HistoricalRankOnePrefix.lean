import Fugue.Theorem.HistoricalTransformationCorner
import Fugue.Theorem.HistoricalStarIncidence
import Fugue.Theorem.HistoricalBinaryFiber

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Embed the labels fixed by a prefix retraction. -/
def historicalPrefixLabel {n : ℕ} (bounded : n ≤ 9) (j : Fin n) : Fin 9 :=
  j.castLE bounded

/-- All weights are nonzero, as are sums over sets that include the hub. -/
def PrefixHubWeights {K : Type*} {n : ℕ} [AddCommMonoid K] (hub : Fin n) (w : Fin n → K) : Prop :=
  (∀ i, w i ≠ 0) ∧ ∀ s : Finset (Fin n), hub ∈ s → ∑ i ∈ s, w i ≠ 0

instance {K : Type*} {n : ℕ} [AddCommMonoid K] [DecidableEq K] (hub : Fin n) (w : Fin n → K) :
    Decidable (PrefixHubWeights hub w) := by unfold PrefixHubWeights; infer_instance

/-- The sum of the original weights in any hub-containing set is the hub
weight after transferring its other labels. -/
theorem prefix_hub_nonzero_weights_from_transfers
    {V K : Type*} {n : ℕ} [AddCommMonoid K] (hub : Fin n) (weight : V → Fin n → K)
    (reachable : V → Prop) (present : V → Fin n → Prop) (transfer : Fin n → V → V)
    (guard : ∀ x, reachable x → ∀ i, present x i → weight x i ≠ 0)
    (closes : ∀ i, i ≠ hub → ∀ x, reachable x → reachable (transfer i x))
    (keepsHub : ∀ i, i ≠ hub → ∀ x, reachable x → present x hub → present (transfer i x) hub)
    (adds : ∀ x i, i ≠ hub → weight (transfer i x) hub = weight x hub + weight x i)
    (keeps : ∀ x i j, i ≠ hub → j ≠ hub → j ≠ i → weight (transfer i x) j = weight x j)
    (start : V) (hstart : reachable start) (hfull : ∀ i, present start i) :
    PrefixHubWeights hub (weight start) := by
  classical
  have sweep (s : Finset (Fin n)) (hno : hub ∉ s) :
      ∃ x, reachable x ∧ present x hub ∧
        weight x hub = weight start hub + ∑ j ∈ s, weight start j ∧
        (∀ j, j ≠ hub → j ∉ s → weight x j = weight start j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨start, hstart, hfull hub, by simp, fun _ _ _ => rfl⟩
    | @insert i s hi ih =>
      have hne : i ≠ hub := fun h => hno (h ▸ Finset.mem_insert_self i s)
      have hn : hub ∉ s := fun h => hno (Finset.mem_insert_of_mem h)
      obtain ⟨x, hx, hp, hsum, hrest⟩ := ih hn
      refine ⟨transfer i x, closes i hne x hx, keepsHub i hne x hx hp, ?_, ?_⟩
      · rw [adds x i hne, hsum, hrest i hne hi, Finset.sum_insert hi]
        ac_rfl
      · intro j hj hjno
        have hji : j ≠ i := fun h => hjno (h ▸ Finset.mem_insert_self i s)
        exact (keeps x i j hne hj hji).trans (hrest j hj (fun h => hjno (Finset.mem_insert_of_mem h)))
  refine ⟨fun i => guard start hstart i (hfull i), ?_⟩
  intro selected hhub
  obtain ⟨x, hx, hp, hsum, _⟩ := sweep (selected.erase hub) (Finset.notMem_erase _ _)
  have heq : weight x hub = ∑ i ∈ selected, weight start i := by
    rw [hsum, add_comm, Finset.sum_erase_add _ (weight start) hhub]
  rw [← heq]
  exact guard x hx hub hp

/-- Weight coordinates split off their kernel. Every allowed tuple counts at
most one full kernel fiber in an injectively encoded finite set. -/
theorem card_le_of_injective_prefix_weights
    {X K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite V] [Fintype X] {m : ℕ}
    (allowed : (Fin m → K) → Prop) [DecidablePred allowed] (w : V →ₗ[K] (Fin m → K))
    (hw : Function.Surjective w) (encode : X → V) (hinj : Function.Injective encode)
    (hgood : ∀ x, allowed (w (encode x))) :
    Fintype.card X ≤ Fintype.card {z : Fin m → K // allowed z} *
      Fintype.card K ^ (Module.finrank K V - m) := by
  classical
  let preimage := Function.surjInv hw
  let pack (x : X) : {z : Fin m → K // allowed z} × w.ker :=
    ⟨⟨w (encode x), hgood x⟩, ⟨encode x - preimage (w (encode x)), by
      rw [LinearMap.mem_ker, map_sub, Function.surjInv_eq hw, sub_self]⟩⟩
  have hp : Function.Injective pack := by
    intro x y h
    have hweight : w (encode x) = w (encode y) :=
      congrArg (fun v => v.1.val) h
    have hdiff : encode x - preimage (w (encode x)) = encode y - preimage (w (encode y)) :=
      congrArg (fun v => v.2.val) h
    rw [hweight] at hdiff
    exact hinj (sub_left_injective hdiff)
  have hrange := w.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hw, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrange
  have hker : Module.finrank K w.ker = Module.finrank K V - m := by omega
  let : Fintype w.ker := Fintype.ofFinite _
  calc
    Fintype.card X ≤ Fintype.card ({z : Fin m → K // allowed z} × w.ker) :=
      Fintype.card_le_of_injective pack hp
    _ = _ := by rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := K) (V := w.ker), hker]

section Prefix

variable {m : ℕ} {bounded : m + 1 ≤ 9}

local notation "label" => historicalPrefixLabel bounded

private theorem injectLabel : Function.Injective label := Fin.castLE_injective bounded

private def readPrefix (m : ℕ) (x : Fin 9) : Fin (m + 1) :=
  if h : x.val < m + 1 then ⟨x.val, h⟩ else 0

local notation "read" => readPrefix m

@[simp] private theorem readPrefix_label (j : Fin (m + 1)) : read (label j) = j := by
  change (if h : j.val < m + 1 then ⟨j.val, h⟩ else 0) = j
  rw [dite_eq_left j.isLt]

private theorem prefixCorner_apply (x : Fin 9) :
    prefixRetraction (by decide) (m + 1) x = label (read x) := by
  unfold prefixRetraction readPrefix
  by_cases h : x.val < m + 1 <;> simp [h, historicalPrefixLabel]

private def alternateLabel (positive : 0 < m) (j : Fin (m + 1)) : Fin (m + 1) :=
  if j = 0 then ⟨1, Nat.succ_lt_succ positive⟩ else 0

private theorem alternateLabel_ne (positive : 0 < m) (j : Fin (m + 1)) :
    alternateLabel positive j ≠ j := by
  by_cases h : j = 0
  · subst j
    intro he
    have hv := congrArg Fin.val he
    simp [alternateLabel] at hv
  · rw [alternateLabel, ite_eq_right h]
    exact Ne.symm h

private def mergeLabel (dest source : Fin (m + 1)) (x : Fin (m + 1)) : Fin (m + 1) :=
  if x = source then dest else x

private def prefixMerge (dest source : Fin (m + 1)) : Function.End (Fin 9) :=
  fun x => label (mergeLabel dest source (read x))

local notation "merge" => prefixMerge (bounded := bounded)

@[simp] private theorem merge_apply_label (dest source x : Fin (m + 1)) :
    merge dest source (label x) = label (mergeLabel dest source x) := by
  simp [prefixMerge]

private theorem merge_idempotent (dest source : Fin (m + 1)) (h : dest ≠ source) :
    merge dest source * merge dest source = merge dest source := by
  funext x
  change merge dest source (label (mergeLabel dest source (read x))) = _
  rw [merge_apply_label (bounded := bounded)]
  by_cases hx : read x = source <;> simp [mergeLabel, prefixMerge, hx, h]

private theorem prefix_merge (dest source : Fin (m + 1)) :
    prefixRetraction (by decide) (m + 1) * merge dest source = merge dest source := by
  funext x
  change prefixRetraction (by decide) (m + 1) (label (mergeLabel dest source (read x))) = _
  rw [prefixCorner_apply (bounded := bounded), readPrefix_label (bounded := bounded)]
  rfl

private theorem merge_prefix (dest source : Fin (m + 1)) :
    merge dest source * prefixRetraction (by decide) (m + 1) = merge dest source := by
  funext x
  change merge dest source (prefixRetraction (by decide) (m + 1) x) = _
  rw [prefixCorner_apply (bounded := bounded), merge_apply_label (bounded := bounded)]
  rfl

private theorem mergeFour_omits {dest source : Fin (m + 1)} (h : dest ≠ source) (x : Fin (m + 1)) :
    mergeLabel dest source x ≠ source := by
  by_cases hx : x = source
  · simpa only [mergeLabel, ite_eq_left hx] using h
  · simpa only [mergeLabel, ite_eq_right hx] using hx

private theorem merge_same_source (a b source : Fin (m + 1)) (h : b ≠ source) :
    merge a source * merge b source = merge b source := by
  funext x
  change merge a source (label (mergeLabel b source (read x))) = _
  rw [merge_apply_label (bounded := bounded)]
  exact congrArg label (ite_eq_right (mergeFour_omits h (read x)))

private def keepWithout (j : Fin (m + 1)) : Fin m ↪ Fin 9 :=
  ⟨fun t => label (j.succAbove t), injectLabel (bounded := bounded).comp Fin.succAbove_right_injective⟩

private theorem merge_keeps (dest source : Fin (m + 1)) (i : Fin m) :
    keepWithout (bounded := bounded) source i ∈ Set.range (merge dest source) := by
  refine ⟨keepWithout (bounded := bounded) source i, ?_⟩
  change merge dest source (label (source.succAbove i)) = label (source.succAbove i)
  simp [mergeLabel, Fin.succAbove_ne]

private theorem merge_omits (dest source : Fin (m + 1)) (h : dest ≠ source) (x : Fin 9) :
    merge dest source x ≠ label source :=
  fun hh => mergeFour_omits h (read x) (injectLabel (bounded := bounded) hh)

private theorem aligned_move (dest j k out x : Fin (m + 1)) (hjk : j ≠ k) (hdk : dest ≠ k) :
    mergeLabel out k (mergeLabel j k (mergeLabel dest j x)) =
      if x = j then dest else if x = k then j else x := by
  by_cases hxj : x = j
  · subst x; simp [mergeLabel, hdk]
  · by_cases hxk : x = k
    · subst x; simp [mergeLabel, hxj, hjk]
    · simp [mergeLabel, hxj, hxk]

private theorem aligned_keeps (dest j k out : Fin (m + 1)) (hjk : j ≠ k)
    (hdk : dest ≠ k) (i : Fin m) :
    keepWithout (bounded := bounded) k i ∈ Set.range (merge out k * merge j k * merge dest j) := by
  let x := k.succAbove i
  let y := if x = j then k else x
  refine ⟨label y, ?_⟩
  change merge out k (merge j k (merge dest j (label y))) = label x
  simp only [merge_apply_label (bounded := bounded), aligned_move dest j k out y hjk hdk]
  by_cases hx : x = j
  · simp [y, hx, hjk.symm]
  · simp [y, hx, show x ≠ k from Fin.succAbove_ne _ _]

private theorem rotated_omits (dest j k out : Fin (m + 1)) (hjk : j ≠ k)
    (hout : out ≠ k) (hdj : dest ≠ j) (hdk : dest ≠ k) (x : Fin 9) :
    (merge out k * merge j k * merge dest j * merge out k) x ≠ label j := by
  change merge out k (merge j k (merge dest j (label (mergeLabel out k (read x))))) ≠ _
  simp only [merge_apply_label (bounded := bounded), aligned_move dest j k out _ hjk hdk]
  split_ifs with hfirst hsecond
  · exact fun he => hdj (injectLabel (bounded := bounded) he)
  · exact False.elim (mergeFour_omits hout _ hsecond)
  · exact fun he => hfirst (injectLabel (bounded := bounded) he)

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rank(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

variable {r : ℕ}

/-- Every actual transition retaining at least the given number of labels
meets a linear-rank floor. -/
def HistoricalImageRankFloor (m r : ℕ) : Prop :=
  ∀ (q : S.transitionMonoid) (labels : Fin m ↪ Fin 9),
    (∀ i, labels i ∈ Set.range (sem q)) → r ≤ rank(q)

private theorem rank_of_missing
    (p q : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (m + 1))
    (hcornerRank : rank(p) = r + 1) (low : HistoricalImageRankFloor S m r)
    (left : p * q = q) (right : q * p = q) (j : Fin (m + 1))
    (keeps : ∀ i, keepWithout (bounded := bounded) j i ∈ Set.range (sem q))
    (omits : ∀ x, sem q x ≠ label j) : rank(q) = r := by
  apply linear_corner_rank_eq_of_missing _ sem p q r hcornerRank left right (low q _ keeps)
    (label j) _ omits
  rw [hp, prefixCorner_apply (bounded := bounded), readPrefix_label (bounded := bounded)]

private theorem exists_merge_lift
    (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (m + 1))
    (hpp : p * p = p) (hcornerRank : rank(p) = r + 1) (low : HistoricalImageRankFloor S m r)
    (dest source : Fin (m + 1)) (hd : dest ≠ source) :
    ∃ q : S.transitionMonoid, sem q = merge dest source ∧ q * q = q ∧
      p * q = q ∧ q * p = q ∧ rank(q) = r := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  obtain ⟨q, hq, hqq, hpq, hqp⟩ := finite_idempotent_corner_lift
    sem (S.transitionMeaning_surjective hgen Function.injective_id)
    p hpp _ (merge_idempotent (bounded := bounded) dest source hd)
    (by rw [hp]; exact prefix_merge (bounded := bounded) _ _) (by rw [hp]; exact merge_prefix (bounded := bounded) _ _)
  refine ⟨q, hq, hqq, hpq, hqp, ?_⟩
  exact rank_of_missing (bounded := bounded) S p q hp hcornerRank low hpq hqp source
    (by rw [hq]; exact merge_keeps (bounded := bounded) _ _) (by rw [hq]; exact merge_omits (bounded := bounded) _ _ hd)

/-- In a corner exactly one dimension above the next rank floor, actual
idempotent merge lifts can share an image for each source label. -/
theorem historical_rank_one_prefix_merge_lifts
    (positive : 0 < m) (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (m + 1))
    (hpp : p * p = p) (hcornerRank : rank(p) = r + 1) (low : HistoricalImageRankFloor S m r) :
    ∃ base : Fin (m + 1) → S.transitionMonoid, ∀ (dest source : Fin (m + 1)), dest ≠ source →
      ∃ q : S.transitionMonoid, sem q = merge dest source ∧ q * q = q ∧
        p * q = q ∧ q * p = q ∧ rank(q) = r ∧ q.val.range = (base source).val.range := by
  classical
  let alternate := alternateLabel positive
  have hne := alternateLabel_ne positive
  choose base hb hbIdem hbL hbR hbRank using fun j =>
    exists_merge_lift (bounded := bounded) S hgen p hp hpp hcornerRank low (alternate j) j (hne j)
  refine ⟨base, ?_⟩
  intro dest source hd
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  obtain ⟨q, hq, hqq, hpq, hqp, hbq⟩ := finite_idempotent_corner_lift_left_absorbed
    sem (S.transitionMeaning_surjective hgen Function.injective_id) p (base source) hpp
    (hbIdem source) (hbL source) _ (merge_idempotent (bounded := bounded) dest source hd)
    (by rw [hb]; exact merge_same_source (bounded := bounded) _ _ _ hd) (by rw [hp]; exact merge_prefix (bounded := bounded) _ _)
  have hRank := rank_of_missing (bounded := bounded) S p q hp hcornerRank low hpq hqp source
    (by rw [hq]; exact merge_keeps (bounded := bounded) _ _) (by rw [hq]; exact merge_omits (bounded := bounded) _ _ hd)
  have hsub : q.val.range ≤ (base source).val.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨q.val x, congrArg (fun t : S.transitionMonoid => t.val x) hbq⟩
  exact ⟨q, hq, hqq, hpq, hqp, hRank, Submodule.eq_of_le_of_finrank_le hsub (by rw [hRank, hbRank])⟩

/-- A directed merge can change only the source and destination coordinates.
Here the actual product rank drop expresses the required kernel incidence. -/
theorem historical_rank_one_prefix_merge_rank_drop
    (hgen : Function.Surjective interpret)
    (p a b : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (m + 1))
    (hpp : p * p = p) (hcornerRank : rank(p) = r + 1) (low : HistoricalImageRankFloor S m r)
    (dest j k out : Fin (m + 1)) (hjk : j ≠ k) (hdj : dest ≠ j) (hdk : dest ≠ k) (hout : out ≠ k)
    (ha : sem a = merge dest j) (hb : sem b = merge out k)
    (har : a * p = a) (hbl : p * b = b) (hbb : b * b = b)
    (haRank : rank(a) = r) (hbRank : rank(b) = r) : rank(a * b) < rank(b) := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  obtain ⟨u, hu, _, _, _, _⟩ := exists_merge_lift (bounded := bounded) S hgen p hp hpp hcornerRank low j k hjk
  have hl : p * (b * u * a) = b * u * a := by rw [← mul_assoc, ← mul_assoc, hbl]
  have hr : b * u * a * p = b * u * a := by rw [mul_assoc, har]
  have hsem : sem (b * u * a) = merge out k * merge j k * merge dest j := by
    rw [map_mul, map_mul, ha, hb, hu]
  have hAlign : rank(b * u * a) = r := rank_of_missing (bounded := bounded) S p (b * u * a) hp hcornerRank low
    hl hr k (by rw [hsem]; exact aligned_keeps (bounded := bounded) _ _ _ _ hjk hdk)
    (by rw [hsem]; intro x; exact merge_omits (bounded := bounded) _ _ hout _)
  have hfix : sem b (label j) = label j := by rw [hb, merge_apply_label (bounded := bounded)]; simp [mergeLabel, hjk]
  have hrotated : ∀ x, sem (b * u * a * b) x ≠ label j := by
    rw [map_mul, hsem, hb]
    exact rotated_omits (bounded := bounded) _ _ _ _ hjk hout hdj hdk
  have hd := finite_linear_cover_rank_drop_of_rotated_missing _ sem b a u hbb
    (hAlign.trans hbRank.symm) (label j) hfix hrotated
  exact hd.trans_le (le_of_eq (haRank.trans hbRank.symm))

/-- Actual directed merges supply shared source covectors and the complete
coordinate update, before normalizing the nonzero hub coefficients. -/
theorem historical_rank_one_prefix_merge_coordinates
    (positive : 0 < m) (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (m + 1))
    (hpp : p * p = p) (hcornerRank : rank(p) = r + 1) (low : HistoricalImageRankFloor S m r) :
    ∃ φ : Fin (m + 1) → (p.val.range →ₗ[Z5] Z5),
      (∀ (x : S.reachableIn p.val.range) (j : Fin (m + 1)),
        (∃ i, S.reachedMeaning Function.injective_id x i = label j) → φ j x.val ≠ 0) ∧
      ∀ (dest source : Fin (m + 1)), dest ≠ source →
        ∃ (q : S.transitionMonoid) (left : p * q = q) (gain : Z5),
          sem q = merge dest source ∧
          let next := linearCornerRestrict p.val q.val (congrArg Subtype.val left)
          (∀ x, φ source (next x) = 0) ∧
          (∀ x, φ dest (next x) = φ dest x + gain * φ source x) ∧
          (∀ x k, k ≠ source → k ≠ dest → φ k (next x) = φ k x) := by
  classical
  obtain ⟨base, liftMerge⟩ := historical_rank_one_prefix_merge_lifts (bounded := bounded) S positive hgen p hp hpp hcornerRank low
  let alt := alternateLabel positive
  have altNe := alternateLabel_ne positive
  choose e he heIdem heL heR heRank heBase using fun j => liftMerge (alt j) j (altNe j)
  let erase (j : Fin (m + 1)) := linearCornerRestrict p.val (e j).val (congrArg Subtype.val (heL j))
  have eraseIdem (j : Fin (m + 1)) : IsIdempotentElem (erase j) :=
    linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val (heIdem j))
  have eraseDim (j : Fin (m + 1)) : Module.finrank Z5 (erase j).ker = 1 :=
    linearCornerRestrict_finrank_ker_one _ _ _ (congrArg Subtype.val (heR j)) (by rw [heRank, hcornerRank])
  choose φ vector vectorKer vectorWeight kernels split using fun j =>
    idempotent_one_dimensional_kernel_coordinate (erase j) (eraseIdem j) (eraseDim j)
  refine ⟨φ, ?_, ?_⟩
  · intro x j hhas hz
    obtain ⟨i, hi⟩ := hhas
    let maps (z : p.val.range) := (erase j z).property
    have hsame : S.actOnReachable (e j) maps x = x := by
      apply Subtype.ext
      change erase j x.val = x.val
      rw [split, hz, zero_smul, sub_zero]
    have haction := S.reachedMeaning_actOnReachable Function.injective_id (e j) maps x
    rw [hsame, he] at haction
    have hbad := congrFun haction i
    exact merge_omits (bounded := bounded) _ _ (altNe j) _ (hbad.symm.trans hi)
  · intro dest source hne
    obtain ⟨q, hq, hqid, hqL, hqR, hqRank, hqBase⟩ := liftMerge dest source hne
    let act := linearCornerRestrict p.val q.val (congrArg Subtype.val hqL)
    have hdim : Module.finrank Z5 act.ker = 1 := linearCornerRestrict_finrank_ker_one
      _ _ _ (congrArg Subtype.val hqR) (by rw [hqRank, hcornerRank])
    have hactRange : act.range = (erase source).range := by
      ext x
      change x ∈ (linearCornerRestrict p.val q.val _).range ↔
        x ∈ (linearCornerRestrict p.val (e source).val _).range
      rw [mem_linearCornerRestrict_range_iff _ _ _ (congrArg Subtype.val hqR),
        mem_linearCornerRestrict_range_iff _ _ _ (congrArg Subtype.val (heR source)),
        hqBase, heBase]
    obtain ⟨hnewKer, hnewForm⟩ := same_range_idempotent_coordinate (erase source) act
      (linearCornerRestrict_isIdempotent _ _ _ (congrArg Subtype.val hqid))
      hactRange (φ source) (vector source) (split source)
    refine ⟨q, hqL, -φ dest (vector source - act (vector source)), hq, ?_, ?_, ?_⟩
    · intro x
      apply LinearMap.mem_ker.mp
      rw [kernels, ← hactRange]
      exact LinearMap.mem_range_self act x
    · intro x
      change φ dest (act x) = _
      rw [hnewForm, map_sub, map_smul, smul_eq_mul]
      ring
    · intro x k hks hkd
      change φ k (act x) = _
      have hdrop := historical_rank_one_prefix_merge_rank_drop (bounded := bounded) S hgen p q (e k) hp hpp hcornerRank low
        dest source k (alt k) hks.symm hne hkd.symm (altNe k) hq (he k)
        hqR (heL k) (heIdem k) hqRank (heRank k)
      have hcompL : p * (q * e k) = q * e k := by rw [← mul_assoc, hqL]
      have hcompR : (q * e k) * p = q * e k := by rw [mul_assoc, heR]
      have hcomp := linearCornerRestrict_finrank_range p.val (q * e k).val
        (congrArg Subtype.val hcompL) (congrArg Subtype.val hcompR)
      change Module.finrank Z5 (linearCornerRestrict p.val (q.val * (e k).val) _).range = _ at hcomp
      rw [linearCornerRestrict_mul p.val q.val (e k).val (congrArg Subtype.val hqL)
        (congrArg Subtype.val (heL k))] at hcomp
      have hinc := (one_dimensional_kernel_le_range_iff_comp_finrank_lt act (erase k) hdim).mpr (by
        change Module.finrank Z5 (act * erase k).range < _
        rw [hcomp]
        rw [linearCornerRestrict_finrank_range _ _ _ (congrArg Subtype.val (heR k))]
        exact hdrop)
      have hzero : φ k (vector source - act (vector source)) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [kernels]
        exact hinc hnewKer
      rw [hnewForm, map_sub, map_smul, hzero, smul_zero, sub_zero]

/-- Actual constant words separate the source covectors, and the directed
merges normalize them to addition at the hub. Full-label reachable states
therefore have admissible hub weights. -/
theorem historical_rank_one_prefix_hub_weights
    (positive : 0 < m) (hgen : Function.Surjective interpret)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (m + 1))
    (hpp : p * p = p) (hrank : rank(p) = r + 1) (low : HistoricalImageRankFloor S m r) :
    ∃ weight : p.val.range →ₗ[Z5] (Fin (m + 1) → Z5), Function.Surjective weight ∧
      ∀ x : S.reachableIn p.val.range,
        (∀ j : Fin (m + 1), ∃ i : Fin 9, S.reachedMeaning Function.injective_id x i = label j) →
        PrefixHubWeights 0 (weight x.val) := by
  classical
  obtain ⟨φ, guard, mergeCoordinates⟩ := historical_rank_one_prefix_merge_coordinates S (bounded := bounded) positive hgen p hp hpp hrank low
  choose q left gain hsem clears adds keeps using mergeCoordinates
  let move (d s : Fin (m + 1)) (hne : d ≠ s) :=
    linearCornerRestrict p.val (q d s hne).val (congrArg Subtype.val (left d s hne))
  let act (d s : Fin (m + 1)) (hne : d ≠ s) (x : S.reachableIn p.val.range) :=
    S.actOnReachable (q d s hne) (fun z => (move d s hne z).property) x
  have semantic (d s : Fin (m + 1)) (hne : d ≠ s) (x : S.reachableIn p.val.range) (i : Fin 9) :
      S.reachedMeaning Function.injective_id (act d s hne x) i =
        merge d s (S.reachedMeaning Function.injective_id x i) := by
    have hact := S.reachedMeaning_actOnReachable Function.injective_id (q d s hne)
      (fun z => (move d s hne z).property) x
    rw [hsem] at hact
    exact congrFun hact i
  have constant (d : Fin (m + 1)) : ∃ x : S.reachableIn p.val.range,
      ∀ i, S.reachedMeaning Function.injective_id x i = label d := by
    let f : Function.End (Fin 9) := fun _ => label d
    obtain ⟨x, hx⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen p f (by
      funext i
      change sem p (label d) = label d
      rw [hp, prefixCorner_apply (bounded := bounded), readPrefix_label (bounded := bounded)])
    exact ⟨x, congrFun hx⟩
  have isolate (d : Fin (m + 1)) (selected : Finset (Fin (m + 1))) (hd : d ∉ selected) :
      ∃ x : S.reachableIn p.val.range,
        (∀ i, S.reachedMeaning Function.injective_id x i = label d) ∧
        ∀ j ∈ selected, φ j x.val = 0 := by
    induction selected using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := constant d
      exact ⟨x, hx, by simp⟩
    | @insert s selected hs ih =>
      have hds : d ≠ s := fun h => hd (h ▸ Finset.mem_insert_self s selected)
      obtain ⟨x, hx, hzero⟩ := ih (fun h => hd (Finset.mem_insert_of_mem h))
      refine ⟨act d s hds x, ?_, ?_⟩
      · intro i
        rw [semantic, hx, merge_apply_label (bounded := bounded)]
        simp [mergeLabel, hds]
      · intro j hj
        change φ j (move d s hds x.val) = 0
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact clears _ _ _ _
        · have hjs : j ≠ s := fun h => hs (h ▸ hj)
          have hjd : j ≠ d := fun h => hd (Finset.mem_insert_of_mem (h ▸ hj))
          exact (keeps _ _ _ _ _ hjs hjd).trans (hzero _ hj)
  have only (d : Fin (m + 1)) : ∃ x : S.reachableIn p.val.range,
      (∀ i, S.reachedMeaning Function.injective_id x i = label d) ∧
      ∀ j, j ≠ d → φ j x.val = 0 := by
    obtain ⟨x, hx, hzero⟩ := isolate d (Finset.univ.erase d) (Finset.notMem_erase _ _)
    exact ⟨x, hx, fun j hj => hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)⟩
  choose basis hconstant basisZero using only
  have nonzeroGain (j : Fin (m + 1)) (hj : j ≠ 0) : gain 0 j hj.symm ≠ 0 := by
    intro hz
    let y := act 0 j hj.symm (basis j)
    have yhub : S.reachedMeaning Function.injective_id y 0 = label 0 := by
      change S.reachedMeaning Function.injective_id (act 0 j hj.symm (basis j)) 0 = _
      rw [semantic, hconstant, merge_apply_label (bounded := bounded)]
      simp [mergeLabel]
    apply guard y 0 ⟨0, yhub⟩
    change φ 0 (move 0 j hj.symm (basis j).val) = 0
    rw [adds, basisZero _ _ hj.symm, hz, zero_mul, zero_add]
  let scale (j : Fin (m + 1)) : Z5 := if hj : j ≠ 0 then gain 0 j hj.symm else 1
  have scaleNonzero (j : Fin (m + 1)) : scale j ≠ 0 := by
    by_cases hj : j ≠ 0
    · rw [show scale j = gain 0 j hj.symm from dite_eq_left hj]
      exact nonzeroGain j hj
    · rw [show scale j = 1 from dite_eq_right hj]
      exact one_ne_zero
  let weight : p.val.range →ₗ[Z5] (Fin (m + 1) → Z5) := LinearMap.pi (fun j => scale j • φ j)
  have weightApply (x : p.val.range) (j : Fin (m + 1)) : weight x j = scale j * φ j x := rfl
  have hubWeight (x : p.val.range) : weight x 0 = φ 0 x := by simp [weightApply, scale]
  have weightGuard (x : S.reachableIn p.val.range) (j : Fin (m + 1))
      (h : ∃ i, S.reachedMeaning Function.injective_id x i = label j) : weight x.val j ≠ 0 := by
    rw [weightApply]
    exact mul_ne_zero (scaleNonzero j) (guard x j h)
  have weightBasis (j : Fin (m + 1)) : weight (basis j).val j ≠ 0 :=
    weightGuard _ _ ⟨0, hconstant j 0⟩
  have basisOff (j i : Fin (m + 1)) (hi : i ≠ j) : weight (basis j).val i = 0 := by
    rw [weightApply, basisZero _ _ hi, mul_zero]
  have onto : Function.Surjective weight := by
    intro target
    refine ⟨∑ j : Fin (m + 1), (target j / weight (basis j).val j) • (basis j).val, ?_⟩
    funext i
    simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · exact div_mul_cancel₀ _ (weightBasis i)
    · intro j hj hji
      rw [basisOff j i hji.symm, mul_zero]
    · simp
  refine ⟨weight, onto, ?_⟩
  intro x hall
  let present (x : S.reachableIn p.val.range) (j : Fin (m + 1)) :=
    ∃ i, S.reachedMeaning Function.injective_id x i = label j
  let enterHub (j : Fin (m + 1)) (y : S.reachableIn p.val.range) :=
    if hj : j ≠ 0 then act 0 j hj.symm y else y
  refine prefix_hub_nonzero_weights_from_transfers 0 (fun y => weight y.val) (fun _ => True)
    present enterHub (fun y _ j h => weightGuard y j h) (fun _ _ _ _ => trivial)
    ?_ ?_ ?_ x trivial hall
  · rintro j hj y _ ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change S.reachedMeaning Function.injective_id (enterHub j y) i = _
    rw [show enterHub j y = act 0 j hj.symm y from dite_eq_left hj, semantic, hi, merge_apply_label (bounded := bounded)]
    simp [mergeLabel, hj.symm]
  · intro y j hj
    rw [show enterHub j y = act 0 j hj.symm y from dite_eq_left hj, hubWeight, hubWeight, weightApply]
    change φ 0 (move 0 j hj.symm y.val) = _
    rw [adds, show scale j = gain 0 j hj.symm from dite_eq_left hj]
  · intro y j k hj hk hkj
    rw [show enterHub j y = act 0 j hj.symm y from dite_eq_left hj, weightApply, weightApply]
    change scale k * φ k (move 0 j hj.symm y.val) = _
    rw [keeps _ _ _ _ _ hkj hk]

end Actual

end Prefix

end Fugue
