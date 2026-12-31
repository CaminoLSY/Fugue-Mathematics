import Fugue.Theorem.HistoricalActualConstantRank

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩



section StablePowers

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Finite W]

/-- If a square retains the full image of a linear map over a finite vector
space, a positive power is an idempotent with that same image. -/
theorem exists_positive_idempotent_power_with_stable_range (t : Module.End K W)
    (stable : (t ^ 2).range = t.range) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (t ^ n) ∧ (t ^ n).range = t.range := by
  let R := t.range
  let step : Module.End K R :=
    (t.comp R.subtype).codRestrict R fun x => LinearMap.mem_range_self t x.val
  have onto : Function.Surjective step := by
    intro y
    have hy : y.val ∈ (t ^ 2).range := stable.symm ▸ y.prop
    obtain ⟨x,hx⟩ := hy
    have hiter : t (t x) = y.val := by
      change (t * t) x = y.val
      simpa only [pow_two] using hx
    exact ⟨⟨t x, LinearMap.mem_range_self t x⟩, Subtype.ext hiter⟩
  let u := LinearEquiv.ofBijective step ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  let : Finite (R ≃ₗ[K] R) := Finite.of_injective
    (fun e : R ≃ₗ[K] R => (e : R → R)) DFunLike.coe_injective
  let n := orderOf u
  have positive : 0 < n := orderOf_pos u
  have cycle : u ^ n = 1 := pow_orderOf_eq_one u
  have eval (m : ℕ) (x : R) : (t ^ m) x.val = ((u ^ m) x).val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ']
      change t ((t ^ m) x.val) = t ((u ^ m) x).val
      rw [ih]
  have fixes (x : R) : (t ^ n) x.val = x.val := by rw [eval, cycle]; rfl
  have inside (x : W) : (t ^ n) x ∈ R := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    rw [hk,pow_succ']
    exact LinearMap.mem_range_self t _
  refine ⟨n,positive,?_,?_⟩
  · apply LinearMap.ext
    intro x
    exact fixes ⟨(t ^ n) x,inside x⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact inside x
    · intro hy
      exact ⟨y,fixes ⟨y,hy⟩⟩

end StablePowers

section Actual

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private def labelInNine (i : Fin 3) : Fin 9 := i.castLE (by decide)


set_option maxHeartbeats 1750000 in
/-- An actual idempotent constant-one word in the first binary image cannot
have rank four while preserving the pair quotient. -/
theorem historical_cyclic_no_rank_four_constant_one_idempotent
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) (e : S.transitionMonoid)
    (eSem : sem e = transformationConstant 1) (eIdem : e * e = e)
    (eL : d.first.word * e = e) (eR : e * d.first.word = e)
    (e4 : rnk(e) = 4)
    (eQ : ∀ x, (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ (e.val x) =
        (d.first.word.val.ker ⊔ d.second.word.val.ker).mkQ x) : False := by
  classical
  let a := d.first.word
  let b := d.second.word
  let U := a.val.range
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  let : Finite Q := Finite.of_surjective J.mkQ J.mkQ_surjective
  have ha : sem a = ternaryErasure 2 1 := d.first.meaning
  have hb : sem b = ternaryErasure 0 2 := d.second.meaning
  have haa : a * a = a := d.first.idempotent
  have hbb : b * b = b := d.second.idempotent
  have ha5 : rnk(a) = 5 := d.first.imageRank
  have hb5 : rnk(b) = 5 := d.second.imageRank
  have haP : a * p = a := d.first.rightAbsorbed
  have hbP : b * p = b := d.second.rightAbsorbed
  have floor := historical_rank_seven_ternary_implies_binary_floor_five S hgen p hp hpp hp7
  have floorTwo (t : S.transitionMonoid) (x y : Fin 9) (hne : sem t x ≠ sem t y) : 5 ≤ rnk(t) := by
    let input (i : Fin 2) := if i = 0 then x else y
    let labels : Fin 2 ↪ Fin 9 := ⟨fun i => sem t (input i), by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [input]⟩
    exact floor t labels fun i => ⟨input i, rfl⟩
  have kerPair := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb haP hbP hp7
  have hQ : Module.finrank Z5 Q = 3 :=
    finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7 ha5 hb5 kerPair
  let record := linearPairRecord a.val b.val
  have recordOnto := linearPairRecord_surjective a.val b.val (congrArg Subtype.val haa)

  obtain ⟨_, r, _, hr, _, hrL, _, hrR, _, hrQ, _, hr3⟩ :=
    historical_cyclic_pair_has_rank_three_constant_words S hgen p hp hpp hp7 d
  obtain ⟨right, rightSem, rightL, rightQ⟩ :=
    stream_paired_endpoint_word S hgen a b ha hb haa hbb ha5 hb5 floorTwo
  have lands (t : S.transitionMonoid) (h : a * t = t) (x : Fin D → Z5) : t.val x ∈ U :=
    ⟨t.val x, congrArg (fun r : S.transitionMonoid => r.val x) h⟩

  let restricted (t : S.transitionMonoid) (hL : a * t = t) : Module.End Z5 U :=
    (t.val.comp U.subtype).codRestrict U fun x => lands t hL x.val
  have restrictedRank (t : S.transitionMonoid) (hL : a * t = t) (hR : t * a = t) :
      Module.finrank Z5 (restricted t hL).range = rnk(t) := by
    let embedInAmbient := U.subtype.comp (restricted t hL).range.subtype
    have hInj : Function.Injective embedInAmbient := U.subtype_injective.comp
      (restricted t hL).range.subtype_injective
    have hRange : embedInAmbient.range = t.val.range := by
      ext v
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := y.prop
        exact ⟨x.val, congrArg (fun z : U => z.val) hx⟩
      · rintro ⟨x, rfl⟩
        let ax : U := ⟨a.val x,LinearMap.mem_range_self a.val x⟩
        refine ⟨⟨restricted t hL ax,LinearMap.mem_range_self _ _⟩, ?_⟩
        exact congrArg (fun s : S.transitionMonoid => s.val x) hR
    rw [← LinearMap.finrank_range_of_inj hInj, hRange]
  have idem : IsIdempotentElem (restricted e eL) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun t : S.transitionMonoid => t.val x.val) eIdem
  let Reach := S.reachableIn U
  let decode (x : Reach) : Finset (Fin 9) :=
    Finset.univ.filter (fun i => S.reachedMeaning Function.injective_id x i = 0)
  let step (t : S.transitionMonoid) (hL : a * t = t) :=
    S.actOnReachable t (fun x : U => lands t hL x.val)
  have color (t : S.transitionMonoid) (hL : a * t = t) (x : Reach)
      (label : Fin 9) (ht : sem t = transformationConstant label) :
      decode (step t hL x) = Finset.univ.filter (fun _ => label = 0) := by
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    change S.reachedMeaning Function.injective_id (step t hL x) i = 0 ↔ label = 0
    have hMeaning : S.reachedMeaning Function.injective_id (step t hL x) =
        sem t * S.reachedMeaning Function.injective_id x :=
      S.reachedMeaning_actOnReachable Function.injective_id t _ x
    rw [hMeaning, ht]
    rfl
  apply no_rank_four_opposite_constant_projection record recordOnto ha5 hQ
    (restricted e eL) (restricted r hrL) idem
    ((restrictedRank e eL eR).trans e4) ((restrictedRank r hrL hrR).trans hr3)
    (fun x => eQ x.val) (fun x => hrQ x.val) Reach decode
    (fun x => (step e eL x).prop) (fun x => (step r hrL x).prop)
  · intro x
    change decode (step e eL x) = ∅
    simpa using color e eL x 1 eSem
  · intro x
    change decode (step r hrL x) = Finset.univ
    simpa using color r hrL x 0 hr
  · intro f
    obtain ⟨x,hx⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen p
      (fun i => labelInNine (f.val i)) (by
        funext i
        rw [hp]
        exact ite_eq_left (f.val i).isLt)
    let low := S.actOnReachable a (fun y : p.val.range => lands a haa y.val) x
    let high := S.actOnReachable right (fun y : p.val.range => lands right rightL y.val) x
    refine ⟨low,high,rightQ x.val.val, ?_, ?_⟩
    · ext i
      simp only [decode, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      have decodeLow : S.reachedMeaning Function.injective_id low =
          sem a * S.reachedMeaning Function.injective_id x :=
        S.reachedMeaning_actOnReachable Function.injective_id a _ x
      rw [decodeLow, hx, ha]
      change ternaryErasure 2 1 (labelInNine (f.val i)) = 0 ↔ f.val i = 0
      generalize f.val i = z
      fin_cases z <;> decide
    · ext i
      simp only [decode, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      have decodeHigh : S.reachedMeaning Function.injective_id high =
          sem right * S.reachedMeaning Function.injective_id x :=
        S.reachedMeaning_actOnReachable Function.injective_id right _ x
      rw [decodeHigh, hx, rightSem]
      change ternaryErasure 2 0 (labelInNine (f.val i)) = 0 ↔ f.val i ≠ 1
      generalize f.val i = z
      fin_cases z <;> decide



set_option maxHeartbeats 1700000 in
/-- The actual constant word (ABA) has stabilized in rank three by its
second power. -/
theorem historical_cyclic_first_constant_word_square_rank_three
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p) (hp7 : rnk(p) = 7)
    (d : HistoricalCyclicRankFiveErasures S p) :
    let w := d.first.word * d.second.word * d.first.word
    rnk(w ^ 2) = 3 := by
  let a := d.first.word
  let b := d.second.word
  let w := a * b * a
  let J := a.val.ker ⊔ b.val.ker
  let Q := (Fin D → Z5) ⧸ J
  have haa : a * a = a := d.first.idempotent
  have hbb : b * b = b := d.second.idempotent
  have haL : a * w = w := by simp only [w, ← mul_assoc, haa]
  have haR : w * a = w := by simp only [w, mul_assoc, haa]
  have qA := idempotent_preserves_kernel_quotient a.val
    (congrArg Subtype.val haa) J le_sup_left
  have qB := idempotent_preserves_kernel_quotient b.val
    (congrArg Subtype.val hbb) J le_sup_right
  have wQ (x : Fin D → Z5) : J.mkQ (w.val x) = J.mkQ x := by
    change J.mkQ (a.val (b.val (a.val x))) = J.mkQ x
    rw [qA,qB,qA]
  have powersQ (n : ℕ) (x : Fin D → Z5) : J.mkQ ((w ^ n).val x) = J.mkQ x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact (wQ ((w ^ n).val x)).trans ih
  have hPair := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp
    d.first.meaning d.second.meaning d.first.rightAbsorbed d.second.rightAbsorbed hp7
  have hQ : Module.finrank Z5 Q = 3 :=
    finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7
      d.first.imageRank d.second.imageRank hPair
  have lower : 3 ≤ rnk(w ^ 2) := by
    let proj := J.mkQ.comp (w ^ 2).val.range.subtype
    have onto : Function.Surjective proj := by
      intro q
      obtain ⟨x, rfl⟩ := J.mkQ_surjective q
      exact ⟨⟨(w ^ 2).val x, LinearMap.mem_range_self _ _⟩, powersQ 2 x⟩
    have hd := proj.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top,hQ] at hd
    omega
  change rnk(w ^ 2) = 3
  have wordBound := historical_cyclic_first_constant_word_rank_le_four S p d
  change sem w = transformationConstant 1 ∧ rnk(w) ≤ 4 at wordBound
  by_contra hbad
  have imageIn : (w ^ 2).val.range ≤ w.val.range := by
    rw [pow_two]
    exact LinearMap.range_comp_le_range w.val w.val
  have hi := Submodule.finrank_mono imageIn
  have rankFour : rnk(w) = 4 := by omega
  have sameRange : (w ^ 2).val.range = w.val.range :=
    Submodule.eq_of_le_of_finrank_le imageIn (by omega)
  obtain ⟨n,hn,hnIdem,hnRange⟩ := exists_positive_idempotent_power_with_stable_range
    w.val (show (w.val ^ 2).range = w.val.range from sameRange)
  let e := w ^ n
  have hLeft : a * e = e := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [e,hk,pow_succ',← mul_assoc,haL]
  have hRight : e * a = e := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [e,hk,pow_succ,mul_assoc,haR]
  have semIdem : IsIdempotentElem (transformationConstant (1 : Fin 9)) := by
    funext i
    rfl
  have eSem : sem e = transformationConstant 1 := by
    rw [show e = w ^ n from rfl, map_pow,wordBound.1, semIdem.pow_eq hn.ne']
  have eRank : rnk(e) = 4 := by
    change Module.finrank Z5 (w.val ^ n).range = 4
    rw [hnRange,rankFour]
  have eIdem : e * e = e := Subtype.ext hnIdem
  exact historical_cyclic_no_rank_four_constant_one_idempotent S hgen p hp hpp hp7 d e
    eSem eIdem hLeft hRight eRank (powersQ n)

end Actual

end Fugue
