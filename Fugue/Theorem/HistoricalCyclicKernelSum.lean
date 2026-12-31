import Fugue.Theorem.HistoricalPairOperators
import Fugue.Theorem.HistoricalRankFourExclusion

namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def orientedSide (s : Finset (Fin 9)) : Finset (Fin 9) :=
  if 0 ∈ s then s else sᶜ

private theorem orientedSide_mem (s : Finset (Fin 9)) : 0 ∈ orientedSide s := by
  unfold orientedSide
  split <;> simp_all

private theorem orientedSide_eq_cases {s t : Finset (Fin 9)} (h : orientedSide s = orientedSide t) :
    t = s ∨ t = sᶜ := by
  by_cases hs : 0 ∈ s <;> by_cases ht : 0 ∈ t
  · exact Or.inl (by simpa [orientedSide, hs, ht] using h.symm)
  · apply Or.inr
    have eq : s = tᶜ := by simpa [orientedSide, hs, ht] using h
    simpa using congrArg (fun u : Finset (Fin 9) => uᶜ) eq.symm
  · exact Or.inr (by simpa [orientedSide, hs, ht] using h.symm)
  · apply Or.inl
    have eq : tᶜ = sᶜ := by simpa [orientedSide, hs, ht] using h.symm
    simpa using congrArg (fun u : Finset (Fin 9) => uᶜ) eq

private theorem oriented_ternary_endpoints_determine (f g : NineTernarySurjections)
    (hl : orientedSide (ternaryLowerEndpoint f.val) = orientedSide (ternaryLowerEndpoint g.val))
    (hr : orientedSide (ternaryUpperEndpoint f.val) = orientedSide (ternaryUpperEndpoint g.val)) :
    f = g := by
  have subset := (ternary_endpoints_strict g.prop).subset
  rcases orientedSide_eq_cases hl with hl' | hl' <;> rcases orientedSide_eq_cases hr with hr' | hr'
  · exact Subtype.ext (ternary_endpoints_determine hl'.symm hr'.symm)
  · rw [hl', hr'] at subset
    obtain ⟨i, hi⟩ := f.prop 0
    have hin : i ∈ ternaryLowerEndpoint f.val := by simp [ternaryLowerEndpoint, hi]
    have hout := subset hin
    simp [ternaryUpperEndpoint, hi] at hout
  · rw [hl', hr'] at subset
    obtain ⟨i, hi⟩ := f.prop 1
    have hin : i ∈ (ternaryLowerEndpoint f.val)ᶜ := by simp [ternaryLowerEndpoint, hi]
    have hout := subset hin
    simp [ternaryUpperEndpoint, hi] at hout
  · rw [hl', hr'] at subset
    obtain ⟨i, hi⟩ := f.prop 2
    have hin : i ∈ (ternaryLowerEndpoint f.val)ᶜ := by simp [ternaryLowerEndpoint, hi]
    have hout := subset hin
    simp [ternaryUpperEndpoint, hi] at hout

/-- With complement closure, a binary record fiber of size at most 25 stores
at most 12 oriented sides. Two such sides encode each nested ternary pair. -/
theorem no_three_dimensional_complement_binary_fibres
    {Q R : Type*} [Finite Q] [Finite R] (hq : Nat.card Q = 125)
    (record : R → Q) (decode : R → Finset (Fin 9))
    (cap : ∀ q, Nat.card {r : R // record r = q} ≤ 25)
    (flip : R → R) (same : ∀ r, record (flip r) = record r)
    (complement : ∀ r, decode (flip r) = (decode r)ᶜ)
    (endpoints : ∀ f : NineTernarySurjections, ∃ x y : R,
      record x = record y ∧ decode x = ternaryLowerEndpoint f.val ∧
        decode y = ternaryUpperEndpoint f.val) : False := by
  classical
  let family (q : Q) := {s : Finset (Fin 9) // ∃ r : R, record r = q ∧ decode r = s}
  let positive (q : Q) := {s : Finset (Fin 9) // 0 ∈ s ∧ ∃ r : R, record r = q ∧ decode r = s}
  have closed (q : Q) (s : Finset (Fin 9)) (hs : ∃ r : R, record r = q ∧ decode r = s) :
      ∃ r : R, record r = q ∧ decode r = sᶜ := by
    obtain ⟨r, hr, hd⟩ := hs
    exact ⟨flip r, (same r).trans hr, (complement r).trans (congrArg (fun u : Finset (Fin 9) => uᶜ) hd)⟩
  have capacity (q : Q) : Nat.card (positive q) ≤ 12 := by
    let into (s : family q) : {r : R // record r = q} := ⟨s.prop.choose, s.prop.choose_spec.1⟩
    have hinj : Function.Injective into := by
      intro s t h
      have hv : s.prop.choose = t.prop.choose := congrArg (fun u : {r : R // record r = q} => u.val) h
      exact Subtype.ext (s.prop.choose_spec.2.symm.trans ((congrArg decode hv).trans t.prop.choose_spec.2))
    let pack (s : positive q × Bool) : family q :=
      match s.2 with
      | false => ⟨s.1.val, s.1.prop.2⟩
      | true => ⟨s.1.valᶜ, closed q s.1.val s.1.prop.2⟩
    have hp : Function.Injective pack := by
      rintro ⟨s, i⟩ ⟨t, j⟩ h
      have he := congrArg (fun v : family q => v.val) h
      cases i <;> cases j
      · exact Prod.ext (Subtype.ext he) rfl
      · have hx : s.val = t.valᶜ := he
        have hm := s.prop.1
        rw [hx, Finset.mem_compl] at hm
        exact False.elim (hm t.prop.1)
      · have hx : s.valᶜ = t.val := he
        have hm := t.prop.1
        rw [← hx, Finset.mem_compl] at hm
        exact False.elim (hm s.prop.1)
      · have hx : s.valᶜ = t.valᶜ := he
        have hv : s.val = t.val := by simpa using congrArg (fun u : Finset (Fin 9) => uᶜ) hx
        exact Prod.ext (Subtype.ext hv) rfl
    have bound := (Nat.card_le_card_of_injective pack hp).trans
      ((Nat.card_le_card_of_injective into hinj).trans (cap q))
    have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [Nat.card_prod, two] at bound
    omega
  let : ∀ q, Fintype (positive q) := fun q => Fintype.ofFinite _
  let slot (q : Q) : positive q ↪ Fin 12 := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Nat.card_eq_fintype_card] using capacity q))
  have slots_same {q r : Q} {s : positive q} {t : positive r} (heq : q = r)
      (h : slot q s = slot r t) : s.val = t.val := by
    subst r
    exact congrArg (fun x : positive q => x.val) ((slot q).injective h)
  have oriented (r : R) (s : Finset (Fin 9)) (q : Q) (hr : record r = q) (hd : decode r = s) :
      orientedSide s ∈ {t : Finset (Fin 9) | ∃ r : R, record r = q ∧ decode r = t} := by
    unfold orientedSide
    split
    · exact ⟨r, hr, hd⟩
    · exact closed q s ⟨r, hr, hd⟩
  choose x y hr hl hh using endpoints
  let place (f : NineTernarySurjections) := record (x f)
  let lower (f : NineTernarySurjections) : positive (place f) :=
    ⟨orientedSide (ternaryLowerEndpoint f.val), orientedSide_mem _,
      oriented (x f) _ _ rfl (hl f)⟩
  let upper (f : NineTernarySurjections) : positive (place f) :=
    ⟨orientedSide (ternaryUpperEndpoint f.val), orientedSide_mem _,
      oriented (y f) _ _ (hr f).symm (hh f)⟩
  let encode (f : NineTernarySurjections) : Q × Fin 12 × Fin 12 :=
    ⟨place f, slot _ (lower f), slot _ (upper f)⟩
  have einj : Function.Injective encode := by
    intro f g h
    have hq' : place f = place g := congrArg Prod.fst h
    exact oriented_ternary_endpoints_determine f g
      (slots_same hq' (congrArg (fun v : Q × Fin 12 × Fin 12 => v.2.1) h))
      (slots_same hq' (congrArg (fun v : Q × Fin 12 × Fin 12 => v.2.2) h))
  have coded := Nat.card_le_card_of_injective encode einj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, hq] at coded
  have minimum := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega

section ActualKernels

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id

set_option maxHeartbeats 1600000 in
/-- Three actual cyclic erasures in a rank-seven ternary corner have common
quotient dimension at most two. -/
theorem historical_cyclic_erasure_quotient_dimension_le_two
    (hgen : Function.Surjective interpret) (p a b c : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3)
    (ha : sem a = ternaryErasure 2 1) (hb : sem b = ternaryErasure 0 2)
    (hc : sem c = ternaryErasure 1 0)
    (haa : a * a = a) (hbb : b * b = b) (hcc : c * c = c)
    (har : a * p = a) (hbr : b * p = b)
    (hp7 : Module.finrank Z5 p.val.range = 7)
    (ha5 : Module.finrank Z5 a.val.range = 5) (hb5 : Module.finrank Z5 b.val.range = 5) :
    Module.finrank Z5 ((Fin D → Z5) ⧸ (a.val.ker ⊔ b.val.ker ⊔ c.val.ker)) ≤ 2 := by
  classical
  let V := Fin D → Z5
  let J := a.val.ker ⊔ b.val.ker
  let H := J ⊔ c.val.ker
  let Q := V ⧸ H
  let U := a.val.range
  change Module.finrank Z5 Q ≤ 2
  by_contra hlarge
  have hi := stream_pair_kernel_inter_eq_ternary_kernel S hgen p a b hp ha hb har hbr hp7
  have hpair := finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val hp7 ha5 hb5 hi
  have jdim := J.finrank_quotient_add_finrank
  have hdim := H.finrank_quotient_add_finrank
  have inc : J ≤ H := le_sup_left
  have hle := Submodule.finrank_mono inc
  change Module.finrank Z5 (V ⧸ J) = 3 at hpair
  change Module.finrank Z5 (V ⧸ J) + Module.finrank Z5 J = Module.finrank Z5 V at jdim
  change Module.finrank Z5 Q + Module.finrank Z5 H = Module.finrank Z5 V at hdim
  have hQ : Module.finrank Z5 Q = 3 := by omega
  let : Fintype Q := Fintype.ofFinite _
  have hq : Nat.card Q = 125 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card, hQ]
    decide
  have fixA (x : V) : H.mkQ (a.val x) = H.mkQ x :=
    idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val haa) H
      ((show a.val.ker ≤ J from le_sup_left).trans inc) x
  have fixB (x : V) : H.mkQ (b.val x) = H.mkQ x :=
    idempotent_preserves_kernel_quotient b.val (congrArg Subtype.val hbb) H
      ((show b.val.ker ≤ J from le_sup_right).trans inc) x
  have fixC (x : V) : H.mkQ (c.val x) = H.mkQ x :=
    idempotent_preserves_kernel_quotient c.val (congrArg Subtype.val hcc) H le_sup_right x
  let cycle := a * c * b
  have fixCycle (x : V) : H.mkQ (cycle.val x) = H.mkQ x := by
    change H.mkQ (a.val (c.val (b.val x))) = _
    rw [fixA, fixC, fixB]
  have cycleMeaning : sem cycle = ternaryErasure 2 1 * ternaryErasure 1 0 * ternaryErasure 0 2 := by
    change sem (a * c * b) = _
    rw [map_mul, map_mul, ha, hb, hc]
  let mapsA (x : V) : a.val x ∈ U := LinearMap.mem_range_self a.val x
  let mapsCycle (x : V) : cycle.val x ∈ U := ⟨c.val (b.val x), rfl⟩
  let record : U →ₗ[Z5] Q := H.mkQ.comp a.val.range.subtype
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨v, rfl⟩ := H.mkQ_surjective q
    exact ⟨⟨a.val v, mapsA v⟩, fixA v⟩
  let read (x : S.reachableIn U) : Finset (Fin 9) :=
    Finset.univ.filter fun i => S.reachedMeaning Function.injective_id x i = 0
  let flip (x : S.reachableIn U) := S.actOnReachable cycle (fun z => mapsCycle z.val) x
  have flipRecord (x : S.reachableIn U) : record (flip x).val = record x.val := fixCycle x.val.val
  have flipRead (x : S.reachableIn U) : read (flip x) = (read x)ᶜ := by
    have hfix : S.actOnReachable a (fun z : U => mapsA z.val) x = x := by
      apply Subtype.ext
      apply Subtype.ext
      exact (LinearMap.IsIdempotentElem.mem_range_iff (congrArg Subtype.val haa)).mp x.val.prop
    have hfixed := S.reachedMeaning_actOnReachable Function.injective_id a
      (fun z : U => mapsA z.val) x
    rw [hfix, ha] at hfixed
    have marked : ∀ j : Fin 9, j = ternaryErasure 2 1 j → j = 0 ∨ j = 1 := by
      intro j
      fin_cases j <;> decide
    have switch : ∀ j : Fin 9, (j = 0 ∨ j = 1) →
        ((ternaryErasure 2 1 * ternaryErasure 1 0 * ternaryErasure 0 2) j = 0 ↔ j ≠ 0) := by
      intro j
      fin_cases j <;> decide
    have hflip := S.reachedMeaning_actOnReachable Function.injective_id cycle
      (fun z : U => mapsCycle z.val) x
    rw [cycleMeaning] at hflip
    ext i
    simp only [read, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rw [show S.reachedMeaning Function.injective_id (flip x) i =
       (ternaryErasure 2 1 * ternaryErasure 1 0 * ternaryErasure 0 2)
          (S.reachedMeaning Function.injective_id x i) from congrFun hflip i]
    exact switch _ (marked _ (congrFun hfixed i))
  have endpointWords (f : NineTernarySurjections) : ∃ x y : S.reachableIn U,
      record x.val = record y.val ∧ read x = ternaryLowerEndpoint f.val ∧
        read y = ternaryUpperEndpoint f.val := by
    let label (i : Fin 3) : Fin 9 := i.castLE (by decide)
    let semantic : Function.End (Fin 9) := label ∘ f.val
    obtain ⟨z, hz⟩ := S.exists_reachableIn_range_with_meaning Function.injective_id hgen p semantic (by
      rw [hp]
      funext i
      change prefixRetraction (by decide : 0 < 9) 3 (label (f.val i)) = label (f.val i)
      exact ite_eq_left (f.val i).isLt)
    let x := S.actOnReachable a (fun t : p.val.range => mapsA t.val) z
    let t := S.actOnReachable cycle (fun t : p.val.range => mapsCycle t.val) z
    have haRead := S.reachedMeaning_actOnReachable Function.injective_id a
      (fun t : p.val.range => mapsA t.val) z
    have htRead := S.reachedMeaning_actOnReachable Function.injective_id cycle
      (fun t : p.val.range => mapsCycle t.val) z
    rw [ha, hz] at haRead
    rw [cycleMeaning, hz] at htRead
    have lookA (i : Fin 3) : ternaryErasure 2 1 (label i) = 0 ↔ i = 0 := by
      fin_cases i <;> decide
    have lookT (i : Fin 3) : (ternaryErasure 2 1 * ternaryErasure 1 0 * ternaryErasure 0 2)
        (label i) = 0 ↔ i = 1 := by
      fin_cases i <;> decide
    refine ⟨x, flip t, ?_, ?_, ?_⟩
    · rw [flipRecord]
      exact (fixA z.val.val).trans (fixCycle z.val.val).symm
    · ext i
      simp only [read, ternaryLowerEndpoint, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show S.reachedMeaning Function.injective_id x i = ternaryErasure 2 1 (label (f.val i)) from
        congrFun haRead i]
      exact lookA _
    · rw [flipRead]
      ext i
      simp only [read, ternaryUpperEndpoint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rw [show S.reachedMeaning Function.injective_id t i =
        (ternaryErasure 2 1 * ternaryErasure 1 0 * ternaryErasure 0 2) (label (f.val i)) from
        congrFun htRead i]
      exact not_congr (lookT _)
  exact no_three_dimensional_complement_binary_fibres hq (fun x : S.reachableIn U => record x.val)
    read (card_reachable_record_fiber_le_twenty_five record onto ha5 hQ (S.reachableIn U))
    flip flipRecord flipRead endpointWords

/-- The sum of the three cyclic kernels inside the ternary image has
dimension at least five. The actual maps absorb the ternary projection. -/
theorem historical_cyclic_erasure_kernel_sum_dim_ge_five
    (hgen : Function.Surjective interpret) (p a b c : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 3) (hpp : p * p = p)
    (ha : sem a = ternaryErasure 2 1) (hb : sem b = ternaryErasure 0 2)
    (hc : sem c = ternaryErasure 1 0)
    (haa : a * a = a) (hbb : b * b = b) (hcc : c * c = c)
    (har : a * p = a) (hbr : b * p = b) (hcr : c * p = c)
    (hp7 : Module.finrank Z5 p.val.range = 7)
    (ha5 : Module.finrank Z5 a.val.range = 5) (hb5 : Module.finrank Z5 b.val.range = 5) :
    5 ≤ Module.finrank Z5
      ((a.val.ker.comap p.val.range.subtype ⊔ b.val.ker.comap p.val.range.subtype) ⊔
        c.val.ker.comap p.val.range.subtype : Submodule Z5 p.val.range) := by
  let V := Fin D → Z5
  let W := p.val.range
  let H := a.val.ker ⊔ b.val.ker ⊔ c.val.ker
  let Q := V ⧸ H
  let relative := a.val.ker.comap p.val.range.subtype ⊔ b.val.ker.comap p.val.range.subtype ⊔
    c.val.ker.comap p.val.range.subtype
  change 5 ≤ Module.finrank Z5 relative
  have dimQ : Module.finrank Z5 Q ≤ 2 :=
    historical_cyclic_erasure_quotient_dimension_le_two S hgen p a b c hp ha hb hc
      haa hbb hcc har hbr hp7 ha5 hb5
  let proj : V →ₗ[Z5] W := p.val.rangeRestrict
  let record : W →ₗ[Z5] Q := H.mkQ.comp p.val.range.subtype
  have absorb (t : S.transitionMonoid) (ht : t * p = t) (v : V) :
      t.val (p.val v) = t.val v := congrArg (fun k : S.transitionMonoid => k.val v) ht
  have pk : p.val.ker ≤ a.val.ker := by
    intro v hv
    have he := absorb a har v
    rw [LinearMap.mem_ker.mp hv, map_zero] at he
    exact LinearMap.mem_ker.mpr he.symm
  have hpIdem : IsIdempotentElem p.val := congrArg Subtype.val hpp
  have inc : p.val.ker ≤ H := pk.trans (le_sup_left.trans le_sup_left)
  have onto : Function.Surjective record := by
    intro q
    obtain ⟨v, rfl⟩ := H.mkQ_surjective q
    exact ⟨proj v, idempotent_preserves_kernel_quotient p.val hpIdem H inc v⟩
  have mapKer (t : S.transitionMonoid) (ht : t * p = t) :
      t.val.ker.map proj ≤ t.val.ker.comap p.val.range.subtype := by
    rintro _ ⟨v, hv, rfl⟩
    change t.val (p.val v) = 0
    rw [absorb t ht]
    exact LinearMap.mem_ker.mp hv
  have imageIn : H.map proj ≤ relative := by
    change ((a.val.ker ⊔ b.val.ker) ⊔ c.val.ker).map proj ≤ relative
    rw [Submodule.map_sup, Submodule.map_sup]
    exact sup_le_sup (sup_le_sup (mapKer a har) (mapKer b hbr)) (mapKer c hcr)
  have kerIn : record.ker ≤ relative := by
    intro x hx
    apply imageIn
    have hv : H.mkQ x.val = 0 := LinearMap.mem_ker.mp hx
    have hmem : x.val ∈ H := by
      have hzero : x.val ∈ H.mkQ.ker := LinearMap.mem_ker.mpr hv
      simpa only [Submodule.ker_mkQ] using hzero
    refine ⟨x.val, hmem, Subtype.ext ?_⟩
    exact (LinearMap.IsIdempotentElem.mem_range_iff hpIdem).mp x.prop
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := Z5) (V := W) (V₂ := Q) record
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, hp7] at hrank
  have lower : 5 ≤ Module.finrank Z5 record.ker := by omega
  exact lower.trans (Submodule.finrank_mono kerIn)

end ActualKernels

end Fugue
