import Fugue.Theorem.HistoricalBinaryFiber
import Mathlib.Data.Nat.Choose.Vandermonde

namespace Fugue

local notation "Z5" => ZMod 5
local instance historicalForbiddenFibersPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A forbidden covector that varies within a two-dimensional record fiber
cuts its 25 points to at most 20 reachable ones. -/
theorem card_reachable_record_fiber_le_twenty_of_covector
    {U Q : Type*} [AddCommGroup U] [Module Z5 U] [FiniteDimensional Z5 U] [Finite U]
    [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q]
    (record : U →ₗ[Z5] Q) (onto : Function.Surjective record)
    (hU : Module.finrank Z5 U = 5) (hQ : Module.finrank Z5 Q = 3)
    (phi : U →ₗ[Z5] Z5) (reach : Set U) (avoids : ∀ x : reach, phi x.val ≠ 0)
    (y : U) (hy : record y = 0) (hyPhi : phi y ≠ 0) (q : Q) :
    Nat.card {x : reach // record x.val = q} ≤ 20 := by
  classical
  let project := record.prod phi
  have ontoPair : Function.Surjective project := by
    rintro ⟨r,z⟩
    obtain ⟨x,hx⟩ := onto r
    refine ⟨x + ((z - phi x) * (phi y)⁻¹) • y, ?_⟩
    apply Prod.ext
    · change record (x + ((z - phi x) * (phi y)⁻¹) • y) = r
      rw [map_add, map_smul, hx, hy, smul_zero, add_zero]
    · change phi (x + ((z - phi x) * (phi y)⁻¹) • y) = z
      rw [map_add, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hyPhi, mul_one]
      exact add_sub_cancel _ _
  let Nonzero := {z : Z5 // z ≠ 0}
  let layer (z : Nonzero) := (ontoPair (q,z.val)).choose
  have anchor (z : Nonzero) : project (layer z) = (q,z.val) := (ontoPair _).choose_spec
  let value (x : {x : reach // record x.val = q}) : Nonzero := ⟨phi x.val.val, avoids x.val⟩
  let code (x : {x : reach // record x.val = q}) : Nonzero × project.ker :=
    (value x, ⟨x.val.val - layer (value x), by
      rw [LinearMap.mem_ker, map_sub, anchor]
      change (record x.val.val, phi x.val.val) - (q, phi x.val.val) = 0
      rw [x.prop, sub_self]⟩)
  have injective : Function.Injective code := by
    intro x x' he
    have he1 : value x = value x' := congrArg Prod.fst he
    have he2 : x.val.val - layer (value x) = x'.val.val - layer (value x') :=
      congrArg (fun v : Nonzero × project.ker => v.2.val) he
    rw [he1] at he2
    exact Subtype.ext (Subtype.ext (sub_left_injective he2))
  have hDim := project.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoPair, finrank_top, Module.finrank_prod, hQ,
    Module.finrank_self, hU] at hDim
  have hOne : Module.finrank Z5 project.ker = 1 := by omega
  let : Fintype project.ker := Fintype.ofFinite _
  have hFive : Nat.card project.ker = 5 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card, hOne]
    decide
  have hFour : Nat.card Nonzero = 4 := by
    change Nat.card {z : Z5 // z ≠ 0} = 4
    rw [Nat.card_eq_fintype_card]
    decide
  have hcap := Nat.card_le_card_of_injective code injective
  rw [Nat.card_prod, hFour, hFive] at hcap
  exact hcap

private theorem nontrivial_family_card_le_eighteen {X : Type*} [Finite X]
    (decode : X → Finset (Fin 9)) (hsize : Nat.card X ≤ 20)
    (hempty : ∅ ∈ Set.range decode) (hfull : Finset.univ ∈ Set.range decode) :
    Nat.card (nontrivialFiberFamily decode) ≤ 18 := by
  classical
  let Used := Set.range decode
  let excluded (s : Used) := s.val = ∅ ∨ s.val = Finset.univ
  let proper (s : nontrivialFiberFamily decode) : {z : Used // ¬ excluded z} :=
    ⟨⟨s.val,s.prop.2.2⟩, fun h => by
      rcases h with he | he
      · have hz : s.val = (∅ : Finset (Fin 9)) := he
        exact (by decide : ¬ (∅ : Finset (Fin 9)).Nonempty) (hz ▸ s.prop.1)
      · exact s.prop.2.1 he⟩
  have hi : Function.Injective proper := by
    intro s t h
    exact Subtype.ext (congrArg (fun z : {z : Used // ¬excluded z} => z.val.val) h)
  let bottom : {z : Used // excluded z} := ⟨⟨∅,hempty⟩,Or.inl rfl⟩
  let top : {z : Used // excluded z} := ⟨⟨Finset.univ,hfull⟩,Or.inr rfl⟩
  have distinct : bottom ≠ top := by
    intro h
    have he : (∅ : Finset (Fin 9)) = Finset.univ :=
      congrArg (fun z : {z : Used // excluded z} => z.val.val) h
    exact (by decide : (∅ : Finset (Fin 9)) ≠ Finset.univ) he
  let two (b : Bool) := if b then top else bottom
  have twoInj : Function.Injective two := by
    intro b b' he
    cases b <;> cases b' <;> simp_all [two]
  have minTwo := Nat.card_le_card_of_injective two twoInj
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at minTwo
  have properCard := Nat.card_le_card_of_injective proper hi
  have total := Nat.card_congr (Equiv.sumCompl excluded)
  rw [Nat.card_sum] at total
  have usedCard := Nat.card_le_card_of_surjective (Set.rangeFactorization decode)
    Set.rangeFactorization_surjective
  change Nat.card Used ≤ Nat.card X at usedCard
  omega

private theorem proper_nine_pairs_le_one_hundred_forty_four
    (family : Set (Finset (Fin 9))) (hproper : ∀ s ∈ family, s.Nonempty ∧ s ≠ Finset.univ)
    (hsize : Nat.card family ≤ 18) :
    Nat.card (StrictComparablePairs family) ≤ 144 := by
  let rank (s : family) : Fin 8 := ⟨s.val.card - 1, by
    have hne := Finset.card_pos.mpr (hproper s.val s.prop).1
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ s.val, (hproper s.val s.prop).2⟩)
    simp at hlt
    omega⟩
  have hstrict {s t : family} (h : s < t) : rank s ≠ rank t := by
    intro he
    have hcard : s.val.card - 1 = t.val.card - 1 := congrArg Fin.val he
    have hlt := Finset.card_lt_card (show s.val ⊂ t.val from h)
    have hs := Finset.card_pos.mpr (hproper s.val s.prop).1
    omega
  have hc := card_strict_pairs_add_card_le_choose_add_rank_range rank (@hstrict)
  have hrange : Nat.card (Set.range rank) ≤ 8 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : Set.range rank → Fin 8) Subtype.val_injective
  by_cases h18 : Nat.card family = 18
  · rw [h18, show Nat.choose 18 2 = 153 by decide] at hc
    omega
  · have h17 : Nat.card family ≤ 17 := by omega
    have hchoose := Nat.choose_le_choose 2 h17
    rw [show Nat.choose 17 2 = 136 by decide] at hchoose
    omega


/-- Matched binary endpoints, two constants, and the ternary cardinal
bound force every forbidden covector to be constant along record fibers. -/
theorem forbidden_covector_vanishes_on_binary_record_kernel
    {U Q : Type*} [AddCommGroup U] [Module Z5 U] [FiniteDimensional Z5 U] [Finite U]
    [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q] [Finite Q]
    (record : U →ₗ[Z5] Q) (onto : Function.Surjective record)
    (hU : Module.finrank Z5 U = 5) (hQ : Module.finrank Z5 Q = 3)
    (phi : U →ₗ[Z5] Z5) (reach : Set U) (avoids : ∀ x : reach, phi x.val ≠ 0)
    (decode : reach → Finset (Fin 9))
    (constant0 constant1 : reach → reach)
    (hconstant0 : ∀ x, record (constant0 x).val = record x.val ∧ decode (constant0 x) = ∅)
    (hconstant1 : ∀ x, record (constant1 x).val = record x.val ∧ decode (constant1 x) = Finset.univ)
    (left right : NineTernarySurjections → reach)
    (hendpoints : ∀ f, record (left f).val = record (right f).val ∧
      decode (left f) = ternaryLowerEndpoint f.val ∧ decode (right f) = ternaryUpperEndpoint f.val)
    (y : U) (hy : record y = 0) : phi y = 0 := by
  classical
  by_contra hyPhi
  let Point (q : Q) := {x : reach // record x.val = q}
  let dec (q : Q) (x : Point q) := decode x.val
  let fits (m : NineTernarySurjections) (q : Q) :=
    ternaryLowerEndpoint m.val ∈ Set.range (dec q) ∧ ternaryUpperEndpoint m.val ∈ Set.range (dec q)
  let cell (q : Q) : {m // fits m q} ↪ Fin 144 := by
    by_cases hq : Nonempty (Point q)
    · let x := Classical.choice hq
      have hempty : ∅ ∈ Set.range (dec q) :=
        ⟨⟨constant0 x.val, (hconstant0 _).1.trans x.prop⟩,(hconstant0 _).2⟩
      have hfull : Finset.univ ∈ Set.range (dec q) :=
        ⟨⟨constant1 x.val, (hconstant1 _).1.trans x.prop⟩,(hconstant1 _).2⟩
      let family := nontrivialFiberFamily (dec q)
      have h18 : Nat.card family ≤ 18 := nontrivial_family_card_le_eighteen (dec q)
        (card_reachable_record_fiber_le_twenty_of_covector record onto hU hQ phi reach avoids y hy hyPhi q)
        hempty hfull
      let encode : {m // fits m q} ↪ StrictComparablePairs family :=
        ⟨fun m =>
          let prop := ternary_endpoints_proper m.val.prop
          ⟨(⟨ternaryLowerEndpoint m.val.val, prop.1, prop.2.1, m.prop.1⟩,
            ⟨ternaryUpperEndpoint m.val.val, prop.2.2.1, prop.2.2.2, m.prop.2⟩),
            ternary_endpoints_strict m.val.prop⟩, by
          intro m n h
          apply Subtype.ext
          apply Subtype.ext
          exact ternary_endpoints_determine
            (congrArg (fun p : StrictComparablePairs family => p.val.1.val) h)
            (congrArg (fun p : StrictComparablePairs family => p.val.2.val) h)⟩
      have h144 := proper_nine_pairs_le_one_hundred_forty_four family (fun _ h => ⟨h.1,h.2.1⟩) h18
      let : Fintype (StrictComparablePairs family) := Fintype.ofFinite _
      exact encode.trans ((Fintype.equivFin _).toEmbedding.trans
        (Fin.castLEEmb (by simpa only [Nat.card_eq_fintype_card] using h144)))
    · have emptyDomain (m : {m // fits m q}) : False := by
        obtain ⟨x,_⟩ := m.prop.1
        exact hq ⟨x⟩
      exact ⟨fun m => (emptyDomain m).elim,fun m _ _ => (emptyDomain m).elim⟩
  let slot (m : NineTernarySurjections) := record (left m).val
  have good (m : NineTernarySurjections) : fits m (slot m) := by
    obtain ⟨hrec,hleft,hright⟩ := hendpoints m
    exact ⟨⟨⟨left m,rfl⟩,hleft⟩,⟨⟨right m,hrec.symm⟩,hright⟩⟩
  let total (m : NineTernarySurjections) : (Σ q : Q, {f // fits f q}) := ⟨slot m,⟨m, good m⟩⟩
  have hInj : Function.Injective total := by
    intro m n h
    exact congrArg (fun z : Σ q : Q, {f // fits f q} => z.2.val) h
  have bound := Nat.card_le_card_of_injective total hInj
  let : Fintype Q := Fintype.ofFinite _
  let : ∀ q : Q, Fintype {f // fits f q} := fun _ => Fintype.ofFinite _
  have h125 : Fintype.card Q = 125 := by
    rw [Module.card_eq_pow_finrank (K := Z5), ZMod.card, hQ]
    decide
  have hCap : Nat.card (Σ q : Q, {f // fits f q}) ≤ 125 * 144 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    calc
      _ ≤ ∑ _q : Q, 144 := Finset.sum_le_sum fun q _ => by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
          Nat.card_le_card_of_injective (cell q) (cell q).injective
      _ = 125 * 144 := by simp [h125]
  have needed := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  omega

/-- In a three-dimensional pair quotient, two independent covectors leave
exactly sixteen nonzero pairs of values, each with at most five lifts. -/
theorem historical_card_record_points_avoiding_two_covectors
    {Q : Type*} [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q] [Finite Q]
    (hQ : Module.finrank Z5 Q = 3)
    (left right : Q →ₗ[Z5] Z5) (hLeft : left ≠ 0)
    (hInd : ∀ a : Z5, right ≠ a • left) :
    Nat.card {q : Q // left q ≠ 0 ∧ right q ≠ 0} ≤ 80 := by
  classical
  have hAnchor : ∃ x, left x ≠ 0 := by
    by_contra! h
    exact hLeft (LinearMap.ext h)
  let x := hAnchor.choose
  have hx : left x ≠ 0 := hAnchor.choose_spec
  have hDirection : ∃ y, left y = 0 ∧ right y ≠ 0 := by
    by_contra! h
    apply hInd (right x * (left x)⁻¹)
    apply LinearMap.ext
    intro q
    let c := left q * (left x)⁻¹
    have hc : c * left x = left q := by
      dsimp [c]
      rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
    have kill : left (q - c • x) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, hc, sub_self]
    have hright := h (q - c • x) kill
    rw [map_sub, map_smul, smul_eq_mul] at hright
    have r : right q = c * right x := sub_eq_zero.mp hright
    change right q = (right x * (left x)⁻¹) * left q
    rw [r]
    dsimp [c]
    ring
  obtain ⟨y,hy,hyRight⟩ := hDirection
  let both := left.prod right
  have onto : Function.Surjective both := by
    rintro ⟨a,b⟩
    let z := (a * (left x)⁻¹) • x
    have hz : left z = a := by
      dsimp [z]
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    refine ⟨z + ((b - right z) * (right y)⁻¹) • y, ?_⟩
    apply Prod.ext
    · change left (z + ((b - right z) * (right y)⁻¹) • y) = a
      rw [map_add, map_smul left _ y, hz, hy, smul_zero, add_zero]
    · change right (z + ((b - right z) * (right y)⁻¹) • y) = b
      rw [map_add, map_smul right _ y, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hyRight, mul_one]
      exact add_sub_cancel _ _
  let Nonzero := {a : Z5 // a ≠ 0}
  let target (q : {q : Q // left q ≠ 0 ∧ right q ≠ 0}) : Nonzero × Nonzero :=
    (⟨left q.val,q.prop.1⟩,⟨right q.val,q.prop.2⟩)
  let anchor (a : Nonzero × Nonzero) := (onto (a.1.val,a.2.val)).choose
  have anchorEq (a : Nonzero × Nonzero) : both (anchor a) = (a.1.val,a.2.val) :=
    (onto _).choose_spec
  let pack (q : {q : Q // left q ≠ 0 ∧ right q ≠ 0}) :
      (Nonzero × Nonzero) × both.ker :=
    (target q, ⟨q.val - anchor (target q), by
      rw [LinearMap.mem_ker, map_sub, anchorEq]
      change (left q.val,right q.val) - (left q.val,right q.val) = 0
      exact sub_self _⟩)
  have hInj : Function.Injective pack := by
    intro q r h
    have htarget : target q = target r := congrArg Prod.fst h
    have hdifference : q.val - anchor (target q) = r.val - anchor (target r) :=
      congrArg (fun v : (Nonzero × Nonzero) × both.ker => v.2.val) h
    rw [htarget] at hdifference
    exact Subtype.ext (sub_left_injective hdifference)
  have hDim := both.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_prod, Module.finrank_self, hQ]
    at hDim
  have hOne : Module.finrank Z5 both.ker = 1 := by omega
  let : Fintype both.ker := Fintype.ofFinite _
  have hFive : Nat.card both.ker = 5 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card, hOne]
    decide
  have hFour : Nat.card Nonzero = 4 := by
    change Nat.card {z : Z5 // z ≠ 0} = 4
    rw [Nat.card_eq_fintype_card]
    decide
  have bound := Nat.card_le_card_of_injective pack hInj
  rw [Nat.card_prod, Nat.card_prod, hFour, hFive] at bound
  exact bound

/-- With 226 possible full-label meanings in each record cell, the capacity
of cells avoiding two independent covectors is below the required count. -/
theorem historical_record_cover_rules_out_two_independent_forbidden_covectors
    {Q : Type*} [AddCommGroup Q] [Module Z5 Q] [FiniteDimensional Z5 Q] [Finite Q]
    (hQ : Module.finrank Z5 Q = 3)
    (left right : Q →ₗ[Z5] Z5) (hLeft : left ≠ 0)
    (hInd : ∀ a : Z5, right ≠ a • left)
    (fits : NineTernarySurjections → Q → Prop)
    (cover : ∀ m, ∃ q, fits m q ∧ left q ≠ 0 ∧ right q ≠ 0)
    (capacity : ∀ q, Nat.card {m // fits m q} ≤ 226) : False := by
  classical
  let Good := {q : Q // left q ≠ 0 ∧ right q ≠ 0}
  let encode (m : NineTernarySurjections) : Σ q : Good, {n // fits n q.val} :=
    ⟨⟨(cover m).choose,(cover m).choose_spec.2⟩,⟨m,(cover m).choose_spec.1⟩⟩
  have hinj : Function.Injective encode := by
    intro m n h
    exact congrArg (fun z : Σ q : Good, {n // fits n q.val} => z.2.val) h
  let : Fintype Good := Fintype.ofFinite _
  let : ∀ q : Good, Fintype {m // fits m q.val} := fun _ => Fintype.ofFinite _
  have h80 : Fintype.card Good ≤ 80 := by
    simpa only [← Nat.card_eq_fintype_card] using
      historical_card_record_points_avoiding_two_covectors hQ left right hLeft hInd
  have hCap : Nat.card (Σ q : Good, {m // fits m q.val}) ≤ 80 * 226 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    calc
      _ ≤ ∑ _q : Good, 226 := Finset.sum_le_sum fun q _ => by
        simpa only [Nat.card_eq_fintype_card] using capacity q.val
      _ ≤ 80 * 226 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right 226 h80
  have need := card_nine_ternary_surjections_ge_eighteen_thousand_one_hundred_forty_seven
  have bound := (Nat.card_le_card_of_injective encode hinj).trans hCap
  omega

private theorem three_mul_le_choose_two_add_six (n : ℕ) : 3 * n ≤ n.choose 2 + 6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 3
    · interval_cases n <;> decide
    · change 3 * (n + 1) ≤ (n + 1).choose (1 + 1) + 6
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      norm_num only at *
      omega

private theorem three_mul_le_choose_two_add_three_of_large :
    ∀ n : ℕ, 6 ≤ n → 3 * n ≤ n.choose 2 + 3 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    by_cases h : 6 ≤ n
    · have prev := ih h
      change 3 * (n + 1) ≤ (n + 1).choose (1 + 1) + 3
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      norm_num only at *
      omega
    · have hn5 : n = 5 := by omega
      subst n
      decide

private theorem three_mul_le_choose_two_add_three_of_outside (n : ℕ)
    (outside : ¬ (2 ≤ n ∧ n ≤ 5)) : 3 * n ≤ n.choose 2 + 3 := by
  by_cases h : n < 2
  · interval_cases n <;> decide
  · exact three_mul_le_choose_two_add_three_of_large n (by omega)

/-- The two outside ranks contribute their same-rank and cross-rank
incomparabilities without a large enumeration of rank profiles. -/
theorem forbidden_pair_boundary_incomparable_lower_bound (a b : ℕ) :
    3 * (a + b) ≤ a.choose 2 + b.choose 2 + (a * b - b - min b (a.choose 2)) + 9 := by
  by_cases ha : 2 ≤ a ∧ a ≤ 5
  · by_cases hb : 2 ≤ b ∧ b ≤ 5
    · obtain ⟨hal,hau⟩ := ha
      obtain ⟨hbl,hbu⟩ := hb
      interval_cases a <;> interval_cases b <;> decide
    · have hA := three_mul_le_choose_two_add_six a
      have hB := three_mul_le_choose_two_add_three_of_outside b hb
      omega
  · have hA := three_mul_le_choose_two_add_three_of_outside a ha
    have hB := three_mul_le_choose_two_add_six b
    omega

open scoped BigOperators

private theorem chooseTwo_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  rw [Nat.add_choose_eq]
  simp [Finset.Nat.antidiagonal_succ, Nat.choose_one_right, add_comm, add_assoc]

private theorem eight_sum (f : Fin 8 → ℕ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem chooseTwo_sum_eight (counts : Fin 8 → ℕ) :
    (∑ i, counts i).choose 2 =
      (∑ i, (counts i).choose 2) +
        ∑ i : Fin 8, ∑ j : Fin 8, if i < j then counts i * counts j else 0 := by
  simp only [eight_sum, chooseTwo_add]
  norm_num [Fin.lt_def]
  ring

/-- The eight rank sizes and the two sharper boundary incidence bounds
suffice to bound the aggregate comparable pairs by 226. -/
theorem eight_rank_strict_pair_capacity
    (counts : Fin 8 → ℕ) (edge : Fin 8 → Fin 8 → ℕ)
    (hs : (∑ i, counts i) ≤ 23)
    (general : ∀ i j, edge i j ≤ if i < j then counts i * counts j else 0)
    (low : edge 0 1 ≤ counts 1 + min (counts 1) ((counts 0).choose 2))
    (high : edge 6 7 ≤ counts 6 + min (counts 6) ((counts 7).choose 2)) :
    (∑ i, ∑ j, edge i j) ≤ 226 := by
  let lo := counts 0 * counts 1 - counts 1 - min (counts 1) ((counts 0).choose 2)
  let hi := counts 7 * counts 6 - counts 6 - min (counts 6) ((counts 7).choose 2)
  let add (i j : Fin 8) :=
    (if i = 0 ∧ j = 1 then lo else 0) + (if i = 6 ∧ j = 7 then hi else 0)
  have each (i j : Fin 8) :
      edge i j + add i j ≤ if i < j then counts i * counts j else 0 := by
    by_cases l : i = 0 ∧ j = 1
    · obtain ⟨rfl,rfl⟩ := l
      have all := general 0 1
      simp only [show (0 : Fin 8) < 1 by decide, ite_true] at all ⊢
      change edge 0 1 + lo ≤ _
      dsimp only [lo]
      omega
    · by_cases h : i = 6 ∧ j = 7
      · obtain ⟨rfl,rfl⟩ := h
        have all := general 6 7
        simp only [show (6 : Fin 8) < 7 by decide, ite_true] at all ⊢
        simp only [add, show (6 : Fin 8) ≠ 0 by decide, false_and, ite_false,
          and_self, ite_true, zero_add]
        dsimp only [hi]
        simpa only [Nat.mul_comm (counts 7) (counts 6)] using
          (show edge 6 7 + (counts 6 * counts 7 - counts 6 -
            min (counts 6) ((counts 7).choose 2)) ≤ counts 6 * counts 7 by omega)
      · simpa only [add, ite_eq_right l, ite_eq_right h, add_zero] using general i j
  have hBoth : (∑ i, ∑ j, (edge i j + add i j)) ≤
      ∑ i : Fin 8, ∑ j : Fin 8, if i < j then counts i * counts j else 0 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
  have addTotal : (∑ i, ∑ j, add i j) = lo + hi := by
    simp only [add, eight_sum]
    norm_num [Fin.ext_iff]
  simp_rw [Finset.sum_add_distrib] at hBoth
  rw [addTotal] at hBoth
  have hD := chooseTwo_sum_eight counts
  have boundLo := forbidden_pair_boundary_incomparable_lower_bound (counts 0) (counts 1)
  have boundHi := forbidden_pair_boundary_incomparable_lower_bound (counts 7) (counts 6)
  change 3 * (counts 0 + counts 1) ≤ (counts 0).choose 2 + (counts 1).choose 2 + lo + 9 at boundLo
  change 3 * (counts 7 + counts 6) ≤ (counts 7).choose 2 + (counts 6).choose 2 + hi + 9 at boundHi
  have hMiddle (i : Fin 8) := three_mul_le_choose_two_add_six (counts i)
  have hCount : (∑ i, ∑ j, edge i j) + 3 * (∑ i, counts i) ≤ (∑ i, counts i).choose 2 + 42 := by
    have hLoss : 3 * (∑ i, counts i) ≤ (∑ i, (counts i).choose 2) + lo + hi + 42 := by
      simp only [eight_sum]
      have h2 := hMiddle 2
      have h3 := hMiddle 3
      have h4 := hMiddle 4
      have h5 := hMiddle 5
      omega
    omega
  generalize heq : (∑ i, counts i) = n at hCount hs
  interval_cases n <;> norm_num [Nat.choose] at hCount <;> omega


/-- In a family of singletons and a family of two-element sets, the strict
incidences have at most one record per larger set plus one extra for every
distinct pair of available singletons. -/
theorem singleton_doubleton_incidence_card_bound
    {I A B : Type*} [DecidableEq I] [Finite A] [Finite B]
    (small : A ↪ Finset I) (large : B ↪ Finset I)
    (hs : ∀ a, (small a).card = 1) (hl : ∀ b, (large b).card = 2) :
    Nat.card {p : A × B // small p.1 ⊆ large p.2} ≤
      Nat.card B + min (Nat.card B) ((Nat.card A).choose 2) := by
  classical
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  let neighbors (b : B) : Finset A := Finset.univ.filter fun a => small a ⊆ large b
  have singleton (a : A) := Finset.card_eq_one.mp (hs a)
  let element (a : A) : I := (singleton a).choose
  have elementEq (a : A) : small a = {element a} := (singleton a).choose_spec
  have elementInj : Function.Injective element := by
    intro a c he
    exact small.injective ((elementEq a).trans (he ▸ (elementEq c).symm))
  have atMostTwo (b : B) : (neighbors b).card ≤ 2 := by
    let point (a : ↥(neighbors b)) : ↥(large b) :=
      ⟨element a.val,
        (Finset.mem_filter.mp a.prop).2 (by rw [elementEq]; simp)⟩
    have pointInj : Function.Injective point := by
      intro a c h
      exact Subtype.ext (elementInj (congrArg (fun p : ↥(large b) => p.val) h))
    have hcap := Fintype.card_le_of_injective point pointInj
    rw [Fintype.card_coe, Fintype.card_coe, hl] at hcap
    exact hcap
  let twins := Finset.univ.filter fun b : B => (neighbors b).card = 2
  let baskets := (Finset.univ : Finset A).powersetCard 2
  let basket (b : ↥twins) : ↥baskets :=
    ⟨neighbors b.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_filter.mp b.prop).2⟩⟩
  have basketInj : Function.Injective basket := by
    intro b c h
    have eq := congrArg (fun p : ↥baskets => p.val) h
    change neighbors b.val = neighbors c.val at eq
    obtain ⟨a, d, had, hpair⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp b.prop).2
    have ma : a ∈ neighbors b.val := hpair.symm ▸ (by simp : a ∈ ({a, d} : Finset A))
    have md : d ∈ neighbors b.val := hpair.symm ▸ (by simp : d ∈ ({a, d} : Finset A))
    have has (v : B) (ha : a ∈ neighbors v) (hd : d ∈ neighbors v) :
        ({element a, element d} : Finset I) = large v := by
      have ha' : element a ∈ large v := (Finset.mem_filter.mp ha).2 (by rw [elementEq]; simp)
      have hd' : element d ∈ large v := (Finset.mem_filter.mp hd).2 (by rw [elementEq]; simp)
      have hsub : ({element a, element d} : Finset I) ⊆ large v := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim (fun he => he.symm ▸ ha') (fun he => he.symm ▸ hd')
      have hcard : ({element a, element d} : Finset I).card = 2 :=
        Finset.card_eq_two.mpr ⟨_, _, fun he => had (elementInj he), rfl⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hl, hcard])
    exact Subtype.ext (large.injective
      ((has b.val ma md).symm.trans (has c.val (eq ▸ ma) (eq ▸ md))))
  have hTwins := Fintype.card_le_of_injective basket basketInj
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ] at hTwins
  have hAll : twins.card ≤ Fintype.card B := by simpa using Finset.card_le_card (Finset.subset_univ twins)
  let code (p : {e : A × B // small e.1 ⊆ large e.2}) : Σ b : B, ↥(neighbors b) :=
    ⟨p.val.2, ⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.prop⟩⟩⟩
  have codeInj : Function.Injective code := by
    intro p r h
    exact Subtype.ext (congrArg (fun z : Σ b : B, ↥(neighbors b) => (z.2.val,z.1)) h)
  have hCap := Nat.card_le_card_of_injective code codeInj
  rw [Nat.card_eq_fintype_card (α := (Σ b : B, ↥(neighbors b))), Fintype.card_sigma] at hCap
  simp only [Fintype.card_coe] at hCap
  have hSum : (∑ b : B, (neighbors b).card) ≤ Fintype.card B + twins.card := by
    calc
      _ ≤ ∑ b : B, (1 + if b ∈ twins then (1 : ℕ) else 0) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases hb : b ∈ twins
        · rw [ite_eq_left hb]
          exact atMostTwo b
        · rw [ite_eq_right hb, add_zero]
          have hn : (neighbors b).card ≠ 2 := by simpa [twins] using hb
          have := atMostTwo b
          omega
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
          show (Finset.univ.filter fun b => b ∈ twins) = twins by simp]
        simp
  rw [Nat.card_eq_fintype_card (α := A), Nat.card_eq_fintype_card (α := B)]
  exact hCap.trans (hSum.trans (Nat.add_le_add_left (le_min hAll hTwins) _))



set_option maxHeartbeats 900000 in
/-- A family of at most 23 proper nonempty subsets of nine inputs has at
most 226 strict comparable pairs. The bound uses the actual subset lattice
incidences at both outer ranks. -/
theorem proper_nine_subset_strict_pairs_le_two_hundred_twenty_six
    (family : Set (Finset (Fin 9))) (hproper : ∀ s ∈ family, s.Nonempty ∧ s ≠ Finset.univ)
    (hsize : Nat.card family ≤ 23) :
    Nat.card (StrictComparablePairs family) ≤ 226 := by
  classical
  let rank (s : family) : Fin 8 := ⟨s.val.card - 1, by
    have hne := Finset.card_pos.mpr (hproper s.val s.prop).1
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ s.val, (hproper s.val s.prop).2⟩)
    simp at hlt
    omega⟩
  let Layer (i : Fin 8) := {s : family // rank s = i}
  let Cell (i j : Fin 8) := {p : Layer i × Layer j // p.1.val < p.2.val}
  let count (i : Fin 8) := Nat.card (Layer i)
  let edge (i j : Fin 8) := Nat.card (Cell i j)
  let : ∀ i : Fin 8, Fintype (Layer i) := fun _ => Fintype.ofFinite _
  let : ∀ i j : Fin 8, Fintype (Cell i j) := fun _ _ => Fintype.ofFinite _
  let byRank : family ≃ Σ i, Layer i :=
    { toFun := fun s => ⟨rank s,⟨s,rfl⟩⟩
      invFun := fun s => s.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i,s,hs⟩
        subst i
        rfl }
  have hsum : (∑ i, count i) = Nat.card family := by
    have h := (Nat.card_congr byRank).symm
    rw [Nat.card_eq_fintype_card (α := (Σ i, Layer i)), Fintype.card_sigma] at h
    simpa only [count, Nat.card_eq_fintype_card] using h
  have rankLt {a b : family} (h : a < b) : rank a < rank b := by
    have ha := Finset.card_pos.mpr (hproper a.val a.prop).1
    have hab := Finset.card_lt_card (show a.val ⊂ b.val from h)
    change a.val.card - 1 < b.val.card - 1
    omega
  have general (i j : Fin 8) : edge i j ≤ if i < j then count i * count j else 0 := by
    by_cases h : i < j
    · rw [ite_eq_left h]
      have sub := Nat.card_le_card_of_injective (Subtype.val : Cell i j → Layer i × Layer j)
        Subtype.val_injective
      rw [Nat.card_prod] at sub
      exact sub
    · have : IsEmpty (Cell i j) := ⟨fun p => by
        have ht := rankLt p.prop
        rw [p.val.1.prop, p.val.2.prop] at ht
        exact h ht⟩
      rw [ite_eq_right h]
      change Nat.card (Cell i j) ≤ 0
      exact (Nat.card_eq_zero.mpr (Or.inl this)).le
  let same (i : Fin 8) : Layer i ↪ Finset (Fin 9) :=
    ⟨fun s => s.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  have layerSize (i : Fin 8) (s : Layer i) : (same i s).card = i.val + 1 := by
    have hs := congrArg (fun r : Fin 8 => r.val) s.prop
    have hp := Finset.card_pos.mpr (hproper s.val.val s.val.prop).1
    change s.val.val.card - 1 = i.val at hs
    change s.val.val.card = i.val + 1
    omega
  have low : edge 0 1 ≤ count 1 + min (count 1) ((count 0).choose 2) := by
    let toInc (p : Cell 0 1) : {q : Layer 0 × Layer 1 // same 0 q.1 ⊆ same 1 q.2} :=
      ⟨p.val, le_of_lt p.prop⟩
    have toIncInj : Function.Injective toInc := by
      intro p q h
      exact Subtype.ext (congrArg (fun y : {r : Layer 0 × Layer 1 // same 0 r.1 ⊆ same 1 r.2} => y.val) h)
    exact (Nat.card_le_card_of_injective toInc toIncInj).trans
      (singleton_doubleton_incidence_card_bound (same 0) (same 1) (layerSize 0) (layerSize 1))
  let dual (i : Fin 8) : Layer i ↪ Finset (Fin 9) :=
    ⟨fun s => (same i s)ᶜ, fun _ _ h => (same i).injective (compl_injective h)⟩
  have dualSize (i : Fin 8) (s : Layer i) : (dual i s).card = 9 - (i.val + 1) := by
    change ((same i s)ᶜ).card = _
    rw [Finset.card_compl, Fintype.card_fin, layerSize]
  have high : edge 6 7 ≤ count 6 + min (count 6) ((count 7).choose 2) := by
    let toInc (p : Cell 6 7) : {q : Layer 7 × Layer 6 // dual 7 q.1 ⊆ dual 6 q.2} :=
      ⟨(p.val.2,p.val.1),Finset.compl_subset_compl.mpr (le_of_lt p.prop)⟩
    have toIncInj : Function.Injective toInc := by
      intro p q h
      exact Subtype.ext (congrArg (fun y : {r : Layer 7 × Layer 6 // dual 7 r.1 ⊆ dual 6 r.2} =>
        (y.val.2,y.val.1)) h)
    exact (Nat.card_le_card_of_injective toInc toIncInj).trans
      (singleton_doubleton_incidence_card_bound (dual 7) (dual 6) (dualSize 7) (dualSize 6))
  let code (p : StrictComparablePairs family) : Σ i : Fin 8, Σ j : Fin 8, Cell i j :=
    ⟨rank p.val.1,rank p.val.2,⟨(⟨p.val.1,rfl⟩,⟨p.val.2,rfl⟩),p.prop⟩⟩
  have codeInj : Function.Injective code := by
    intro p q h
    exact Subtype.ext (congrArg (fun x : Σ i : Fin 8, Σ j : Fin 8, Cell i j =>
      (x.2.2.val.1.val,x.2.2.val.2.val)) h)
  have hcap := Nat.card_le_card_of_injective code codeInj
  rw [Nat.card_eq_fintype_card (α := (Σ i : Fin 8, Σ j : Fin 8, Cell i j)), Fintype.card_sigma] at hcap
  simp_rw [Fintype.card_sigma] at hcap
  have hcap' : Nat.card (StrictComparablePairs family) ≤ ∑ i, ∑ j, edge i j := by
    simpa only [edge, Nat.card_eq_fintype_card] using hcap
  exact hcap'.trans (eight_rank_strict_pair_capacity count edge (hsum.trans_le hsize) general low high)
end Fugue
