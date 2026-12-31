import Fugue.Theorem.HistoricalBinaryFiber
import Fugue.Theorem.HistoricalTransformationCorner

namespace Fugue

/-- The other absorption direction for a finite corner, obtained by applying
the image-side lifting theorem in the opposite monoids. -/
theorem finite_idempotent_corner_lift_right_absorbed
    {S M : Type*} [Monoid S] [Monoid M] [Finite S]
    (π : S →* M) (hπ : Function.Surjective π)
    (p a : S) (hp : p * p = p) (ha : a * a = a) (hap : a * p = a)
    (e : M) (he : e * e = e) (hea : e * π a = e) (hpe : π p * e = e) :
    ∃ z : S, π z = e ∧ z * z = z ∧ p * z = z ∧ z * p = z ∧ z * a = z := by
  let : Finite Sᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
  have hsurj : Function.Surjective π.op := by
    intro m
    obtain ⟨x, hx⟩ := hπ m.unop
    exact ⟨MulOpposite.op x, congrArg MulOpposite.op hx⟩
  obtain ⟨z, hz, hzz, hpz, hzp, haz⟩ := finite_idempotent_corner_lift_left_absorbed
    π.op hsurj (MulOpposite.op p) (MulOpposite.op a) (congrArg MulOpposite.op hp)
    (congrArg MulOpposite.op ha) (congrArg MulOpposite.op hap) (MulOpposite.op e)
    (congrArg MulOpposite.op he) (congrArg MulOpposite.op hea) (congrArg MulOpposite.op hpe)
  exact ⟨z.unop, congrArg MulOpposite.unop hz, congrArg MulOpposite.unop hzz,
    congrArg MulOpposite.unop hzp, congrArg MulOpposite.unop hpz, congrArg MulOpposite.unop haz⟩

/-- A right-absorbed lift with at least the original rank has the same kernel. -/
theorem kernel_eq_of_right_absorb_and_rank
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (a z : Module.End K V) (absorb : z * a = z)
    (rank : Module.finrank K a.range ≤ Module.finrank K z.range) :
    z.ker = a.ker := by
  have hle : a.ker ≤ z.ker := by
    intro x hx
    have he : z (a x) = z x := congrArg (fun f : Module.End K V => f x) absorb
    rw [LinearMap.mem_ker.mp hx, map_zero] at he
    exact LinearMap.mem_ker.mpr he.symm
  have ha := a.finrank_range_add_finrank_ker
  have hz := z.finrank_range_add_finrank_ker
  have hk : Module.finrank K z.ker ≤ Module.finrank K a.ker := by omega
  exact (Submodule.eq_of_le_of_finrank_le hle hk).symm

/-- Choosing a reverse semantic operation can preserve the actual kernel
when the semantic rank floor matches the initial projection. -/
theorem finite_linear_corner_same_kernel_lift
    {K V M : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Monoid M] (S : Submonoid (Module.End K V)) [Finite S]
    (π : S →* M) (generates : Function.Surjective π)
    (p a : S) (hp : p * p = p) (ha : a * a = a) (hap : a * p = a)
    (e : M) (he : e * e = e) (hea : e * π a = e) (hpe : π p * e = e)
    (rank : ∀ z : S, π z = e → Module.finrank K a.val.range ≤ Module.finrank K z.val.range) :
    ∃ z : S, π z = e ∧ z * z = z ∧ p * z = z ∧ z * p = z ∧ z.val.ker = a.val.ker := by
  obtain ⟨z, hz, hzz, hpz, hzp, hza⟩ :=
    finite_idempotent_corner_lift_right_absorbed π generates p a hp ha hap e he hea hpe
  exact ⟨z, hz, hzz, hpz, hzp, kernel_eq_of_right_absorb_and_rank _ _
    (congrArg Subtype.val hza) (rank z hz)⟩

/-- A return word of full retained rank provides a genuine inverse word for
the transfer on the retained image. -/
theorem finite_linear_transfer_inverse_word
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Finite V] (S : Submonoid (Module.End K V)) (a transfer comeBack : S)
    (ha : a * a = a) (hleft : a * comeBack = comeBack)
    (rank : Module.finrank K a.val.range ≤
      Module.finrank K (comeBack * transfer * a).val.range) :
    ∃ inverse : S, a * inverse = inverse ∧ inverse * transfer * a = a := by
  let loop := comeBack * transfer * a
  have hloopA : a * loop = loop := by
    change a * (comeBack * transfer * a) = comeBack * transfer * a
    rw [← mul_assoc, ← mul_assoc, hleft]
  have hloopRight : loop * a = loop := by
    change (comeBack * transfer * a) * a = comeBack * transfer * a
    rw [mul_assoc, ha]
  have hle : loop.val.range ≤ a.val.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨loop.val x, congrArg (fun q : S => q.val x) hloopA⟩
  have him := Submodule.eq_of_le_of_finrank_le hle rank
  obtain ⟨m, hm, hpow⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb
    a.val loop.val him (congrArg Subtype.val hloopRight)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hpower : ∀ n : ℕ, a * (loop ^ n * comeBack) = loop ^ n * comeBack := by
    intro n
    cases n with
    | zero => simpa only [pow_zero, one_mul] using hleft
    | succ n =>
      rw [pow_succ', ← mul_assoc, ← mul_assoc, hloopA]
  refine ⟨loop ^ k * comeBack, hpower k, ?_⟩
  have hs : loop ^ (k + 1) = a := Subtype.ext hpow
  simpa only [loop, pow_succ, mul_assoc] using hs

/-- The actual inverse word can transport the second endpoint into the first
image without changing the common record. -/
theorem inverse_word_preserves_paired_record
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (a b inverse : Module.End K V)
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (rank : Module.finrank K a.range = Module.finrank K b.range)
    (hInverse : inverse * b * a = a) (x : V) :
    (a.ker ⊔ b.ker).mkQ (a x) = (a.ker ⊔ b.ker).mkQ (inverse (b x)) := by
  let T : a.range →ₗ[K] b.range :=
    (b.domRestrict a.range).codRestrict b.range (fun u => LinearMap.mem_range_self b u.val)
  have hleft (u : a.range) : inverse (b u.val) = u.val := by
    obtain ⟨v, hv⟩ := u.prop
    rw [← hv]
    exact congrArg (fun f : Module.End K V => f v) hInverse
  have hinj : Function.Injective T := by
    intro y z h
    have he : b y.val = b z.val := congrArg (fun w : b.range => w.val) h
    apply Subtype.ext
    rw [← hleft y, ← hleft z, he]
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp hinj
  obtain ⟨u, hu⟩ := hsurj ⟨b x, LinearMap.mem_range_self b x⟩
  have hbu : b u.val = b x := congrArg (fun w : b.range => w.val) hu
  have hright : inverse (b x) = u.val := by rw [← hbu, hleft]
  rw [hright, idempotent_preserves_kernel_quotient a ha _ le_sup_left,
    ← idempotent_preserves_kernel_quotient b hb _ le_sup_right u.val, hbu,
    idempotent_preserves_kernel_quotient b hb _ le_sup_right]

/-- Merge a selected label inside the three-label prefix. -/
def ternaryErasure (source target : Fin 9) : Function.End (Fin 9) := fun i =>
  let j := prefixRetraction (by decide) 3 i
  if j = source then target else j

/-- Send 0 to 2, 2 to 1, and 1 to 0 inside the ternary prefix. -/
def inverseTernaryCycle : Function.End (Fin 9) := fun i =>
  let j := prefixRetraction (by decide) 3 i
  if j = 0 then 2 else if j = 1 then 0 else 1

section ActualNine
local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
  (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "π" => S.transitionMeaning (fun _ _ h => h)

/-- The two-label floor suffices to construct both constant operations in
the actual binary image, with the common kernel quotient unchanged. -/
theorem stream_pair_constant_words
    (generates : Function.Surjective interpret) (p a b : S.transitionMonoid)
    (hp : π p = prefixRetraction (by decide) 3)
    (ha : π a = ternaryErasure 2 1) (hb : π b = ternaryErasure 0 2)
    (hpp : p * p = p) (haa : a * a = a) (hbb : b * b = b)
    (hap : a * p = a) (hbp : b * p = b)
    (rankA : Module.finrank Z5 a.val.range = 5) (rankB : Module.finrank Z5 b.val.range = 5)
    (twoLabelFloor : ∀ t : S.transitionMonoid, ∀ x y : Fin 9,
      π t x ≠ π t y → 5 ≤ Module.finrank Z5 t.val.range) :
    ∃ empty full : S.transitionMonoid,
      π empty = transformationConstant 1 ∧ π full = transformationConstant 0 ∧
      a * empty = empty ∧ a * full = full ∧
      (∀ x, (a.val.ker ⊔ b.val.ker).mkQ (empty.val x) = (a.val.ker ⊔ b.val.ker).mkQ x) ∧
      (∀ x, (a.val.ker ⊔ b.val.ker).mkQ (full.val x) = (a.val.ker ⊔ b.val.ker).mkQ x) := by
  let : Finite (Module.End Z5 (Fin D → Z5)) :=
    Finite.of_injective (fun T : Module.End Z5 (Fin D → Z5) =>
      (T : (Fin D → Z5) → (Fin D → Z5))) DFunLike.coe_injective
  let aBack := ternaryErasure 1 2
  let bBack := ternaryErasure 2 0
  have fixA : aBack * π a = aBack := by rw [ha]; funext i; fin_cases i <;> decide
  have fixB : bBack * π b = bBack := by rw [hb]; funext i; fin_cases i <;> decide
  have keepA : π p * aBack = aBack := by rw [hp]; funext i; fin_cases i <;> decide
  have keepB : π p * bBack = bBack := by rw [hp]; funext i; fin_cases i <;> decide
  have rankABack (t : S.transitionMonoid) (ht : π t = aBack) :
      Module.finrank Z5 a.val.range ≤ Module.finrank Z5 t.val.range := by
    rw [rankA]
    apply twoLabelFloor t 0 1
    rw [ht]
    decide
  have rankBBack (t : S.transitionMonoid) (ht : π t = bBack) :
      Module.finrank Z5 b.val.range ≤ Module.finrank Z5 t.val.range := by
    rw [rankB]
    apply twoLabelFloor t 0 1
    rw [ht]
    decide
  obtain ⟨ar, har, harr, _, _, harKer⟩ := finite_linear_corner_same_kernel_lift
    (MonoidHom.mrange (FreeMonoid.lift S.step)) π
    (S.transitionMeaning_surjective generates (fun _ _ h => h)) p a hpp haa hap
    aBack (by funext i; fin_cases i <;> decide) fixA keepA rankABack
  obtain ⟨br, hbr, hbrr, _, _, hbrKer⟩ := finite_linear_corner_same_kernel_lift
    (MonoidHom.mrange (FreeMonoid.lift S.step)) π
    (S.transitionMeaning_surjective generates (fun _ _ h => h)) p b hpp hbb hbp
    bBack (by funext i; fin_cases i <;> decide) fixB keepB rankBBack
  let J := a.val.ker ⊔ b.val.ker
  have hqa := idempotent_preserves_kernel_quotient a.val (congrArg Subtype.val haa)
    J (show a.val.ker ≤ J from le_sup_left)
  have hqb := idempotent_preserves_kernel_quotient b.val (congrArg Subtype.val hbb)
    J (show b.val.ker ≤ J from le_sup_right)
  have hqar := idempotent_preserves_kernel_quotient ar.val (congrArg Subtype.val harr)
    J (show ar.val.ker ≤ J from harKer ▸ le_sup_left)
  have hqbr := idempotent_preserves_kernel_quotient br.val (congrArg Subtype.val hbrr)
    J (show br.val.ker ≤ J from hbrKer ▸ le_sup_right)
  refine ⟨a * b * a, a * br * ar * a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_mul, ha, hb]
    funext i
    fin_cases i <;> decide
  · simp only [map_mul, ha, har, hbr]
    funext i
    fin_cases i <;> decide
  · simp only [← mul_assoc, haa]
  · simp only [← mul_assoc, haa]
  · intro x
    change J.mkQ (a.val (b.val (a.val x))) = J.mkQ x
    rw [hqa, hqb, hqa]
  · intro x
    change J.mkQ (a.val (br.val (ar.val (a.val x)))) = J.mkQ x
    rw [hqa, hqbr, hqar, hqa]

/-- The cyclic return path produces the inverse of the transfer as an actual
word. The second endpoint is then the reverse erasure on semantic labels,
lands in the first image, and agrees in the common quotient with the first
endpoint. -/
theorem stream_paired_endpoint_word
    (generates : Function.Surjective interpret) (a b : S.transitionMonoid)
    (ha : π a = ternaryErasure 2 1) (hb : π b = ternaryErasure 0 2)
    (haa : a * a = a) (hbb : b * b = b)
    (rankA : Module.finrank Z5 a.val.range = 5) (rankB : Module.finrank Z5 b.val.range = 5)
    (twoLabelFloor : ∀ t : S.transitionMonoid, ∀ x y : Fin 9,
      π t x ≠ π t y → 5 ≤ Module.finrank Z5 t.val.range) :
    ∃ right : S.transitionMonoid,
      π right = ternaryErasure 2 0 ∧ a * right = right ∧
      (∀ x, (a.val.ker ⊔ b.val.ker).mkQ (a.val x) =
        (a.val.ker ⊔ b.val.ker).mkQ (right.val x)) := by
  obtain ⟨c, hc⟩ := S.transitionMeaning_surjective generates (fun _ _ h => h) (ternaryErasure 1 0)
  have hc' : π c = ternaryErasure 1 0 := hc
  have rankLoop : Module.finrank Z5 a.val.range ≤ Module.finrank Z5 ((a * c) * b * a).val.range := by
    rw [rankA]
    apply twoLabelFloor _ 0 1
    simp only [map_mul, ha, hb, hc']
    decide
  obtain ⟨inverse, hi, hiLeft⟩ := finite_linear_transfer_inverse_word
    (MonoidHom.mrange (FreeMonoid.lift S.step)) a b (a * c) haa
    (by rw [← mul_assoc, haa]) rankLoop
  have hsemi : π inverse * π b * π a = π a := by
    rw [← map_mul, ← map_mul, hiLeft]
  have hzero : π inverse 2 = 0 := by
    have h := congrFun hsemi (0 : Fin 9)
    rw [ha, hb] at h
    exact h
  have hone : π inverse 1 = 1 := by
    have h := congrFun hsemi (1 : Fin 9)
    rw [ha, hb] at h
    exact h
  refine ⟨inverse * b, ?_, ?_, ?_⟩
  · rw [map_mul, hb]
    funext i
    change π inverse (ternaryErasure 0 2 i) = ternaryErasure 2 0 i
    fin_cases i <;> first | exact hzero | exact hone
  · rw [← mul_assoc, hi]
  · intro x
    exact inverse_word_preserves_paired_record a.val b.val inverse.val
      (congrArg Subtype.val haa) (congrArg Subtype.val hbb) (rankA.trans rankB.symm)
      (congrArg Subtype.val hiLeft) x

/-- Joint evaluation of the two real binary projections is injective on the
seven-dimensional ternary image. Their absolute kernels consequently
intersect exactly in the kernel discarded by the ternary projection. -/
theorem stream_pair_kernel_inter_eq_ternary_kernel
    (generates : Function.Surjective interpret) (p a b : S.transitionMonoid)
    (hp : π p = prefixRetraction (by decide) 3)
    (ha : π a = ternaryErasure 2 1) (hb : π b = ternaryErasure 0 2)
    (hap : a * p = a) (hbp : b * p = b)
    (rankP : Module.finrank Z5 p.val.range = 7) :
    a.val.ker ⊓ b.val.ker = p.val.ker := by
  classical
  let V := Fin D → Z5
  let W := p.val.range
  let joint : W →ₗ[Z5] V × V := (a.val.prod b.val).domRestrict W
  let label : Fin 3 → Fin 9 := fun i => i.castLE (by decide)
  let semantics (f : Fin 9 → Fin 3) : Function.End (Fin 9) := fun i => label (f i)
  have fixes (i : Fin 3) : π p (label i) = label i := by
    rw [hp]
    fin_cases i <;> rfl
  have source (f : Fin 9 → Fin 3) :
      ∃ x : S.reachableIn W, S.reachedMeaning Function.injective_id x = semantics f := by
    apply S.exists_reachableIn_range_with_meaning Function.injective_id generates
    funext i
    exact fixes (f i)
  let state (f : Fin 9 → Fin 3) := (source f).choose
  let code (f : Fin 9 → Fin 3) : joint.range :=
    ⟨joint (state f).val, LinearMap.mem_range_self joint _⟩
  have separates : ∀ i j : Fin 3,
      ternaryErasure 2 1 (label i) = ternaryErasure 2 1 (label j) →
      ternaryErasure 0 2 (label i) = ternaryErasure 0 2 (label j) → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have semFromComponent (t : S.transitionMonoid) (f g : Fin 9 → Fin 3)
      (he : t.val (state f).val.val = t.val (state g).val.val) :
      π t * semantics f = π t * semantics g := by
    let sf := (state f).prop.choose
    let sg := (state g).prop.choose
    have hsf : π sf = semantics f := (source f).choose_spec
    have hsg : π sg = semantics g := (source g).choose_spec
    have hstate : (t * sf).val S.initial = (t * sg).val S.initial := by
      change t.val (sf.val S.initial) = t.val (sg.val S.initial)
      rw [(state f).prop.choose_spec, (state g).prop.choose_spec]
      exact he
    have hsem := S.transitionMeaning_eq_of_state_eq (fun _ _ h => h) hstate
    rw [map_mul, map_mul, hsf, hsg] at hsem
    exact hsem
  have hcode : Function.Injective code := by
    intro f g he
    have hleft : a.val (state f).val.val = a.val (state g).val.val :=
      congrArg (fun x : joint.range => x.val.1) he
    have hright : b.val (state f).val.val = b.val (state g).val.val :=
      congrArg (fun x : joint.range => x.val.2) he
    have hl := semFromComponent a f g hleft
    have hr := semFromComponent b f g hright
    rw [ha] at hl
    rw [hb] at hr
    funext i
    exact separates (f i) (g i) (congrFun hl i) (congrFun hr i)
  have hcard := Nat.card_le_card_of_injective code hcode
  have hsource : Nat.card (Fin 9 → Fin 3) = 19683 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    decide
  let : Fintype joint.range := Fintype.ofFinite _
  have htarget : Nat.card joint.range = 5 ^ Module.finrank Z5 joint.range := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Z5), ZMod.card]
  rw [hsource, htarget] at hcard
  have hlarge : 7 ≤ Module.finrank Z5 joint.range := by
    by_contra hn
    have hsmall : Module.finrank Z5 joint.range ≤ 6 := by omega
    have hpow := Nat.pow_le_pow_right (show 0 < 5 by decide) hsmall
    have : 5 ^ 6 = 15625 := by decide
    omega
  have hrank : Module.finrank Z5 W = Module.finrank Z5 joint.range := by
    have heq := joint.finrank_range_add_finrank_ker
    change Module.finrank Z5 W = 7 at rankP
    omega
  have hinj : Function.Injective joint := by
    have hsurj : Function.Surjective joint.rangeRestrict := fun y => by
      obtain ⟨x, hx⟩ := y.prop
      exact ⟨x, Subtype.ext hx⟩
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
    intro x y he
    exact hi (Subtype.ext he)
  have evalA (x : V) : a.val (p.val x) = a.val x := congrArg (fun t : S.transitionMonoid => t.val x) hap
  have evalB (x : V) : b.val (p.val x) = b.val x := congrArg (fun t : S.transitionMonoid => t.val x) hbp
  ext x
  constructor
  · intro hx
    have ha0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).1
    have hb0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2
    let xx : W := ⟨p.val x, LinearMap.mem_range_self p.val x⟩
    have he : joint xx = joint 0 := by
      change (a.val (p.val x), b.val (p.val x)) = (a.val 0, b.val 0)
      rw [evalA, evalB, ha0, hb0, map_zero, map_zero]
    exact LinearMap.mem_ker.mpr (congrArg (fun u : W => u.val) (hinj he))
  · intro hx
    have hzero := LinearMap.mem_ker.mp hx
    apply Submodule.mem_inf.mpr
    constructor
    · exact LinearMap.mem_ker.mpr ((evalA x).symm.trans (by rw [hzero, map_zero]))
    · exact LinearMap.mem_ker.mpr ((evalB x).symm.trans (by rw [hzero, map_zero]))

/-- The quotient of the absolute ambient space has dimension three, because
the intersection of the two absolute kernels discards precisely the ternary
projection's kernel. -/
theorem finrank_pair_kernel_quotient_of_relative_ranks
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p a b : Module.End K V) (rankP : Module.finrank K p.range = 7)
    (rankA : Module.finrank K a.range = 5) (rankB : Module.finrank K b.range = 5)
    (hinter : a.ker ⊓ b.ker = p.ker) :
    Module.finrank K (V ⧸ (a.ker ⊔ b.ker)) = 3 := by
  have hp := p.finrank_range_add_finrank_ker
  have ha := a.finrank_range_add_finrank_ker
  have hb := b.finrank_range_add_finrank_ker
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.ker b.ker
  rw [hinter] at hsum
  have hq := (a.ker ⊔ b.ker).finrank_quotient_add_finrank
  omega

/-- A semantic inverse cycle gives the two-label exchange square. Once its
action on the common quotient is shown to descend, the actual word calculus
and fiber capacity force that descendant to be the identity. -/
theorem stream_pair_action_identity_from_erasures
    (generates : Function.Surjective interpret) (p a b cycleInv : S.transitionMonoid)
    (hp : π p = prefixRetraction (by decide) 3)
    (ha : π a = ternaryErasure 2 1) (hb : π b = ternaryErasure 0 2)
    (hcycle : π cycleInv = inverseTernaryCycle)
    (hpp : p * p = p) (haa : a * a = a) (hbb : b * b = b)
    (hap : a * p = a) (hbp : b * p = b)
    (rankP : Module.finrank Z5 p.val.range = 7)
    (rankA : Module.finrank Z5 a.val.range = 5) (rankB : Module.finrank Z5 b.val.range = 5)
    (twoLabelFloor : ∀ t : S.transitionMonoid, ∀ x y : Fin 9,
      π t x ≠ π t y → 5 ≤ Module.finrank Z5 t.val.range)
    (move : ((Fin D → Z5) ⧸ (a.val.ker ⊔ b.val.ker)) ≃ₗ[Z5]
      ((Fin D → Z5) ⧸ (a.val.ker ⊔ b.val.ker)))
    (descends : ∀ x : a.val.range,
      (a.val.ker ⊔ b.val.ker).mkQ (((a * cycleInv * a) ^ 2).val x.val) =
        move ((a.val.ker ⊔ b.val.ker).mkQ x.val)) :
    move = LinearEquiv.refl Z5 _ := by
  let V := Fin D → Z5
  let U := a.val.range
  let J := a.val.ker ⊔ b.val.ker
  let : Finite (V ⧸ J) := Finite.of_surjective J.mkQ J.mkQ_surjective
  have rankQ := finrank_pair_kernel_quotient_of_relative_ranks p.val a.val b.val rankP rankA rankB
    (stream_pair_kernel_inter_eq_ternary_kernel S generates p a b hp ha hb hap hbp rankP)
  obtain ⟨empty, full, hempty, hfull, heLeft, hfLeft, heQ, hfQ⟩ :=
    stream_pair_constant_words S generates p a b hp ha hb hpp haa hbb hap hbp rankA rankB twoLabelFloor
  obtain ⟨right, hright, hrLeft, hrQ⟩ :=
    stream_paired_endpoint_word S generates a b ha hb haa hbb rankA rankB twoLabelFloor
  let record := linearPairRecord a.val b.val
  let square := (a * cycleInv * a) ^ 2
  have hsqLeft : a * square = square := by
    simp only [square, pow_two, ← mul_assoc, haa]
  have hsqRight : square * a = square := by
    simp only [square, pow_two, mul_assoc, haa]
  have hsqSem : π square = π a := by
    simp only [square, map_pow, map_mul, ha, hcycle]
    funext i
    fin_cases i <;> decide
  have lands (t : S.transitionMonoid) (h : a * t = t) (x : V) : t.val x ∈ U :=
    ⟨t.val x, congrArg (fun r : S.transitionMonoid => r.val x) h⟩
  have hrangeLe : square.val.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact lands square hsqLeft x
  have hrank : Module.finrank Z5 U ≤ Module.finrank Z5 square.val.range := by
    rw [rankA]
    apply twoLabelFloor square 0 1
    rw [hsqSem, ha]
    decide
  have hrange := Submodule.eq_of_le_of_finrank_le hrangeLe hrank
  have hinj : Function.Injective (fun x : U => square.val x.val) := by
    let act (x : U) : U := ⟨square.val x.val, lands square hsqLeft x.val⟩
    have hsurj : Function.Surjective act := by
      intro y
      have hy : y.val ∈ square.val.range := (le_of_eq hrange.symm) y.prop
      obtain ⟨x, hx⟩ := hy
      refine ⟨⟨a.val x, LinearMap.mem_range_self a.val x⟩, Subtype.ext ?_⟩
      exact (congrArg (fun r : S.transitionMonoid => r.val x) hsqRight).trans hx
    intro y z he
    exact (Finite.injective_iff_surjective.mpr hsurj) (Subtype.ext he)
  have hOnImage (x : U) : a.val x.val = x.val := by
    obtain ⟨y, hy⟩ := x.prop
    rw [← hy]
    exact congrArg (fun r : S.transitionMonoid => r.val y) haa
  refine stream_pair_action_identity_from_operators S generates p a right empty full square U rankA
    record (linearPairRecord_surjective a.val b.val (congrArg Subtype.val haa)) rankQ move
    (fun x => LinearMap.mem_range_self a.val x.val) (fun x => lands right hrLeft x.val)
    (fun x => lands empty heLeft x.val) (fun x => lands full hfLeft x.val)
    (fun x => lands square hsqLeft x.val)
    ?project ?left ?right ?empty ?full ?squareMeaning hinj
    (fun x => heQ x.val) (fun x => hfQ x.val) descends (fun x => hrQ x.val)
  case project =>
    intro i
    change π p (i.castLE (by decide) : Fin 9) = (i.castLE (by decide) : Fin 9)
    rw [hp]
    fin_cases i <;> rfl
  case left =>
    intro i
    change π a (i.castLE (by decide) : Fin 9) = 0 ↔ i = 0
    rw [ha]
    fin_cases i <;> decide
  case right =>
    intro i
    change π right (i.castLE (by decide) : Fin 9) = 0 ↔ i ≠ 1
    rw [hright]
    fin_cases i <;> decide
  case empty =>
    rw [hempty]
    intro i
    change (1 : Fin 9) ≠ 0
    decide
  case full =>
    rw [hfull]
    intro i
    rfl
  case squareMeaning =>
    intro x
    change π square * S.reachedMeaning Function.injective_id x = _
    rw [hsqSem]
    have reachId : S.actOnReachable a (fun u : U => LinearMap.mem_range_self a.val u.val) x = x :=
      Subtype.ext (Subtype.ext (hOnImage x.val))
    exact (S.reachedMeaning_actOnReachable Function.injective_id a
      (fun u : U => LinearMap.mem_range_self a.val u.val) x).symm.trans
        (congrArg (S.reachedMeaning Function.injective_id) reachId)

end ActualNine

end Fugue
