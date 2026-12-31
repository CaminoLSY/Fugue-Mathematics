import Fugue.Theorem.FFMonomialHall
import Mathlib

namespace Fugue

variable {K : Type*} [Field K] [Fintype K]

omit [Field K] in
/-- **辅助：`gcd(a,m) = g` 且 `gcd(g,m/g) = 1` ⟹ `gcd(a, m/g) = 1`**。
`gcd(a, m/g)` 同时整除 `g` 与 `m/g`，故整除 `gcd(g,m/g) = 1`。 -/
theorem coprime_of_gcd_gcd_coprime {a g : ℕ}
    (hag : Nat.gcd a (Fintype.card K - 1) = g)
    (hcop : Nat.gcd g ((Fintype.card K - 1) / g) = 1) :
    Nat.gcd a ((Fintype.card K - 1) / g) = 1 := by
  have h1 : Nat.gcd a ((Fintype.card K - 1) / g) ∣ g := by
    have hd : Nat.gcd a ((Fintype.card K - 1) / g) ∣
        Fintype.card K - 1 :=
      (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd
        (hag ▸ Nat.gcd_dvd_right a (Fintype.card K - 1)))
    have hd2 : Nat.gcd a ((Fintype.card K - 1) / g) ∣
        Nat.gcd a (Fintype.card K - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
    rwa [hag] at hd2
  have h2 : Nat.gcd a ((Fintype.card K - 1) / g) ∣
      (Fintype.card K - 1) / g := Nat.gcd_dvd_right _ _
  have h3 := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  exact Nat.dvd_one.mp h3

/-- **Hall 因子幂等指数唯一**：`a² ≡ a`、`b² ≡ b`、
`gcd(a,m) = gcd(b,m) = g`（`gcd(g,m/g)=1`）⟹ `a ≡ b (mod m)`。
两者均 `≡ 0 (mod g)` 且 `≡ 1 (mod m/g)`，CRT 粘合。 -/
theorem idempotent_exponent_unique {a b g : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hag : Nat.gcd a (Fintype.card K - 1) = g)
    (hbg : Nat.gcd b (Fintype.card K - 1) = g)
    (ha2 : a * a ≡ a [MOD Fintype.card K - 1])
    (hb2 : b * b ≡ b [MOD Fintype.card K - 1])
    (hcop : Nat.gcd g ((Fintype.card K - 1) / g) = 1) :
    a ≡ b [MOD Fintype.card K - 1] := by
  classical
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  set m := Fintype.card K - 1 with hm
  set k := m / g with hk
  have hg_dvd : g ∣ m := hag ▸ Nat.gcd_dvd_right a m
  have hmk : g * k = m := Nat.mul_div_cancel' hg_dvd
  have hcop' : Nat.Coprime g k := hcop
  have hga : g ∣ a := hag ▸ Nat.gcd_dvd_left a m
  have hgb : g ∣ b := hbg ▸ Nat.gcd_dvd_left b m
  have hcop_a : Nat.gcd a k = 1 := coprime_of_gcd_gcd_coprime hag hcop
  have hcop_b : Nat.gcd b k = 1 := coprime_of_gcd_gcd_coprime hbg hcop
  -- `a ≡ 1 (mod k)`：`a² ≡ a` 下放 + `gcd(a,k) = 1` ⟹ `k | a−1`
  have ha1 : a ≡ 1 [MOD k] := by
    have hk_dvd : k ∣ m := by
      rw [hk]; exact Nat.div_dvd_of_dvd hg_dvd
    have h2 : a * a ≡ a [MOD k] := ha2.of_dvd hk_dvd
    have hd : k ∣ a * (a - 1) := by
      have hsub : a * a - a = a * (a - 1) := by
        rw [Nat.sub_one, Nat.mul_pred]
      rw [← hsub]
      exact (Nat.modEq_iff_dvd' (Nat.le_mul_self a)).mp h2.symm
    have hcop_ka : Nat.Coprime k a :=
      Nat.coprime_comm.mp (show Nat.Coprime a k from hcop_a)
    have hka : k ∣ a - 1 := hcop_ka.dvd_mul_left.mp hd
    exact ((Nat.modEq_iff_dvd' ha).mpr hka).symm
  have hb1 : b ≡ 1 [MOD k] := by
    have hk_dvd : k ∣ m := by
      rw [hk]; exact Nat.div_dvd_of_dvd hg_dvd
    have h2 : b * b ≡ b [MOD k] := hb2.of_dvd hk_dvd
    have hd : k ∣ b * (b - 1) := by
      have hsub : b * b - b = b * (b - 1) := by
        rw [Nat.sub_one, Nat.mul_pred]
      rw [← hsub]
      exact (Nat.modEq_iff_dvd' (Nat.le_mul_self b)).mp h2.symm
    have hcop_kb : Nat.Coprime k b :=
      Nat.coprime_comm.mp (show Nat.Coprime b k from hcop_b)
    have hkb : k ∣ b - 1 := hcop_kb.dvd_mul_left.mp hd
    exact ((Nat.modEq_iff_dvd' hb).mpr hkb).symm
  -- CRT 粘合：`a ≡ b` 在 `g` 与 `k` 两侧成立
  have h_ab_g : a ≡ b [MOD g] := by
    have h0a : a ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr hga
    have h0b : b ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr hgb
    exact h0a.trans h0b.symm
  have h_ab_k : a ≡ b [MOD k] := ha1.trans hb1.symm
  rw [← hmk]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop').mp ⟨h_ab_g, h_ab_k⟩

/-- **`a` 次幂核 `ker(pow a)` 的基数 = `gcd(a, m)`**：
`range(pow a) = zpowers(ζ^a)`，故 `ker.index = orderOf(ζ^a) = m/g`，
再由 `index_mul_card` 得 `|ker| = g`。 -/
theorem pow_ker_card_eq_gcd (a : ℕ) :
    Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).ker) =
      Nat.gcd a (Fintype.card K - 1) := by
  classical
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  set m := Fintype.card K - 1 with hm
  have hm0 : m ≠ 0 := by omega
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have horder : orderOf ζ = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units,
      Nat.card_eq_fintype_card]
  set g := Nat.gcd a m with hg
  set k := m / g with hk
  have hg_dvd : g ∣ m := Nat.gcd_dvd_right a m
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right a
    (Nat.pos_of_ne_zero hm0)
  have hmk : g * k = m := Nat.mul_div_cancel' hg_dvd
  have hk0 : k ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨hg0.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hg_dvd⟩
  -- `zpow` 交换引理：`(ζ^a)^j = (ζ^j)^a`
  have hswap : ∀ j : ℤ, (ζ ^ (a : ℤ)) ^ j = (ζ ^ j) ^ (a : ℤ) := by
    intro j
    rw [← zpow_mul, ← zpow_mul, mul_comm]
  -- `range(pow a) = zpowers (ζ^a)`
  have hrange : (powMonoidHom a : Kˣ →* Kˣ).range =
      Subgroup.zpowers (ζ ^ a) := by
    apply le_antisymm
    · intro u hu
      obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp hu
      rw [powMonoidHom_apply] at hv
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hζ v)
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨j, ?_⟩
      rw [← hv, ← hj, ← zpow_natCast ζ a, hswap j, zpow_natCast]
    · intro u hu
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hu
      rw [MonoidHom.mem_range]
      refine ⟨ζ ^ j, ?_⟩
      rw [powMonoidHom_apply, ← hj, ← zpow_natCast ζ a, hswap j,
        zpow_natCast]
  -- `ker.index = |range| = orderOf(ζ^a) = m/g = k`
  have hidx : ((powMonoidHom a : Kˣ →* Kˣ).ker).index = k := by
    rw [Subgroup.index_eq_card]
    have hQ : Nat.card (Kˣ ⧸ (powMonoidHom a : Kˣ →* Kˣ).ker) =
        Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).range) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    rw [hQ, hrange, Nat.card_zpowers, orderOf_pow, horder, Nat.gcd_comm,
      ← hg, ← hk]
  have hcard : k * Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).ker) = m := by
    have h := Subgroup.index_mul_card
      ((powMonoidHom a : Kˣ →* Kˣ).ker)
    rw [hidx, Nat.card_units] at h
    have hc : Nat.card K - 1 = m := by
      rw [Nat.card_eq_fintype_card, hm]
    rwa [hc] at h
  have hfin : Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).ker) = g := by
    have h1 : k * Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).ker) =
        k * g := by
      rw [hcard, ← hmk, mul_comm]
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hk0) h1
  exact hfin

omit [Field K] in
/-- **辅助：`a ≡ b (mod m)` ⟹ `gcd a m = gcd b m`**。 -/
theorem gcd_eq_of_modEq {a b : ℕ}
    (hab : a ≡ b [MOD Fintype.card K - 1]) :
    Nat.gcd a (Fintype.card K - 1) =
      Nat.gcd b (Fintype.card K - 1) := by
  apply Nat.dvd_antisymm
  · have ha0 : a ≡ 0 [MOD Nat.gcd a (Fintype.card K - 1)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hb0 : b ≡ 0 [MOD Nat.gcd a (Fintype.card K - 1)] :=
      (hab.symm.of_dvd (Nat.gcd_dvd_right _ _)).trans ha0
    exact Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp hb0)
      (Nat.gcd_dvd_right _ _)
  · have hb0 : b ≡ 0 [MOD Nat.gcd b (Fintype.card K - 1)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
    have ha0 : a ≡ 0 [MOD Nat.gcd b (Fintype.card K - 1)] :=
      (hab.of_dvd (Nat.gcd_dvd_right _ _)).trans hb0
    exact Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp ha0)
      (Nat.gcd_dvd_right _ _)

omit [Fintype K] in
/-- **常数类系数单射**：`⟦C c⟧ = ⟦C d⟧` ⟹ `c = d`。 -/
theorem monoFc_const_inj {c d : K}
    (h : (monoFc 0 c : EvalQuotient K) =
      (monoFc 0 d : EvalQuotient K)) :
    c = d := by
  have e := congrArg (fun q => evalClass q 0) h
  rw [evalClass_coe, evalClass_coe] at e
  rw [show PolyComp.eval (monoFc 0 c) 0 = c from by
      simp [monoFc, PolyComp.eval],
    show PolyComp.eval (monoFc 0 d) 0 = d from by
      simp [monoFc, PolyComp.eval]] at e
  exact e

                                                    
                              
def hallDivisors : Finset ℕ :=
  (Fintype.card K - 1).divisors.filter fun g =>
    Nat.gcd g ((Fintype.card K - 1) / g) = 1

theorem mem_hallDivisors {g : ℕ} :
    g ∈ hallDivisors (K := K) ↔
      g ∣ Fintype.card K - 1 ∧
        Nat.gcd g ((Fintype.card K - 1) / g) = 1 := by
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hallDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hg, _⟩, hc⟩
    exact ⟨hg, hc⟩
  · rintro ⟨hg, hc⟩
    exact ⟨⟨hg, by omega⟩, hc⟩

private theorem idExp_exists {g : ℕ} (hg : g ∈ hallDivisors (K := K)) :
    ∃ a, 1 ≤ a ∧ Nat.gcd a (Fintype.card K - 1) = g ∧
      a * a ≡ a [MOD Fintype.card K - 1] := by
  obtain ⟨hg_dvd, hcop⟩ := mem_hallDivisors.mp hg
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  have hg0 : 0 < g :=
    Nat.pos_of_dvd_of_pos hg_dvd (by omega)
  exact exists_idempotent_exponent hg_dvd hg0 hcop

/-- **Hall 因子 `g` 的典范幂等指数**：`gcd(e,m) = g` 且
`e² ≡ e (mod m)`（`idempotent_exponent_unique` 保证模 `m` 唯一）。 -/
noncomputable def idExp (G : {g // g ∈ hallDivisors (K := K)}) : ℕ :=
  Classical.choose (idExp_exists G.2)

theorem idExp_spec (G : {g // g ∈ hallDivisors (K := K)}) :
    1 ≤ idExp G ∧ Nat.gcd (idExp G) (Fintype.card K - 1) = G.1 ∧
      idExp G * idExp G ≡ idExp G [MOD Fintype.card K - 1] :=
  Classical.choose_spec (idExp_exists G.2)

omit [Fintype K] in
private theorem normalRep_exists
    (q : ↥(quotientSemigroup (monomialFamily (K := K)))) :
    ∃ p : ℕ × K, q.1 = (monoFc p.1 p.2 : EvalQuotient K) ∧
      (p.1 = 0 ∨ (1 ≤ p.1 ∧ p.2 ≠ 0)) := by
  rcases mem_monomial_quotient_iff.mp q.2 with
    ⟨c, hc⟩ | ⟨a, c, ha, hcnz, hc⟩
  · exact ⟨Prod.mk 0 c, hc, Or.inl rfl⟩
  · exact ⟨Prod.mk a c, hc, Or.inr ⟨ha, hcnz⟩⟩

/-- **正规形选择**：商元的典范 `monoFc` 坐标——`a = 0` 为常数类，
`a ≥ 1, c ≠ 0` 为正指数类（二支互斥：常数类无 `c ≠ 0` 正表达）。 -/
noncomputable def normalRep
    (q : ↥(quotientSemigroup (monomialFamily (K := K)))) :
    {p : ℕ × K // q.1 = (monoFc p.1 p.2 : EvalQuotient K) ∧
      (p.1 = 0 ∨ (1 ≤ p.1 ∧ p.2 ≠ 0))} :=
  ⟨Classical.choose (normalRep_exists q),
    Classical.choose_spec (normalRep_exists q)⟩

omit [Fintype K] in
theorem normalRep_spec
    (q : ↥(quotientSemigroup (monomialFamily (K := K)))) :
    q.1 = (monoFc (normalRep q).1.1 (normalRep q).1.2 :
        EvalQuotient K) ∧
      ((normalRep q).1.1 = 0 ∨
        (1 ≤ (normalRep q).1.1 ∧ (normalRep q).1.2 ≠ 0)) :=
  Classical.choose_spec (normalRep_exists q)


/-- **常数幂等元 ↔ `K`**：`⟦C c⟧` 全幂等且系数单射。 -/
noncomputable def idemConstEquiv :
    {x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} //
      ∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)} ≃ K := by
  classical
  refine ⟨fun x => Classical.choose x.2, fun c =>
    ⟨⟨⟨(monoFc 0 c : EvalQuotient K), monoClass_mem⟩,
      Subtype.ext (monomial_const_idempotent c)⟩, ⟨c, rfl⟩⟩,
    fun x => ?_, fun c => ?_⟩
  · exact Subtype.ext (Subtype.ext (Subtype.ext
      (Classical.choose_spec x.2).symm))
  · have h := monoFc_const_inj (Classical.choose_spec
      (⟨c, rfl⟩ : ∃ c' : K, (monoFc 0 c : EvalQuotient K) =
        monoFc 0 c'))
    exact h.symm

/-- **正层幂等元的正规形性质**：`x` 正层（无常数表达）幂等
⟹ 其正规形 `(a,c)` 满足 `a ≥ 1`、`c ≠ 0`、`a² ≡ a`、`c^a = 1`。 -/
theorem posIdem_props
    (x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} )
    (hn : ¬∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)) :
    1 ≤ (normalRep x.1).1.1 ∧ (normalRep x.1).1.2 ≠ 0 ∧
      (normalRep x.1).1.1 * (normalRep x.1).1.1 ≡
        (normalRep x.1).1.1 [MOD Fintype.card K - 1] ∧
      (normalRep x.1).1.2 ^ (normalRep x.1).1.1 = 1 := by
  have hrep := normalRep_spec x.1
  have hpne : (normalRep x.1).1.1 ≠ 0 := by
    intro hp
    have h0 : x.1.1 = (monoFc 0 (normalRep x.1).1.2 :
        EvalQuotient K) := by
      have h1 := hrep.1
      rw [hp] at h1
      exact h1
    exact hn ⟨_, h0⟩
  obtain ⟨ha, hcnz⟩ := hrep.2.resolve_left hpne
  have hsq : (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 :
        EvalQuotient K) *
      (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 :
        EvalQuotient K) =
      (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 :
        EvalQuotient K) := by
    have e : x.1.1 * x.1.1 = x.1.1 := Subtype.ext_iff.mp x.2
    rwa [hrep.1] at e
  obtain ⟨hr, he⟩ := (monomial_pos_idempotent_iff ha hcnz).mp hsq
  exact ⟨ha, hcnz, hr, he⟩

/-- **正层幂等元的 `gcd` 索引是 Hall 因子**。 -/
theorem posIdem_hall_mem
    (x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} )
    (hn : ¬∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)) :
    Nat.gcd (normalRep x.1).1.1 (Fintype.card K - 1) ∈
      hallDivisors (K := K) := by
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨ha, _, hr, _⟩ := posIdem_props x hn
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right _ _, by omega⟩, ?_⟩
  exact idempotent_exponent_gcd_coprime ha rfl hr

/-- **正层幂等元系数是 `e_G` 次单位根**：
`ord(mk0 c) | a`（`c^a=1`）且 `ord | m`，`e_G ≡ a (mod m)`
（同 J-类幂等指数唯一）⟹ `ord | e_G`。 -/
theorem posIdem_u_eq_one
    (x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} )
    (hn : ¬∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)) :
    (Units.mk0 (normalRep x.1).1.2 (posIdem_props x hn).2.1 : Kˣ) ^
        idExp ⟨_, posIdem_hall_mem x hn⟩ = 1 := by
  obtain ⟨ha, hcnz, hr, he⟩ := posIdem_props x hn
  obtain ⟨hge, hgg, hidem_g⟩ := idExp_spec ⟨_, posIdem_hall_mem x hn⟩
  have hA : idExp ⟨_, posIdem_hall_mem x hn⟩ ≡ (normalRep x.1).1.1
      [MOD Fintype.card K - 1] :=
    idempotent_exponent_unique hge ha hgg rfl hidem_g hr
      (idempotent_exponent_gcd_coprime ha rfl hr)
  have hu : (Units.mk0 (normalRep x.1).1.2 hcnz : Kˣ) ^
      (normalRep x.1).1.1 = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val] using he)
  have hdm : orderOf (Units.mk0 (normalRep x.1).1.2 hcnz : Kˣ) ∣
      Fintype.card K - 1 := by
    have h := orderOf_dvd_natCard
      (x := (Units.mk0 (normalRep x.1).1.2 hcnz : Kˣ))
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
  have hda : orderOf (Units.mk0 (normalRep x.1).1.2 hcnz : Kˣ) ∣
      (normalRep x.1).1.1 := orderOf_dvd_of_pow_eq_one hu
  have hfin : orderOf (Units.mk0 (normalRep x.1).1.2 hcnz : Kˣ) ∣
      idExp ⟨_, posIdem_hall_mem x hn⟩ :=
    Nat.modEq_zero_iff_dvd.mp ((hA.of_dvd hdm).trans
      (Nat.modEq_zero_iff_dvd.mpr hda))
  have hmk : Units.mk0 (normalRep x.1).1.2 hcnz =
      Units.mk0 (normalRep x.1).1.2 (posIdem_props x hn).2.1 :=
    congrArg _ (proof_irrel _ _)
  rw [← hmk]
  exact orderOf_dvd_iff_pow_eq_one.mp hfin

/-- **正层幂等元 → 扁平 `↥hall × Kˣ` subtype**：`⟦cX^a⟧ ↦
⟨(gcd(a,m), mk0 c), c^e_G = 1⟩`。 -/
noncomputable def idemPosFwd
    (x : {x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} //
      ¬∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)}) :
    {p : {g // g ∈ hallDivisors (K := K)} × Kˣ //
      p.2 ^ idExp p.1 = 1} :=
  ⟨⟨⟨_, posIdem_hall_mem x.1 x.2⟩,
      Units.mk0 _ (posIdem_props x.1 x.2).2.1⟩,
    posIdem_u_eq_one x.1 x.2⟩

omit [Fintype K] in
/-- **正指数元不是常数类**（两点求值：`e ≥ 1` 时 `0` 处取 `0`，
`1` 处取 `v ≠ 0`）。 -/
theorem monoFc_pos_ne_const {e : ℕ} {v : K}
    (he : 1 ≤ e) (hv : v ≠ 0) :
    ¬∃ c' : K, (monoFc e v : EvalQuotient K) =
      (monoFc 0 c' : EvalQuotient K) := by
  rintro ⟨c', hc'⟩
  have e0 := congrArg (fun q => evalClass q 0) hc'
  have e1 := congrArg (fun q => evalClass q 1) hc'
  rw [evalClass_coe, evalClass_coe] at e0 e1
  have hz : c' = 0 := by
    rw [show PolyComp.eval (monoFc e v) 0 = v * (0 : K) ^ e from by
        simp [monoFc, PolyComp.eval],
      show PolyComp.eval (monoFc 0 c') 0 = c' from by
        simp [monoFc, PolyComp.eval],
      zero_pow (Nat.ne_of_gt he), mul_zero] at e0
    exact e0.symm
  rw [show PolyComp.eval (monoFc e v) 1 = v * (1 : K) ^ e from by
      simp [monoFc, PolyComp.eval],
    show PolyComp.eval (monoFc 0 c') 1 = c' from by
      simp [monoFc, PolyComp.eval], one_pow, mul_one] at e1
  exact hv (e1.trans hz)

/-- **扁平 `↥hall × Kˣ` subtype → 正层幂等元**：`⟨(G, u), _⟩ ↦
⟦u X^{e_G}⟧`。 -/
noncomputable def idemPosBwd
    (y : {p : {g // g ∈ hallDivisors (K := K)} × Kˣ //
      p.2 ^ idExp p.1 = 1}) :
    {x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} //
      ¬∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)} :=
  ⟨⟨⟨(monoFc (idExp y.1.1) (y.1.2 : Kˣ).val : EvalQuotient K),
      monoClass_mem⟩,
    Subtype.ext ((monomial_pos_idempotent_iff (idExp_spec y.1.1).1
      (Units.ne_zero _)).mpr
        ⟨(idExp_spec y.1.1).2.2, by
          have h := congrArg Units.val y.2
          rwa [Units.val_pow_eq_pow_val, Units.val_one] at h⟩)⟩,
    monoFc_pos_ne_const (idExp_spec y.1.1).1 (Units.ne_zero _)⟩

/-- **正层幂等元 ↔ 扁平 `↥hall × Kˣ` subtype**：
幂等 `⟦cX^a⟧` 的 `gcd(a,m)` 索引 Hall 因子，系数 `c` 是
`e_G` 次单位根。 -/
noncomputable def idemPosEquiv :
    {x : {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} //
      ¬∃ c : K, x.1.1 = (monoFc 0 c : EvalQuotient K)} ≃
      {p : {g // g ∈ hallDivisors (K := K)} × Kˣ //
        p.2 ^ idExp p.1 = 1} where
  toFun := idemPosFwd
  invFun := idemPosBwd
  left_inv := by
    intro x
    -- `bwd (fwd x) = x`：三层 `.1` 等式归到 `monoFc (e_G) c = x.1.1.1`
    obtain ⟨ha, hcnz, hr, he⟩ := posIdem_props x.1 x.2
    obtain ⟨hge, hgg, hidem_g⟩ :=
      idExp_spec ⟨_, posIdem_hall_mem x.1 x.2⟩
    have hA : idExp ⟨_, posIdem_hall_mem x.1 x.2⟩ ≡
        (normalRep x.1.1).1.1 [MOD Fintype.card K - 1] :=
      idempotent_exponent_unique hge ha hgg rfl hidem_g hr
        (idempotent_exponent_gcd_coprime ha rfl hr)
    have e : (monoFc (idExp ⟨_, posIdem_hall_mem x.1 x.2⟩)
          (normalRep x.1.1).1.2 : EvalQuotient K) =
        monoFc (normalRep x.1.1).1.1 (normalRep x.1.1).1.2 :=
      (ff_monomial_quotient_iff hge ha).mpr ⟨rfl, fun _ => hA⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change (monoFc (idExp ⟨_, posIdem_hall_mem x.1 x.2⟩)
        (normalRep x.1.1).1.2 : EvalQuotient K) = x.1.1.1
    rw [e]
    exact (normalRep_spec x.1.1).1.symm
  right_inv := by
    intro y
    obtain ⟨⟨G, u⟩, hprf⟩ := y
    -- `fwd (bwd ⟨⟨G,u⟩,_⟩) = ⟨⟨G,u⟩,_⟩`：`normalRep` 回收 `(a', c')`，
    -- `c' = u.val`、`a' ≡ e` ⟹ `gcd a' m = G.1`，Prod.ext 免 HEq
    obtain ⟨hge, hgg, hidem_g⟩ := idExp_spec G
    have hrep := normalRep_spec (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1
    have hneg : ¬∃ c' : K, (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1.1 =
        (monoFc 0 c' : EvalQuotient K) := (idemPosBwd ⟨⟨G, u⟩, hprf⟩).2
    have hpne : (normalRep (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1).1.1 ≠ 0 := by
      intro hp
      have h0 : (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1.1 =
          (monoFc 0 (normalRep (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1).1.2 :
            EvalQuotient K) := by
        have h1 := hrep.1
        rw [hp] at h1
        exact h1
      exact hneg ⟨_, h0⟩
    obtain ⟨ha', hcnz'⟩ := hrep.2.resolve_left hpne
    have hiff := (ff_monomial_quotient_iff ha' hge).mp
      (hrep.1.symm :
        (monoFc (normalRep (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1).1.1
            (normalRep (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1).1.2 :
              EvalQuotient K) =
          (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1.1)
    have hmod : (normalRep (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1).1.1 ≡
        idExp G [MOD Fintype.card K - 1] := hiff.2 hcnz'
    have hgg' : Nat.gcd (normalRep (idemPosBwd ⟨⟨G, u⟩, hprf⟩).1.1).1.1
        (Fintype.card K - 1) = G.1 :=
      (gcd_eq_of_modEq hmod).trans hgg
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hgg'
    · apply Units.ext
      exact hiff.1

/-- **幂等元分解双射**：`{x | x² = x} ≃ K ⊕ {⟨G,u⟩ | u^e_G = 1}`。 -/
noncomputable def idemEquiv :
    {x : ↥(quotientSemigroup (monomialFamily (K := K))) // x * x = x} ≃
      K ⊕ {p : {g // g ∈ hallDivisors (K := K)} × Kˣ //
        p.2 ^ idExp p.1 = 1} := by
  classical
  exact (Equiv.sumCompl _).symm.trans
    (Equiv.sumCongr idemConstEquiv idemPosEquiv)

/-- 扁平 `↥hall × Kˣ` subtype 拆回 `Σ`：索引为 Hall 因子、纤维为
`e_G` 单位根。 -/
noncomputable def flatSigmaEquivSigma :
    {p : {g // g ∈ hallDivisors (K := K)} × Kˣ //
      p.2 ^ idExp p.1 = 1} ≃
      (Σ G : {g // g ∈ hallDivisors (K := K)},
        {u : Kˣ // u ^ idExp G = 1}) :=
  ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩,
   fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩,
   fun p => by obtain ⟨⟨a, b⟩, h⟩ := p; rfl,
   fun p => by obtain ⟨a, b, h⟩ := p; rfl⟩

/-- **幂等总数** `N + Σ_{g | m, gcd(g,m/g)=1} g`：
常数层 `N` 个 + 每个 Hall 因子 `g` 恰 `g` 个 `e_g` 次单位根系数。 -/
theorem monomial_idempotent_card :
    Nat.card {x : ↥(quotientSemigroup (monomialFamily (K := K))) //
        x * x = x} =
      Fintype.card K + ∑ g ∈ hallDivisors (K := K), g := by
  classical
  rw [Nat.card_congr idemEquiv, Nat.card_sum,
    Nat.card_congr flatSigmaEquivSigma]
  have hfib : ∀ G : ↥(hallDivisors (K := K)),
      Fintype.card {u : Kˣ // u ^ idExp G = 1} = G.1 :=
    fun G => by
      have h := (pow_ker_card_eq_gcd (idExp G)).trans (idExp_spec G).2.1
      rw [← Nat.card_eq_fintype_card, ← h]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by
        rw [MonoidHom.mem_ker, powMonoidHom_apply])
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Finset.sum_congr rfl (fun G _ => hfib G)]
  exact congrArg (Fintype.card K + ·)
    (Finset.sum_coe_sort (hallDivisors (K := K)) (fun g => g))

end Fugue
