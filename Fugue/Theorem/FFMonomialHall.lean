import Fugue.Theorem.FFMonomialIdempotent
import Mathlib

namespace Fugue

variable {K : Type*} [Field K] [Fintype K]

/-- **J-类含幂等指数 ⟹ `gcd(g, m/g) = 1`（Hall 因子必要性）**：
`a² ≡ a (mod m)` 且 `gcd(a,m) = g` 蕴含 `g` 与 `m/g` 互素。
证明：若有素 `p | gcd(g, m/g)`，则 `p² | m`；`a² ≡ a` 给出
`p^{v_p(m)} | a(a−1)`，而 `p | a` 使 `p^{v_p(m)}` 与 `a−1` 互素，
故 `p^{v_p(m)} | a`，从而 `p^{v_p(m)} | gcd(a,m) = g`；
但 `p | m/g` 蕴含 `v_p(m) > v_p(g)`，矛盾。 -/
theorem idempotent_exponent_gcd_coprime {a g : ℕ}
    (ha : 1 ≤ a) (hag : Nat.gcd a (Fintype.card K - 1) = g)
    (hidem : a * a ≡ a [MOD Fintype.card K - 1]) :
    Nat.gcd g ((Fintype.card K - 1) / g) = 1 := by
  classical
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  set m := Fintype.card K - 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hg0 : 0 < g := hag ▸ Nat.gcd_pos_of_pos_left m (by omega)
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpk : p ∣ m / g := hpd.trans (Nat.gcd_dvd_right _ _)
  have hpa : p ∣ a := hpg.trans (hag ▸ Nat.gcd_dvd_left a m)
  have hg_dvd : g ∣ m := hag ▸ Nat.gcd_dvd_right a m
  have hk0 : m / g ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨hg0.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hg_dvd⟩
  set v := m.factorization p with hv
  have hpv_m : p ^ v ∣ m :=
    (hp.pow_dvd_iff_le_factorization hm0).mpr le_rfl
  -- `m | a² − a = a·(a−1)`
  have hm_dvd : m ∣ a * (a - 1) := by
    have hsub : a * a - a = a * (a - 1) := by
      rw [Nat.sub_one, Nat.mul_pred]
    rw [← hsub]
    exact (Nat.modEq_iff_dvd' (Nat.le_mul_self a)).mp hidem.symm
  have hpv_prod : p ^ v ∣ a * (a - 1) := hpv_m.trans hm_dvd
  -- `Coprime (p^v) (a−1)`
  have hpa1 : ¬ p ∣ a - 1 := by
    intro hd
    have h1 : p ∣ a - (a - 1) := Nat.dvd_sub hpa hd
    rw [Nat.sub_sub_self ha] at h1
    exact hp.not_dvd_one h1
  have hpm : p ∣ m := hpg.trans hg_dvd
  have hv_pos : 0 < v :=
    (hp.pow_dvd_iff_le_factorization hm0).mp (by simpa using hpm)
  have hcop : Nat.Coprime (p ^ v) (a - 1) :=
    (Nat.coprime_pow_left_iff hv_pos _ _).mpr
      (hp.coprime_iff_not_dvd.mpr hpa1)
  have hpv_a : p ^ v ∣ a :=
    hcop.dvd_mul_left.mp (by rwa [mul_comm] at hpv_prod)
  -- `p^v | gcd(a,m) = g` ⟹ `v ≤ f_g(p)`
  have hpv_g : p ^ v ∣ g := hag ▸ Nat.dvd_gcd hpv_a hpv_m
  have hle : v ≤ g.factorization p :=
    (hp.pow_dvd_iff_le_factorization hg0.ne').mp hpv_g
  -- `v = f_g(p) + f_{m/g}(p) ≥ f_g(p) + 1` —— 矛盾
  have hfm : m.factorization p =
      g.factorization p + (m / g).factorization p := by
    conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd]
    rw [Nat.factorization_mul hg0.ne' hk0, Finsupp.add_apply]
  have hpk_le : 1 ≤ (m / g).factorization p :=
    (hp.pow_dvd_iff_le_factorization hk0).mp (by simpa using hpk)
  omega

/-- **Hall 因子 ⟹ J-类含幂等指数**：`g | m` 且 `gcd(g, m/g) = 1`
时中国剩余定理给出 `a ≡ 0 (mod g)`、`a ≡ 1 (mod m/g)`，该 `a`
满足 `a² ≡ a` 且 `gcd(a,m) = g`（`a₀ = 0` 的退化情形 `g = m`
取 `a = m`）。 -/
theorem exists_idempotent_exponent {g : ℕ}
    (hg_dvd : g ∣ Fintype.card K - 1) (hg0 : 0 < g)
    (hcop : Nat.gcd g ((Fintype.card K - 1) / g) = 1) :
    ∃ a, 1 ≤ a ∧ Nat.gcd a (Fintype.card K - 1) = g ∧
      a * a ≡ a [MOD Fintype.card K - 1] := by
  classical
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  set m := Fintype.card K - 1 with hm
  set k := m / g with hk
  have hmk : g * k = m := Nat.mul_div_cancel' hg_dvd
  have hk0 : k ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨hg0.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero
      (by omega : m ≠ 0)) hg_dvd⟩
  have hcop' : Nat.Coprime g k := hcop
  obtain ⟨a₀, ha₀g, ha₀k⟩ := Nat.chineseRemainder hcop' 0 1
  -- `a₀² ≡ a₀` 两侧分别成立，由互素粘合到 `g·k = m`
  have hidem_g : a₀ * a₀ ≡ a₀ [MOD g] := by
    have h := ha₀g.mul ha₀g
    rw [mul_zero] at h
    exact h.trans ha₀g.symm
  have hidem_k : a₀ * a₀ ≡ a₀ [MOD k] := by
    have h := ha₀k.mul ha₀k
    rw [mul_one] at h
    exact h.trans ha₀k.symm
  have hidem : a₀ * a₀ ≡ a₀ [MOD m] := by
    rw [← hmk]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop').mp ⟨hidem_g, hidem_k⟩
  -- `g | a₀`；`gcd(a₀, k) = 1`
  have hga₀ : g ∣ a₀ := by
    have h := (Nat.modEq_iff_dvd' (Nat.zero_le a₀)).mp ha₀g.symm
    simpa using h
  have hcop_a₀k : Nat.Coprime a₀ k := by
    have h1 : Nat.gcd a₀ k ∣ a₀ % k := by
      rw [Nat.gcd_comm a₀ k, Nat.gcd_rec]
      exact Nat.gcd_dvd_left _ _
    have hmod : a₀ % k = 1 % k := ha₀k
    by_cases hk1 : k = 1
    · rw [hk1]
      exact Nat.coprime_one_right a₀
    · have h3 : a₀ % k = 1 := by
        rw [hmod]
        exact Nat.mod_eq_of_lt
          (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hk0, hk1⟩)
      rw [h3] at h1
      exact Nat.dvd_one.mp h1
  have hgcd_a₀ : Nat.gcd a₀ m = g := by
    obtain ⟨t, ht⟩ := hga₀
    rw [← hmk, ht, Nat.gcd_mul_left]
    have ht_dvd : t ∣ a₀ := by
      rw [ht]; exact Nat.dvd_mul_left t g
    have htc : Nat.gcd t k = 1 := hcop_a₀k.of_dvd_left ht_dvd
    rw [htc, mul_one]
  by_cases h0 : a₀ = 0
  · -- `a₀ = 0` 仅当 `k = 1`（即 `g = m`）：取 `a = m`
    have hk1 : k = 1 := by
      rw [h0] at ha₀k
      have h := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp ha₀k
      have h' : k ∣ 1 := by simpa using h
      exact Nat.dvd_one.mp h'
    have hgm : g = m := by
      have := hmk; rw [hk1, mul_one] at this; exact this
    refine ⟨m, by omega, ?_, ?_⟩
    · rw [hgm, Nat.gcd_self]
    · show m * m % m = m % m
      rw [Nat.mul_mod_right, Nat.mod_self]
  · exact ⟨a₀, Nat.pos_of_ne_zero h0, hgcd_a₀, hidem⟩

/-- **J-类含幂等指数 ⟺ `g` 是 Hall 因子**（`g | m ∧ gcd(g, m/g) = 1`）。 -/
theorem exists_idempotent_exponent_iff {g : ℕ} (hg0 : 0 < g) :
    (∃ a, 1 ≤ a ∧ Nat.gcd a (Fintype.card K - 1) = g ∧
        a * a ≡ a [MOD Fintype.card K - 1]) ↔
      g ∣ Fintype.card K - 1 ∧
        Nat.gcd g ((Fintype.card K - 1) / g) = 1 := by
  constructor
  · rintro ⟨a, ha, hag, hidem⟩
    exact ⟨hag ▸ Nat.gcd_dvd_right _ _,
      idempotent_exponent_gcd_coprime ha hag hidem⟩
  · rintro ⟨hg_dvd, hcop⟩
    exact exists_idempotent_exponent hg_dvd hg0 hcop

/-- **J-类含正则指数 ⟺ `g` 是 Hall 因子**：存在 `a ≥ 1` 使
`gcd(a,m) = gcd(a²,m) = g` ⟺ `g | m ∧ gcd(g,m/g) = 1`。
正向：`gcd(a²,m)` 的素因子分解给出 `min(2v_p(a), v_p(m)) = v_p(g)`；
反向：幂等 `a`（`a² ≡ a`）满足 `gcd(a²,m) = gcd(a,m)`。 -/
theorem exists_regular_exponent_iff {g : ℕ} (hg0 : 0 < g) :
    (∃ a, 1 ≤ a ∧ Nat.gcd a (Fintype.card K - 1) = g ∧
        Nat.gcd (a * a) (Fintype.card K - 1) = g) ↔
      g ∣ Fintype.card K - 1 ∧
        Nat.gcd g ((Fintype.card K - 1) / g) = 1 := by
  classical
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  set m := Fintype.card K - 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hg0' : g ≠ 0 := by omega
  constructor
  · rintro ⟨a, ha, hag, hreg⟩
    have hg_dvd : g ∣ m := hag ▸ Nat.gcd_dvd_right _ _
    have hk0 : m / g ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨hg0.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hg_dvd⟩
    refine ⟨hg_dvd, ?_⟩
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpk : p ∣ m / g := hpd.trans (Nat.gcd_dvd_right _ _)
    have hga : g ∣ a := hag ▸ Nat.gcd_dvd_left a m
    have ha0 : a ≠ 0 := by omega
    -- `f_g(p) = min(2 f_a(p), f_m(p))`
    have hg_f : g.factorization p =
        min (2 * a.factorization p) (m.factorization p) := by
      have h1 : (Nat.gcd (a * a) m).factorization p =
          min ((a * a).factorization p) (m.factorization p) := by
        rw [Nat.factorization_gcd (Nat.mul_ne_zero ha0 ha0) hm0,
          Finsupp.inf_apply]
      have h2 : (a * a).factorization p = 2 * a.factorization p := by
        rw [Nat.factorization_mul ha0 ha0, Finsupp.add_apply, two_mul]
      rw [h2] at h1
      rw [← hreg]; exact h1
    -- `f_m(p) = f_g(p) + f_{m/g}(p) ≥ f_g(p) + 1`
    have hfm : m.factorization p =
        g.factorization p + (m / g).factorization p := by
      conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd]
      rw [Nat.factorization_mul hg0' hk0, Finsupp.add_apply]
    have hpk_le : 1 ≤ (m / g).factorization p :=
      (hp.pow_dvd_iff_le_factorization hk0).mp (by simpa using hpk)
    -- `f_g(p) ≤ f_a(p)`（`g | a`）
    have hfa : g.factorization p ≤ a.factorization p := by
      apply (hp.pow_dvd_iff_le_factorization ha0).mp
      exact ((hp.pow_dvd_iff_le_factorization hg0').mpr le_rfl).trans hga
    -- `p | g` ⟹ `f_g(p) ≥ 1`
    have hfg_pos : 1 ≤ g.factorization p :=
      (hp.pow_dvd_iff_le_factorization hg0').mp (by simpa using hpg)
    -- `min(2f_a, f_m) = f_g`、`f_m > f_g` ⟹ `2 f_a = f_g ≤ f_a` ⟹ 矛盾
    omega
  · rintro ⟨hg_dvd, hcop⟩
    obtain ⟨a, ha, hag, hidem⟩ :=
      exists_idempotent_exponent hg_dvd hg0 hcop
    refine ⟨a, ha, hag, ?_⟩
    -- `a² ≡ a` ⟹ `gcd(a², m) = gcd(a, m)`
    have hm_dvd : m ∣ a * a - a :=
      (Nat.modEq_iff_dvd' (Nat.le_mul_self a)).mp hidem.symm
    have hgcd : Nat.gcd (a * a) m = Nat.gcd a m := by
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd
        · have h1 := Nat.gcd_dvd_left (a * a) m
          have h2 := (Nat.gcd_dvd_right (a * a) m).trans hm_dvd
          have h3 : Nat.gcd (a * a) m ∣ a * a - (a * a - a) :=
            Nat.dvd_sub h1 h2
          rwa [Nat.sub_sub_self (Nat.le_mul_self a)] at h3
        · exact Nat.gcd_dvd_right _ _
      · exact Nat.dvd_gcd
          ((Nat.gcd_dvd_left a m).trans (Nat.dvd_mul_right a a))
          (Nat.gcd_dvd_right a m)
    rw [hgcd, hag]

                                        
                                              
                               
theorem pos_jclass_has_idempotent_iff {g : ℕ} (hg0 : 0 < g) :
    (∃ c : K, c ≠ 0 ∧ ∃ a : ℕ, 1 ≤ a ∧
        Nat.gcd a (Fintype.card K - 1) = g ∧
        (monoFc a c : (evalCon K).Quotient) *
          (monoFc a c : (evalCon K).Quotient) =
            (monoFc a c : (evalCon K).Quotient)) ↔
      g ∣ Fintype.card K - 1 ∧
        Nat.gcd g ((Fintype.card K - 1) / g) = 1 := by
  constructor
  · rintro ⟨c, hc, a, ha, hag, hidem⟩
    rw [ff_monomial_quotient_mul] at hidem
    obtain ⟨hcoef, hcond⟩ := (ff_monomial_quotient_iff
      (Nat.mul_pos ha ha) ha).mp hidem
    have hidem' : a * a ≡ a [MOD Fintype.card K - 1] :=
      hcond (mul_ne_zero hc (pow_ne_zero a hc))
    exact ⟨hag ▸ Nat.gcd_dvd_right _ _,
      idempotent_exponent_gcd_coprime ha hag hidem'⟩
  · rintro ⟨hg_dvd, hcop⟩
    obtain ⟨a, ha, hag, hidem⟩ :=
      exists_idempotent_exponent hg_dvd hg0 hcop
    refine ⟨1, one_ne_zero, a, ha, hag, ?_⟩
    rw [ff_monomial_quotient_mul]
    apply (ff_monomial_quotient_iff (Nat.mul_pos ha ha) ha).mpr
    exact ⟨by simp, fun _ => hidem⟩

end Fugue
