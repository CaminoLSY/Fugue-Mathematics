  
                                            

                                  

                                                      

                                       
                                               
                                   
                                        

    

                                                       
                                                 
                                       
                                        
              
                                                 
                                                    
                                            
                                             
                                       
             
                             
  
import Fugue.Theorem.FFMonomialGroupHClass
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **[1,m] 中 gcd 为 g 的元数 = φ(m/g)**（`g | m`，
`g > 0`）：`r = g·r'` 双射到 `[1,m/g]` 的互素元，再
`r' ↦ r' mod k` 桥到 `range k` 的互素元（`totient` 定义）。 -/
theorem card_Icc_gcd_eq_totient {m g : ℕ} (hg : g ∣ m)
    (hg0 : 0 < g) :
    ((Finset.Icc 1 m).filter (fun r => r.gcd m = g)).card =
      (m / g).totient := by
  set k := m / g with hk
  have hmk : m = g * k := (Nat.mul_div_cancel' hg).symm
  -- 第一步：{r ∈ Icc 1 m | gcd r m = g} ↔ {r' ∈ Icc 1 k | coprime r' k}
  have h1 : ((Finset.Icc 1 m).filter (fun r => r.gcd m = g)).card =
      ((Finset.Icc 1 k).filter (fun r' => Nat.Coprime r' k)).card := by
    apply Finset.card_bij (fun r _ => r / g)
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      obtain ⟨hrI, hrg⟩ := hr
      rw [Finset.mem_Icc] at hrI ⊢
      have hdr : g ∣ r := hrg ▸ Nat.gcd_dvd_left r m
      have hrk : r / g ≤ k := by
        rw [hk]
        exact Nat.div_le_div_right hrI.2
      have hr1 : 1 ≤ r / g :=
        Nat.div_pos (Nat.le_of_dvd hrI.1 hdr) hg0
      refine ⟨⟨hr1, hrk⟩, ?_⟩
      -- gcd (g·(r/g)) (g·k) = g·gcd(r/g) k = g ⟹ gcd(r/g) k = 1
      have hgg : Nat.gcd (g * (r / g)) (g * k) = g *
          Nat.gcd (r / g) k := Nat.gcd_mul_left _ _ _
      rw [mul_comm g (r / g), Nat.div_mul_cancel hdr, ← hmk, hrg] at hgg
      have h1g : Nat.gcd (r / g) k = 1 :=
        Nat.mul_left_cancel hg0 (by rw [← hgg, mul_one])
      rwa [Nat.Coprime]
    · intro r₁ h₁ r₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      have hd1 : g ∣ r₁ := h₁.2 ▸ Nat.gcd_dvd_left r₁ m
      have hd2 : g ∣ r₂ := h₂.2 ▸ Nat.gcd_dvd_left r₂ m
      have h11 := Nat.div_mul_cancel hd1
      have h22 := Nat.div_mul_cancel hd2
      rw [heq] at h11
      exact h11.symm.trans h22
    · intro r' hr'
      rw [Finset.mem_filter, Finset.mem_Icc] at hr'
      obtain ⟨⟨hr'1, hr'k⟩, hcop⟩ := hr'
      refine ⟨g * r', ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc, hmk]
        refine ⟨⟨le_trans hg0 (Nat.le_mul_of_pos_right g hr'1),
          Nat.mul_le_mul_left g hr'k⟩, ?_⟩
        rw [Nat.gcd_mul_left]
        exact (mul_eq_left₀ hg0.ne').mpr
          (show Nat.gcd r' k = 1 from hcop)
      · exact Nat.mul_div_cancel_left r' hg0
  rw [h1]
  -- 第二步：{r' ∈ Icc 1 k | coprime r' k} ↔ {r₀ ∈ range k | coprime k r₀}
  rw [Nat.totient_eq_card_coprime]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · simp [hk0]
  -- r ∈ [1,k] 的 mod-k 自代表：r % k = 0 ⟺ r = k
  have key : ∀ r ∈ Finset.Icc 1 k,
      r = if r % k = 0 then k else r % k := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    split_ifs with h0
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
        rw [hq0, mul_zero] at hq
        omega
      have hqle : q ≤ 1 := Nat.le_of_mul_le_mul_left
        (show k * q ≤ k * 1 by rw [mul_one]; exact hq ▸ hr.2) hk0
      rw [hq, le_antisymm hqle hqpos, mul_one]
    · exact (Nat.mod_eq_of_lt (lt_of_le_of_ne hr.2 fun h' => by
        rw [h', Nat.mod_self] at h0; exact h0 rfl)).symm
  apply Finset.card_bij (fun r' _ => r' % k)
  · intro r' hr'
    rw [Finset.mem_filter] at hr' ⊢
    obtain ⟨hrI, hrcop⟩ := hr'
    rw [Finset.mem_Icc] at hrI
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk0), ?_⟩
    have hgg : Nat.gcd k (r' % k) = Nat.gcd r' k :=
      calc Nat.gcd k (r' % k) = Nat.gcd (r' % k) k := Nat.gcd_comm _ _
        _ = Nat.gcd k r' := (Nat.gcd_rec k r').symm
        _ = Nat.gcd r' k := Nat.gcd_comm _ _
    exact hgg.trans hrcop
  · intro r₁ h₁ r₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    rw [key r₁ h₁.1, key r₂ h₂.1, heq]
  · intro r₀ hr₀
    rw [Finset.mem_filter, Finset.mem_range] at hr₀
    obtain ⟨hr₀k, hcop⟩ := hr₀
    by_cases hr₀z : r₀ = 0
    · -- coprime k 0 ⟹ k = 1；见证 r' = k
      have hk_eq : k = 1 := by
        rw [hr₀z] at hcop
        rwa [Nat.coprime_zero_right] at hcop
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc, hk_eq]
        exact ⟨⟨le_refl 1, le_refl 1⟩, Nat.coprime_one_left 1⟩
      · rw [hr₀z, Nat.mod_self]
    · refine ⟨r₀, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.pos_of_ne_zero hr₀z, le_of_lt hr₀k⟩,
          Nat.coprime_comm.mp hcop⟩
      · exact Nat.mod_eq_of_lt hr₀k

/-- **系数陪集与幂次像的平移双射**：`u ↦ u·c⁻¹` 把
`c·H_a`（`u = c·t^a`）映到 `H_a`（`u = t^a`）。 -/
def cosetEquivPowImage (a : ℕ) {c : K} (hc : c ≠ 0) :
    {u : K // u ≠ 0 ∧ ∃ t : K, t ≠ 0 ∧ u = c * t ^ a} ≃
    {w : K // ∃ t : K, t ≠ 0 ∧ w = t ^ a} where
  toFun u := ⟨u.1 * c⁻¹, by
    obtain ⟨hu, t, ht, hut⟩ := u.2
    refine ⟨t, ht, ?_⟩
    rw [hut, mul_comm (c * t ^ a) c⁻¹, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]⟩
  invFun w := ⟨c * w.1, by
    obtain ⟨t, ht, hwt⟩ := w.2
    refine ⟨mul_ne_zero hc (hwt ▸ pow_ne_zero a ht), t, ht, ?_⟩
    rw [hwt]⟩
  left_inv u := by
    obtain ⟨u', hu', hcoset⟩ := u
    apply Subtype.ext
    show c * (u' * c⁻¹) = u'
    rw [mul_comm u' c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  right_inv w := by
    obtain ⟨w', hw'⟩ := w
    apply Subtype.ext
    show c * w' * c⁻¹ = w'
    rw [mul_assoc, mul_comm w' c⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul]

/-- **`a` 次幂像（`K` 层）↔ `powMonoidHom a` 的值域
（`Kˣ` 层）**：`Units.mk0` 桥。 -/
noncomputable def powImageEquivRange (a : ℕ) :
    {w : K // ∃ t : K, t ≠ 0 ∧ w = t ^ a} ≃
      ↥(powMonoidHom a : Kˣ →* Kˣ).range where
  toFun w := ⟨Units.mk0 w.1 (by
      obtain ⟨t, ht, hwt⟩ := w.2
      exact hwt ▸ pow_ne_zero a ht), by
    obtain ⟨t, ht, hwt⟩ := w.2
    rw [MonoidHom.mem_range]
    refine ⟨Units.mk0 t ht, ?_⟩
    apply Units.ext
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val,
      Units.val_mk0, Units.val_mk0]
    exact hwt.symm⟩
  invFun v := ⟨(v.1 : K), by
    obtain ⟨t, ht⟩ := MonoidHom.mem_range.mp v.2
    refine ⟨t, Units.ne_zero t, ?_⟩
    have h := congrArg Units.val ht
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val] at h
    exact h.symm⟩
  left_inv w := by
    obtain ⟨w', hw'⟩ := w
    apply Subtype.ext
    simp
  right_inv v := by
    apply Subtype.ext
    apply Units.ext
    simp

/-- **幂次像计数**：`|{w : ∃ t≠0, w = t^a}| = m / gcd(a,m)`
——`powImage ≃ ↥range`，`index·|ker| = m` 给
`|range| = m/g`。 -/
theorem powImage_card (a : ℕ) :
    Nat.card {w : K // ∃ t : K, t ≠ 0 ∧ w = t ^ a} =
      (Fintype.card K - 1) / a.gcd (Fintype.card K - 1) := by
  classical
  rw [Nat.card_congr (powImageEquivRange a)]
  -- |range| = |Kˣ ⧸ ker| = index，index·|ker| = m
  have hkercard : Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).ker) =
      a.gcd (Fintype.card K - 1) := pow_ker_card_eq_gcd a
  have hidx : Nat.card (Kˣ ⧸ (powMonoidHom a : Kˣ →* Kˣ).ker) =
      Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).range) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have hcard : (powMonoidHom a : Kˣ →* Kˣ).ker.index *
      Nat.card ↥((powMonoidHom a : Kˣ →* Kˣ).ker) =
      Fintype.card K - 1 := by
    rw [Subgroup.index_mul_card, Nat.card_units,
      Nat.card_eq_fintype_card]
  rw [Subgroup.index_eq_card, hidx, hkercard] at hcard
  -- |range| * gcd = m ⟹ |range| = m/gcd
  have hg0 : 0 < a.gcd (Fintype.card K - 1) :=
    Nat.gcd_pos_of_pos_right _ (by
      have := Fintype.one_lt_card (α := K); omega)
  exact (Nat.div_eq_of_eq_mul_right hg0
    (hcard.symm.trans (Nat.mul_comm _ _))).symm

/-- **指数归一化**：`r ↦ r % m`（余 0 时取 `m`）——把
`mod m` 剩余类映到 `[1,m]` 的唯一代表。 -/
def normExp (m r : ℕ) : ℕ :=
  if r % m = 0 then m else r % m

/-- `normExp` 值域在 `[1,m]`（`m ≥ 1`）。 -/
theorem normExp_mem_Icc {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    normExp m r ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc]
  unfold normExp
  split_ifs with h
  · exact ⟨hm, le_refl m⟩
  · exact ⟨Nat.pos_of_ne_zero h, le_of_lt (Nat.mod_lt _ hm)⟩

/-- `normExp` 保 `gcd(·, m)`。 -/
theorem normExp_gcd {m r : ℕ} :
    (normExp m r).gcd m = r.gcd m := by
  unfold normExp
  split_ifs with h
  · rw [Nat.gcd_self]
    exact (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)).symm
  · rw [← Nat.gcd_rec m r]
    exact Nat.gcd_comm _ _

/-- `normExp` 与 `r` 同余（`mod m`）。 -/
theorem normExp_modEq {m r : ℕ} :
    normExp m r ≡ r [MOD m] := by
  unfold normExp
  split_ifs with h
  · have hr0 : r ≡ 0 [MOD m] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h)
    have hm0 : m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)
    exact hm0.trans hr0.symm
  · exact Nat.mod_modEq r m

/-- `normExp` 是 Icc 上 mod-m 唯一的代表：`r ≡ r₀`，
`r₀ ∈ Icc 1 m` ⟹ `normExp r = r₀`。 -/
theorem normExp_eq_of_modEq {m r r₀ : ℕ} (hm : 1 ≤ m)
    (h : r ≡ r₀ [MOD m]) (hr₀ : r₀ ∈ Finset.Icc 1 m) :
    normExp m r = r₀ := by
  rw [Finset.mem_Icc] at hr₀
  have hmod : r % m = r₀ % m := h
  unfold normExp
  rw [hmod]
  split_ifs with h0
  · -- m | r₀，1 ≤ r₀ ≤ m ⟹ r₀ = m
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
      rw [hq0, mul_zero] at hq
      omega
    have hqle : q ≤ 1 := Nat.le_of_mul_le_mul_left
      (show m * q ≤ m * 1 by rw [mul_one]; exact hq ▸ hr₀.2) hm
    have hq1 : q = 1 := le_antisymm hqle hqpos
    rw [hq, hq1, mul_one]
  · exact Nat.mod_eq_of_lt (lt_of_le_of_ne hr₀.2 fun h' => by
      rw [h', Nat.mod_self] at h0; exact h0 rfl)

/-- **H-类元的正规形坐标性质**：`x ∈ H(⟦cX^a⟧)` ⟹ 其
`normalRep` 是正指数类，指数 `gcd` 同 `a`，系数在陪集
`c·H_a` 内。 -/
theorem hClass_normalRep_props
    (x : ↥(quotientSemigroup (monomialFamily (K := K))))
    (hx : x ∈ hClassCarrier (K := K) a c) :
    1 ≤ (normalRep x).1.1 ∧ (normalRep x).1.2 ≠ 0 ∧
      (normalRep x).1.1.gcd (Fintype.card K - 1) =
        a.gcd (Fintype.card K - 1) ∧
      ∃ t : K, t ≠ 0 ∧ (normalRep x).1.2 = c * t ^ a := by
  obtain ⟨hqr, hnr⟩ := normalRep_spec x
  obtain ⟨r, u, hr, hu, hgr, huc, hx'⟩ := hx
  have hval : x.1 = (monoFc r u : EvalQuotient K) :=
    congrArg Subtype.val hx'
  have hre : (monoFc (normalRep x).1.1 (normalRep x).1.2 :
      EvalQuotient K) = (monoFc r u : EvalQuotient K) :=
    hqr.symm.trans hval
  have hnr_pos : 1 ≤ (normalRep x).1.1 ∧ (normalRep x).1.2 ≠ 0 := by
    rcases hnr with h0 | hpos
    · exfalso
      rw [h0] at hre
      exact monoFc_pos_ne_const hr hu ⟨_, hre.symm⟩
    · exact hpos
  obtain ⟨huu, hrr⟩ := (ff_monomial_quotient_iff hnr_pos.1 hr).mp hre
  refine ⟨hnr_pos.1, hnr_pos.2, ?_, ?_⟩
  · have h := gcd_eq_of_modEq (hrr hnr_pos.2)
    rwa [hgr] at h
  · obtain ⟨t, ht, htu⟩ := huc
    exact ⟨t, ht, huu.trans htu⟩

/-- **H-类的坐标双射**：`hClassCarrier a c ≃
{gcd-固定指数代表} × {系数陪集}`——`normalRep` 给典范
`monoFc` 坐标，`normExp` 把指数类归一到 `[1,m]`，系数
直接是陪集元。 -/
noncomputable def hClassCarrierEquiv (a : ℕ) (c : K) :
    ↥(hClassCarrier (K := K) a c) ≃
      ↥((Finset.Icc 1 (Fintype.card K - 1)).filter
          (fun r => r.gcd (Fintype.card K - 1) =
            a.gcd (Fintype.card K - 1))) ×
      {u : K // u ≠ 0 ∧ ∃ t : K, t ≠ 0 ∧ u = c * t ^ a} where
  toFun x := ⟨⟨normExp (Fintype.card K - 1) (normalRep x.1).1.1, by
      have h := hClass_normalRep_props x.1 x.2
      exact Finset.mem_filter.mpr
        ⟨normExp_mem_Icc (by
          have := Fintype.one_lt_card (α := K); omega) _,
          normExp_gcd.trans h.2.2.1⟩⟩,
    ⟨(normalRep x.1).1.2, (hClass_normalRep_props x.1 x.2).2.1,
      (hClass_normalRep_props x.1 x.2).2.2.2⟩⟩
  invFun p := ⟨⟨(monoFc p.1.1 p.2.1 : EvalQuotient K), monoClass_mem⟩,
    by
      exact ⟨p.1.1, p.2.1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp p.1.2).1).1,
        p.2.2.1, (Finset.mem_filter.mp p.1.2).2, p.2.2.2, rfl⟩⟩
  left_inv x := by
    obtain ⟨hqr, hnr⟩ := normalRep_spec x.1
    obtain ⟨r, u, hr, hu, -, -, hx⟩ := x.2
    have hval : x.1.1 = (monoFc r u : EvalQuotient K) :=
      congrArg Subtype.val hx
    have hre : (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 :
        EvalQuotient K) = (monoFc r u : EvalQuotient K) :=
      hqr.symm.trans hval
    have hnr_pos : 1 ≤ (normalRep x.1).1.1 ∧
        (normalRep x.1).1.2 ≠ 0 := by
      rcases hnr with h0 | hpos
      · exfalso
        rw [h0] at hre
        exact monoFc_pos_ne_const hr hu ⟨_, hre.symm⟩
      · exact hpos
    have hm1 : 1 ≤ Fintype.card K - 1 := by
      have := Fintype.one_lt_card (α := K); omega
    apply Subtype.ext
    apply Subtype.ext
    show (monoFc (normExp (Fintype.card K - 1) (normalRep x.1).1.1)
        (normalRep x.1).1.2 : EvalQuotient K) = x.1.1
    exact ((ff_monomial_quotient_iff
      (Finset.mem_Icc.mp (normExp_mem_Icc hm1 _)).1 hnr_pos.1).mpr
      ⟨rfl, fun _ => normExp_modEq⟩).trans hqr.symm
  right_inv p := by
    obtain ⟨⟨r₀, hr₀⟩, ⟨u₀, hu₀, huc₀⟩⟩ := p
    obtain ⟨hr₀I, hr₀g⟩ := Finset.mem_filter.mp hr₀
    rw [Finset.mem_Icc] at hr₀I
    set q : ↥(quotientSemigroup (monomialFamily (K := K))) :=
      ⟨(monoFc r₀ u₀ : EvalQuotient K), monoClass_mem⟩ with hq
    obtain ⟨hqr, hnr⟩ := normalRep_spec q
    have hre : (monoFc r₀ u₀ : EvalQuotient K) =
        (monoFc (normalRep q).1.1 (normalRep q).1.2 : EvalQuotient K) := hqr
    have hnr_pos : 1 ≤ (normalRep q).1.1 ∧ (normalRep q).1.2 ≠ 0 := by
      rcases hnr with h0 | hpos
      · exfalso
        rw [h0] at hre
        exact monoFc_pos_ne_const hr₀I.1 hu₀ ⟨_, hre⟩
      · exact hpos
    obtain ⟨huu, hrr⟩ := (ff_monomial_quotient_iff hr₀I.1
      hnr_pos.1).mp hre
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · apply Subtype.ext
      show normExp (Fintype.card K - 1) (normalRep q).1.1 = r₀
      exact normExp_eq_of_modEq
        (by have := Fintype.one_lt_card (α := K); omega)
        (hrr hu₀).symm (Finset.mem_Icc.mpr hr₀I)
    · apply Subtype.ext
      show (normalRep q).1.2 = u₀
      exact huu.symm

/-- **H-类的阶公式**：`|H(⟦cX^a⟧)| = φ(m/g)·(m/g)`
（`g = gcd(a,m)`，`m = N−1`）——指数坐标 `φ(m/g)` 个
（`gcd(r,m)=g` 的 `mod m` 剩余类）、系数坐标 `|H_a| =
m/g` 个（`a` 次幂像的陪集元）。 -/
theorem hClass_carrier_card {a : ℕ} {c : K} (hc : c ≠ 0) :
    Nat.card ↥(hClassCarrier (K := K) a c) =
      ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)).totient *
        ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) := by
  have hg0 : 0 < a.gcd (Fintype.card K - 1) :=
    Nat.gcd_pos_of_pos_right _ (by
      have := Fintype.one_lt_card (α := K); omega)
  rw [Nat.card_congr (hClassCarrierEquiv a c), Nat.card_prod]
  congr 1
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact card_Icc_gcd_eq_totient (Nat.gcd_dvd_right _ _) hg0
  · rw [Nat.card_congr (cosetEquivPowImage a hc)]
    exact powImage_card a

end Fugue
