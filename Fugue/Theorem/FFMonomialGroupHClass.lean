  
                                                

                                   
                                          
                                  
     

      

                                 
                                       
                     
                                                       
                                            
                                           
                                               
                                              
                                          
                                       
                                            
                                                          
                                 
                                       
                                                  

                               
                               
  
import Fugue.Theorem.FFMonomialCount
import Fugue.Theorem.FFMonomialHClass
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
/-- **H_a-型系数乘法闭包**：`x = t₁^a`、`y = t₂^a`（`tᵢ ≠ 0`）
⟹ `x·y = (t₁·t₂)^a`。 -/
theorem powImage_mul {a : ℕ} {x y : K}
    (hx : ∃ t : K, t ≠ 0 ∧ x = t ^ a)
    (hy : ∃ t : K, t ≠ 0 ∧ y = t ^ a) :
    ∃ t : K, t ≠ 0 ∧ x * y = t ^ a := by
  obtain ⟨tx, htx, hfx⟩ := hx
  obtain ⟨ty, hty, hfy⟩ := hy
  exact ⟨tx * ty, mul_ne_zero htx hty, by rw [hfx, hfy, mul_pow]⟩

omit [Fintype K] in
/-- **H_a-型系数逆闭包**：`x = t^a` ⟹ `x⁻¹ = (t⁻¹)^a`。 -/
theorem powImage_inv {a : ℕ} {x : K}
    (hx : ∃ t : K, t ≠ 0 ∧ x = t ^ a) :
    ∃ t : K, t ≠ 0 ∧ x⁻¹ = t ^ a := by
  obtain ⟨tx, htx, hfx⟩ := hx
  refine ⟨tx⁻¹, inv_ne_zero htx, ?_⟩
  rw [hfx, ← inv_pow]

/-- **典范幂等指数的 CRT 第二分量**：`e ≡ 1 (mod m/g)`——
`e² ≡ e` 在 `mod m/g` 上消去 `e`（`gcd(e, m/g) = 1`：它
整除 `gcd(e,m) = g` 又整除 `m/g`，故整除
`gcd(g, m/g) = 1`）。 -/
theorem idExp_modEq_one {g : ℕ} (hg : g ∈ hallDivisors (K := K)) :
    idExp ⟨g, hg⟩ ≡ 1 [MOD (Fintype.card K - 1) / g] := by
  obtain ⟨hge, hgg, hidem⟩ := idExp_spec ⟨g, hg⟩
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hg
  have hcd : Nat.gcd (idExp ⟨g, hg⟩) ((Fintype.card K - 1) / g) = 1 := by
    have h1 : Nat.gcd (idExp ⟨g, hg⟩) ((Fintype.card K - 1) / g) ∣ g := by
      calc Nat.gcd (idExp ⟨g, hg⟩) ((Fintype.card K - 1) / g)
          ∣ Nat.gcd (idExp ⟨g, hg⟩) (Fintype.card K - 1) :=
            Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd hgm))
        _ = g := hgg
    have h2 : Nat.gcd (idExp ⟨g, hg⟩) ((Fintype.card K - 1) / g) ∣
        Nat.gcd g ((Fintype.card K - 1) / g) :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
    rw [hcop] at h2
    exact Nat.dvd_one.mp h2
  have hmod : idExp ⟨g, hg⟩ * idExp ⟨g, hg⟩ ≡ idExp ⟨g, hg⟩ * 1
      [MOD (Fintype.card K - 1) / g] := by
    rw [mul_one]
    exact hidem.of_dvd (Nat.div_dvd_of_dvd hgm)
  have hcop' : ((Fintype.card K - 1) / g).gcd (idExp ⟨g, hg⟩) = 1 := by
    rw [Nat.gcd_comm]; exact hcd
  exact Nat.ModEq.cancel_left_of_coprime hcop' hmod

/-- **幂等指数的乘法吸收**：`gcd(r, m) = g` ⟹
`e·r ≡ r (mod m)`——CRT 合流：`mod g` 两边皆 `0`
（`g | e`、`g | r`），`mod m/g` 由 `e ≡ 1`。 -/
theorem idExp_mul_modEq {g r : ℕ} (hg : g ∈ hallDivisors (K := K))
    (hrg : r.gcd (Fintype.card K - 1) = g) :
    idExp ⟨g, hg⟩ * r ≡ r [MOD Fintype.card K - 1] := by
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hg
  have hge : g ∣ idExp ⟨g, hg⟩ := by
    have h1 : Nat.gcd (idExp ⟨g, hg⟩) (Fintype.card K - 1) ∣
        idExp ⟨g, hg⟩ := Nat.gcd_dvd_left _ _
    rwa [(idExp_spec ⟨g, hg⟩).2.1] at h1
  have hgr : g ∣ r := hrg ▸ Nat.gcd_dvd_left _ _
  have hmodg : idExp ⟨g, hg⟩ * r ≡ r [MOD g] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hge r)).trans
      (Nat.modEq_zero_iff_dvd.mpr hgr).symm
  have hmodk : idExp ⟨g, hg⟩ * r ≡ r
      [MOD (Fintype.card K - 1) / g] := by
    have h := (idExp_modEq_one hg).mul_right r
    rwa [one_mul] at h
  have h := (Nat.modEq_and_modEq_iff_modEq_mul
    (m := g) (n := (Fintype.card K - 1) / g)
    (a := idExp ⟨g, hg⟩ * r) (b := r) hcop).mp ⟨hmodg, hmodk⟩
  rwa [Nat.mul_div_cancel' hgm] at h

omit [Fintype K] in
/-- **互素阶元判等**：`w^p = w^q = 1`（`w ≠ 0`，
`gcd p q = 1`）⟹ `w = 1`——`orderOf w | gcd p q = 1`。 -/
theorem eq_one_of_pow_eq_one_coprime {w : K} (hw : w ≠ 0) {p q : ℕ}
    (hp : w ^ p = 1) (hq : w ^ q = 1) (h : Nat.gcd p q = 1) :
    w = 1 := by
  have hwu : (Units.mk0 w hw : Kˣ) ^ p = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hp
  have hqu : (Units.mk0 w hw : Kˣ) ^ q = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hq
  have h1 : orderOf (Units.mk0 w hw) ∣ Nat.gcd p q :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hwu)
      (orderOf_dvd_of_pow_eq_one hqu)
  rw [h] at h1
  have hord : orderOf (Units.mk0 w hw) = 1 := Nat.dvd_one.mp h1
  have hw' : (Units.mk0 w hw : Kˣ) = 1 := orderOf_eq_one_iff.mp hord
  have hv := congrArg Units.val hw'
  rwa [Units.val_mk0, Units.val_one] at hv

/-- **幂等矫正系数**：`d = c·(c^e)⁻¹` 满足 `d^e = 1`——
`d^e = c^e·(c^{e²})⁻¹`，而 `e² ≡ e (mod ord c)` 给
`c^{e²} = c^e`。 -/
theorem idExp_coeff_one {c : K} (hc : c ≠ 0) {g : ℕ}
    (hg : g ∈ hallDivisors (K := K)) :
    (c * (c ^ idExp ⟨g, hg⟩)⁻¹) ^ idExp ⟨g, hg⟩ = 1 := by
  obtain ⟨hge, hgg, hidem⟩ := idExp_spec ⟨g, hg⟩
  have hord : orderOf (Units.mk0 c hc) ∣ Fintype.card K - 1 := by
    have h := orderOf_dvd_natCard (Units.mk0 c hc)
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
  have hmod : idExp ⟨g, hg⟩ * idExp ⟨g, hg⟩ ≡ idExp ⟨g, hg⟩
      [MOD orderOf (Units.mk0 c hc)] :=
    hidem.of_dvd hord
  have hpowK : c ^ (idExp ⟨g, hg⟩ * idExp ⟨g, hg⟩) =
      c ^ idExp ⟨g, hg⟩ := by
    have h := congrArg Units.val
      ((pow_eq_pow_iff_modEq).mpr hmod :
        (Units.mk0 c hc : Kˣ) ^ (idExp ⟨g, hg⟩ * idExp ⟨g, hg⟩) =
          (Units.mk0 c hc) ^ idExp ⟨g, hg⟩)
    rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  rw [mul_pow, inv_pow, ← pow_mul, hpowK]
  exact mul_inv_cancel₀ (pow_ne_zero _ hc)

/-- **矫正因子在幂次像中**：`(c^e)⁻¹ = t^a`——`g | e` 给
`c^e = (c^{e/g})^g`，取逆后 `pow_image_iff_gcd_image`
从 `g` 次幂桥到 `a` 次幂。 -/
theorem pow_idExp_inv_image {a : ℕ} (ha : 1 ≤ a) {c : K} (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    ∃ t : K, t ≠ 0 ∧
      (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ = t ^ a := by
  have hge : a.gcd (Fintype.card K - 1) ∣
      idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ := by
    have h1 : Nat.gcd (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
        (Fintype.card K - 1) ∣
        idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ :=
      Nat.gcd_dvd_left _ _
    rwa [(idExp_spec ⟨a.gcd (Fintype.card K - 1), hHall⟩).2.1] at h1
  obtain ⟨k, hk⟩ := hge
  apply (pow_image_iff_gcd_image ha
    ((c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)).mpr
  refine ⟨(c ^ k)⁻¹, inv_ne_zero (pow_ne_zero k hc), ?_⟩
  rw [inv_pow, ← pow_mul, mul_comm k, ← hk]

                                          
                                         
                                        
def hClassCarrier (a : ℕ) (c : K) : Set
    ↥(quotientSemigroup (monomialFamily (K := K))) :=
  {q | ∃ r : ℕ, ∃ u : K, 1 ≤ r ∧ u ≠ 0 ∧
      r.gcd (Fintype.card K - 1) = a.gcd (Fintype.card K - 1) ∧
      (∃ t : K, t ≠ 0 ∧ u = c * t ^ a) ∧
      q = ⟨(monoFc r u : EvalQuotient K), monoClass_mem⟩}

/-- **H-类的幂等单位元**（商半群层）：`⟦c·(c^e)⁻¹·X^e⟧`，
`e` 为 `gcd(a,m)` 的典范幂等指数。 -/
noncomputable def hClassOne (a : ℕ) (c : K)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    ↥(quotientSemigroup (monomialFamily (K := K))) :=
  ⟨(monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
      (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
    : EvalQuotient K), monoClass_mem⟩

/-- **单位元属 H-类**：`hClassOne` 在 `⟦cX^a⟧` 的
H-类内——指数 `gcd(e,m) = g`，系数 `d = c·t^a`。 -/
theorem hClassOne_mem {a : ℕ} {c : K} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    hClassOne a c hHall ∈ hClassCarrier (K := K) a c := by
  obtain ⟨he1, hge, hidem⟩ :=
    idExp_spec ⟨a.gcd (Fintype.card K - 1), hHall⟩
  have hd : c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ ≠ 0 :=
    mul_ne_zero hc (inv_ne_zero (pow_ne_zero _ hc))
  refine ⟨idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩,
    c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹,
    he1, hd, hge, ?_, rfl⟩
  obtain ⟨t, ht, hta⟩ := pow_idExp_inv_image ha hc hHall
  exact ⟨t, ht, by rw [hta]⟩

/-- **单位元幂等**：`hClassOne² = hClassOne`——`e² ≡ e` 与
`d^e = 1` 经双坐标判据。 -/
theorem hClassOne_idem {a : ℕ} {c : K} (_ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    hClassOne a c hHall * hClassOne a c hHall =
      hClassOne a c hHall := by
  obtain ⟨he1, hge, hidem⟩ :=
    idExp_spec ⟨a.gcd (Fintype.card K - 1), hHall⟩
  have hd1 : (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) ^
      idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ = 1 :=
    idExp_coeff_one hc hHall
  apply Subtype.ext
  show (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
      (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
    : EvalQuotient K) *
      (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
        (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
      : EvalQuotient K) =
      (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
        (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
      : EvalQuotient K)
  rw [ff_monomial_quotient_mul]
  exact (ff_monomial_quotient_iff (Nat.mul_le_mul he1 he1) he1).mpr
    ⟨by rw [hd1, mul_one], fun _ => hidem⟩

/-- **正则 H-类含幂等元**：`hClassOne` 即见证。 -/
theorem hClass_idempotent_mem {a : ℕ} {c : K} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    ∃ x : ↥(quotientSemigroup (monomialFamily (K := K))),
      x * x = x ∧ x ∈ hClassCarrier (K := K) a c :=
  ⟨hClassOne a c hHall, hClassOne_idem ha hc hHall,
    hClassOne_mem ha hc hHall⟩

/-- **同 H-类幂等元唯一**：`x, y` 幂等且同 H-类 ⟹ `x = y`
——指数 CRT 唯一（`r ≡ s mod m`），系数差 `v·u⁻¹` 同时
满足 `g` 次与 `m/g` 次幂等于 1，互素阶判等给 `v = u`。 -/
theorem hClass_idempotent_unique {a : ℕ} {c : K} (_ha : 1 ≤ a)
    (_hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    {x y : ↥(quotientSemigroup (monomialFamily (K := K)))}
    (hx : x ∈ hClassCarrier (K := K) a c)
    (hy : y ∈ hClassCarrier (K := K) a c)
    (hxi : x * x = x) (hyi : y * y = y) : x = y := by
  obtain ⟨r, u, hr, hu, hgr, ⟨tu, htu, hut⟩, rfl⟩ := hx
  obtain ⟨s, v, hs, hv, hgs, ⟨tv, htv, hvt⟩, rfl⟩ := hy
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hHall
  have hxi' : (monoFc r u : EvalQuotient K) * (monoFc r u) =
      (monoFc r u : EvalQuotient K) := congrArg Subtype.val hxi
  have hyi' : (monoFc s v : EvalQuotient K) * (monoFc s v) =
      (monoFc s v : EvalQuotient K) := congrArg Subtype.val hyi
  obtain ⟨hr2, hur⟩ := (monomial_pos_idempotent_iff hr hu).mp hxi'
  obtain ⟨hs2, hvs⟩ := (monomial_pos_idempotent_iff hs hv).mp hyi'
  -- 指数唯一：r ≡ s (mod m)
  have hrs : r ≡ s [MOD Fintype.card K - 1] :=
    idempotent_exponent_unique hr hs hgr hgs hr2 hs2 hcop
  have hvm : v ^ (Fintype.card K - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one v hv
  have hum : u ^ (Fintype.card K - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one u hu
  -- v^g = u^g = 1：ord | s, m → ord | g
  have hvg : v ^ (a.gcd (Fintype.card K - 1)) = 1 := by
    have h1 : orderOf (Units.mk0 v hv) ∣
        Nat.gcd s (Fintype.card K - 1) := by
      apply Nat.dvd_gcd
      · apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0]
        exact hvs
      · apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0]
        exact hvm
    rw [hgs] at h1
    have h2 : (Units.mk0 v hv : Kˣ) ^ (a.gcd (Fintype.card K - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h1
    have h3 := congrArg Units.val h2
    rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at h3
  have hug : u ^ (a.gcd (Fintype.card K - 1)) = 1 := by
    have h1 : orderOf (Units.mk0 u hu) ∣
        Nat.gcd r (Fintype.card K - 1) := by
      apply Nat.dvd_gcd
      · apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0]
        exact hur
      · apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0]
        exact hum
    rw [hgr] at h1
    have h2 : (Units.mk0 u hu : Kˣ) ^ (a.gcd (Fintype.card K - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h1
    have h3 := congrArg Units.val h2
    rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at h3
  -- w = v·u⁻¹ 满足 w^g = 1 且 w^{m/g} = 1
  have hw : v * u⁻¹ ≠ 0 := mul_ne_zero hv (inv_ne_zero hu)
  have hwg : (v * u⁻¹) ^ (a.gcd (Fintype.card K - 1)) = 1 := by
    rw [mul_pow, inv_pow, hvg, hug, inv_one, mul_one]
  have hwk : (v * u⁻¹) ^
      ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) = 1 := by
    have hw_eq : v * u⁻¹ = (tv * tu⁻¹) ^ a := by
      rw [hvt, hut, mul_pow, inv_pow]
      field_simp
    rw [hw_eq, ← pow_mul]
    have hga : a.gcd (Fintype.card K - 1) ∣ a := Nat.gcd_dvd_left a _
    have hkey : a * ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) =
        (a / a.gcd (Fintype.card K - 1)) * (Fintype.card K - 1) := by
      conv_lhs => arg 1; rw [show a = a.gcd (Fintype.card K - 1) *
          (a / a.gcd (Fintype.card K - 1)) from
          (Nat.div_mul_cancel hga).symm.trans (mul_comm _ _)]
      rw [mul_assoc, mul_left_comm _ _ _, Nat.mul_div_cancel' hgm]
    rw [hkey, pow_mul]
    exact FiniteField.pow_card_sub_one_eq_one _ (pow_ne_zero _
      (mul_ne_zero htv (inv_ne_zero htu)))
  have hcd : Nat.gcd (a.gcd (Fintype.card K - 1))
      ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) = 1 := hcop
  have hw1 : v * u⁻¹ = 1 :=
    eq_one_of_pow_eq_one_coprime hw hwg hwk hcd
  have huv : u = v := (eq_of_mul_inv_eq_one hw1).symm
  apply Subtype.ext
  show (monoFc r u : EvalQuotient K) = (monoFc s v)
  exact (ff_monomial_quotient_iff hr hs).mpr ⟨huv, fun _ => hrs⟩

/-- **H-类乘法封闭**：`x, y ∈ H(⟦cX^a⟧)` ⟹ `x·y ∈ H`——
指数 `gcd(r·s, m) = g`（CRT 分量各互素），系数
`u·v^r = c·(tu·sc·tv^r)^a`（`c^r = sc^a` 因 `g | r`）。 -/
theorem hClass_mul_mem {a : ℕ} {c : K} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    {x y : ↥(quotientSemigroup (monomialFamily (K := K)))}
    (hx : x ∈ hClassCarrier (K := K) a c)
    (hy : y ∈ hClassCarrier (K := K) a c) :
    x * y ∈ hClassCarrier (K := K) a c := by
  obtain ⟨r, u, hr, hu, hgr, ⟨tu, htu, hut⟩, rfl⟩ := hx
  obtain ⟨s, v, hs, hv, hgs, ⟨tv, htv, hvt⟩, rfl⟩ := hy
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hHall
  -- gcd(r·s, m) = g
  have hgrs : (r * s).gcd (Fintype.card K - 1) =
      a.gcd (Fintype.card K - 1) := by
    have hcop_r : Nat.Coprime (r / a.gcd (Fintype.card K - 1))
        ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) := by
      have h := Nat.coprime_div_gcd_div_gcd
        (m := r) (n := Fintype.card K - 1)
        (Nat.gcd_pos_of_pos_right _ (by
          have := Fintype.one_lt_card (α := K); omega))
      rwa [hgr] at h
    have hcop_s : Nat.Coprime s
        ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) := by
      have h1 : Nat.gcd s ((Fintype.card K - 1) /
          a.gcd (Fintype.card K - 1)) ∣
          a.gcd (Fintype.card K - 1) := by
        calc Nat.gcd s ((Fintype.card K - 1) /
            a.gcd (Fintype.card K - 1))
            ∣ Nat.gcd s (Fintype.card K - 1) :=
            Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd hgm))
          _ = a.gcd (Fintype.card K - 1) := hgs
      have h2 : Nat.gcd s ((Fintype.card K - 1) /
          a.gcd (Fintype.card K - 1)) ∣ Nat.gcd
            (a.gcd (Fintype.card K - 1))
            ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) :=
        Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
      rw [hcop] at h2
      rw [Nat.Coprime]
      exact Nat.dvd_one.mp h2
    have hcop2 : Nat.gcd ((r / a.gcd (Fintype.card K - 1)) * s)
        ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) = 1 :=
      (hcop_r.symm.mul_right hcop_s.symm).symm
    have hgr_dvd : a.gcd (Fintype.card K - 1) ∣ r :=
      hgr ▸ Nat.gcd_dvd_left _ _
    have h1 : r * s = a.gcd (Fintype.card K - 1) *
        ((r / a.gcd (Fintype.card K - 1)) * s) := by
      conv_lhs => rw [← Nat.div_mul_cancel hgr_dvd]
      rw [mul_comm (r / a.gcd (Fintype.card K - 1)), mul_assoc]
    have h2 := Nat.mul_div_cancel' hgm
    have h3 := Nat.gcd_mul_left (a.gcd (Fintype.card K - 1))
      ((r / a.gcd (Fintype.card K - 1)) * s)
      ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))
    rw [hcop2, mul_one] at h3
    rw [h2, ← h1] at h3
    exact h3
  -- 系数：u·v^r = c·T^a
  have hcoef : ∃ T : K, T ≠ 0 ∧ u * v ^ r = c * T ^ a := by
    have hcr : ∃ sc : K, sc ≠ 0 ∧
        c ^ r = sc ^ (a.gcd (Fintype.card K - 1)) := by
      have hgr_dvd : a.gcd (Fintype.card K - 1) ∣ r :=
        hgr ▸ Nat.gcd_dvd_left _ _
      refine ⟨c ^ (r / a.gcd (Fintype.card K - 1)),
        pow_ne_zero _ hc, ?_⟩
      rw [← pow_mul, Nat.div_mul_cancel hgr_dvd]
    obtain ⟨sc, hsc, hsca⟩ := hcr
    obtain ⟨sca, hsca', hsca''⟩ :=
      (pow_image_iff_gcd_image ha (c ^ r)).mpr ⟨sc, hsc, hsca⟩
    refine ⟨tu * sca * tv ^ r,
      mul_ne_zero (mul_ne_zero htu hsca') (pow_ne_zero _ htv), ?_⟩
    rw [hut, hvt, mul_pow, hsca'', mul_pow, mul_pow]
    ring
  have hrs1 : 1 ≤ r * s := by
    have h := Nat.mul_le_mul hr hs; omega
  refine ⟨r * s, u * v ^ r, hrs1,
    mul_ne_zero hu (pow_ne_zero _ hv), hgrs, hcoef, ?_⟩
  apply Subtype.ext
  show (monoFc r u : EvalQuotient K) * (monoFc s v) =
    (monoFc (r * s) (u * v ^ r) : EvalQuotient K)
  exact ff_monomial_quotient_mul

/-- **H-类左单位元**：`⟦dX^e⟧·⟦uX^r⟧ = ⟦uX^r⟧`——系数
`d·u^e = c·(c^e)⁻¹·c^e·t^a = c·t^a = u`（`ae ≡ a` 给
`t^{ae} = t^a`），指数 `er ≡ r`。 -/
theorem hClass_one_mul {a : ℕ} {c : K} (_ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    {r : ℕ} {u : K} (hr : 1 ≤ r) (_hu : u ≠ 0)
    (hgr : r.gcd (Fintype.card K - 1) = a.gcd (Fintype.card K - 1))
    (huc : ∃ t : K, t ≠ 0 ∧ u = c * t ^ a) :
    (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
        (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
      : EvalQuotient K) * (monoFc r u : EvalQuotient K) =
      (monoFc r u : EvalQuotient K) := by
  obtain ⟨he1, hge, hidem⟩ :=
    idExp_spec ⟨a.gcd (Fintype.card K - 1), hHall⟩
  obtain ⟨t, ht, hut⟩ := huc
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hHall
  -- a·e ≡ a (mod m)
  have hga : a.gcd (Fintype.card K - 1) ∣ a := Nat.gcd_dvd_left a _
  have hae : a * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ ≡ a
      [MOD Fintype.card K - 1] := by
    have h1 : a * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ ≡ a
        [MOD a.gcd (Fintype.card K - 1)] :=
      (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left hga _)).trans
        (Nat.modEq_zero_iff_dvd.mpr hga).symm
    have h2 : a * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ ≡ a
        [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] := by
      have hh := (idExp_modEq_one hHall).mul_left a
      rwa [mul_one] at hh
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul
      (m := a.gcd (Fintype.card K - 1))
      (n := (Fintype.card K - 1) / a.gcd (Fintype.card K - 1))
      (a := a * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
      (b := a) hcop).mp ⟨h1, h2⟩
    rwa [Nat.mul_div_cancel' hgm] at h3
  -- t^{ae} = t^a
  have hord : orderOf (Units.mk0 t ht) ∣ Fintype.card K - 1 := by
    have h := orderOf_dvd_natCard (Units.mk0 t ht)
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
  have htae : t ^ (a * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩) =
      t ^ a := by
    have h := congrArg Units.val ((pow_eq_pow_iff_modEq).mpr
      (hae.of_dvd hord) :
      (Units.mk0 t ht : Kˣ) ^
        (a * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩) =
          (Units.mk0 t ht) ^ a)
    rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  -- d·u^e = u
  have hcoef : c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ *
      u ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ = u := by
    rw [hut, mul_pow, ← pow_mul, htae]
    calc c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ *
          (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ * t ^ a)
        = c * ((c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ *
            c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩) * t ^ a := by
          ring
      _ = c * t ^ a := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ hc), mul_one]
  rw [ff_monomial_quotient_mul]
  exact (ff_monomial_quotient_iff
    (Nat.mul_le_mul he1 hr) hr).mpr
    ⟨by rw [hcoef, hut], fun _ => idExp_mul_modEq hHall hgr⟩

/-- **H-类右单位元**：`⟦uX^r⟧·⟦dX^e⟧ = ⟦uX^r⟧`——系数
`u·d^r`，而 `d^r = c^r·(c^{er})⁻¹ = 1`（`er ≡ r` 给
`c^{er} = c^r`）。 -/
theorem hClass_mul_one {a : ℕ} {c : K} (_ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    {r : ℕ} {u : K} (hr : 1 ≤ r) (_hu : u ≠ 0)
    (hgr : r.gcd (Fintype.card K - 1) = a.gcd (Fintype.card K - 1))
    (huc : ∃ t : K, t ≠ 0 ∧ u = c * t ^ a) :
    (monoFc r u : EvalQuotient K) *
      (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
        (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
      : EvalQuotient K) = (monoFc r u : EvalQuotient K) := by
  obtain ⟨he1, hge, hidem⟩ :=
    idExp_spec ⟨a.gcd (Fintype.card K - 1), hHall⟩
  obtain ⟨t, ht, hut⟩ := huc
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hHall
  have her : idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ * r ≡ r
      [MOD Fintype.card K - 1] := idExp_mul_modEq hHall hgr
  have hord : orderOf (Units.mk0 c hc) ∣ Fintype.card K - 1 := by
    have h := orderOf_dvd_natCard (Units.mk0 c hc)
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
  have hcer : c ^ (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ * r) =
      c ^ r := by
    have h := congrArg Units.val ((pow_eq_pow_iff_modEq).mpr
      (her.of_dvd hord) :
      (Units.mk0 c hc : Kˣ) ^
        (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ * r) =
          (Units.mk0 c hc) ^ r)
    rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  -- d^r = 1
  have hdr : (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) ^ r
      = 1 := by
    rw [mul_pow, inv_pow, ← pow_mul, hcer]
    exact mul_inv_cancel₀ (pow_ne_zero _ hc)
  rw [ff_monomial_quotient_mul]
  have hre : r * idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ ≡ r
      [MOD Fintype.card K - 1] := by
    rw [mul_comm]; exact her
  exact (ff_monomial_quotient_iff (Nat.mul_le_mul hr he1) hr).mpr
    ⟨by rw [hdr, mul_one], fun _ => hre⟩

/-- **H-类逆元存在**：`⟦uX^r⟧` 的左逆 `⟦vX^s⟧`——
`s` 由 CRT 解出（`s ≡ 0 mod g`、`s·r ≡ 1 mod m/g`，故
`s·r ≡ e mod m`），`v = d·(u^s)⁻¹` 自动落在 `c·H_a`。 -/
theorem hClass_inv_exists {a : ℕ} {c : K} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    {x : ↥(quotientSemigroup (monomialFamily (K := K)))}
    (hx : x ∈ hClassCarrier (K := K) a c) :
    ∃ y : ↥(quotientSemigroup (monomialFamily (K := K))),
      y ∈ hClassCarrier (K := K) a c ∧ y * x = hClassOne a c hHall := by
  obtain ⟨r, u, hr, hu, hgr, ⟨t₀, ht₀, hut⟩, rfl⟩ := hx
  obtain ⟨he1, hge, hidem⟩ :=
    idExp_spec ⟨a.gcd (Fintype.card K - 1), hHall⟩
  obtain ⟨hgm, hcop⟩ := mem_hallDivisors.mp hHall
  have hN : 1 < Fintype.card K := Fintype.one_lt_card
  -- s₀·r ≡ 1 (mod m/g)：gcd(r, m/g) = 1 给可解性
  have hcop_r : Nat.gcd r ((Fintype.card K - 1) /
      a.gcd (Fintype.card K - 1)) = 1 := by
    have h1 : Nat.gcd r ((Fintype.card K - 1) /
        a.gcd (Fintype.card K - 1)) ∣ a.gcd (Fintype.card K - 1) := by
      calc Nat.gcd r ((Fintype.card K - 1) /
          a.gcd (Fintype.card K - 1))
          ∣ Nat.gcd r (Fintype.card K - 1) :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd hgm))
        _ = a.gcd (Fintype.card K - 1) := hgr
    have h2 : Nat.gcd r ((Fintype.card K - 1) /
        a.gcd (Fintype.card K - 1)) ∣
        Nat.gcd (a.gcd (Fintype.card K - 1))
          ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1)) :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
    rw [hcop] at h2
    exact Nat.dvd_one.mp h2
  have hm' : 1 ≤ (Fintype.card K - 1) / a.gcd (Fintype.card K - 1) := by
    have hd : 0 < (Fintype.card K - 1) / a.gcd (Fintype.card K - 1) :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hgm)
        (Nat.gcd_pos_of_pos_right _ (by omega))
    omega
  obtain ⟨s₀, hs₀1, hs₀⟩ := modEq_mul_solvable_of_gcd_dvd
    (a := r) (b := 1) (m := (Fintype.card K - 1) /
      a.gcd (Fintype.card K - 1))
    hm' (by rw [hcop_r])
  -- hs₀ : 1 ≡ r * s₀ [MOD m/g] → s₀·r ≡ 1
  have hs₀' : s₀ * r ≡ 1
      [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] := by
    rw [mul_comm]
    exact hs₀.symm
  -- CRT：s ≡ 0 (mod g)，s ≡ s₀ (mod m/g)
  obtain ⟨s₁, hs₁g, hs₁k⟩ := Nat.chineseRemainder hcop 0 s₀
  -- 退化修正：s₁ = 0 ⟹ m/g = 1，取 s = m
  by_cases hs1 : s₁ = 0
  · -- m/g = 1 情形：g = m，s := m
    have hk1 : (Fintype.card K - 1) / a.gcd (Fintype.card K - 1) = 1 := by
      have h0 : (0 : ℕ) ≡ 1
          [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] := by
        have h1 : s₁ * r ≡ 1
            [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] :=
          (hs₁k.mul_right r).trans hs₀'
        rwa [hs1, zero_mul] at h1
      have h2 : (Fintype.card K - 1) / a.gcd (Fintype.card K - 1) ∣ 1 :=
        Nat.modEq_zero_iff_dvd.mp h0.symm
      exact Nat.dvd_one.mp h2
    have hgm' : a.gcd (Fintype.card K - 1) = Fintype.card K - 1 := by
      have h := Nat.mul_div_cancel' hgm
      rw [hk1, mul_one] at h
      exact h
    refine ⟨⟨(monoFc (Fintype.card K - 1)
        ((c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
          (u ^ (Fintype.card K - 1))⁻¹) : EvalQuotient K),
        monoClass_mem⟩, ?_, ?_⟩
    · refine ⟨Fintype.card K - 1,
        (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
          (u ^ (Fintype.card K - 1))⁻¹,
        by omega, ?_, ?_, ?_, rfl⟩
      · exact mul_ne_zero
          (mul_ne_zero hc (inv_ne_zero (pow_ne_zero _ hc)))
          (inv_ne_zero (pow_ne_zero _ hu))
      · rw [hgm']
        exact Nat.gcd_self _
      · -- v = d·(u^m)⁻¹ = c·(c^e)⁻¹（u^m = 1）
        have hvm : u ^ (Fintype.card K - 1) = 1 :=
          FiniteField.pow_card_sub_one_eq_one u hu
        obtain ⟨te, hte, htea⟩ := pow_idExp_inv_image ha hc hHall
        refine ⟨te, hte, ?_⟩
        rw [hvm, inv_one, mul_one, htea]
    · apply Subtype.ext
      show (monoFc (Fintype.card K - 1)
          ((c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
            (u ^ (Fintype.card K - 1))⁻¹) : EvalQuotient K) *
          (monoFc r u) =
          (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
            (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
          : EvalQuotient K)
      rw [ff_monomial_quotient_mul]
      have hme : Fintype.card K - 1 ∣
          idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ := by
        have hge' : Nat.gcd (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
            (Fintype.card K - 1) = Fintype.card K - 1 := hge.trans hgm'
        have h1 : Nat.gcd (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
            (Fintype.card K - 1) ∣
            idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ :=
          Nat.gcd_dvd_left _ _
        rwa [hge'] at h1
      have hsr : (Fintype.card K - 1) * r ≡
          idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩
          [MOD Fintype.card K - 1] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
          (Nat.modEq_zero_iff_dvd.mpr hme).symm
      have hcoef : (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
          (u ^ (Fintype.card K - 1))⁻¹ * u ^ (Fintype.card K - 1) =
          c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu), mul_one]
      have hmr : 1 ≤ (Fintype.card K - 1) * r := by
        have hle := Nat.mul_le_mul (show 1 ≤ Fintype.card K - 1
          from by omega) hr
        omega
      exact (ff_monomial_quotient_iff hmr he1).mpr
        ⟨hcoef, fun _ => hsr⟩
  · -- 一般情形：s := s₁ ≥ 1
    have hs1' : 1 ≤ s₁ := Nat.pos_of_ne_zero hs1
    -- gcd(s₁, m) = g：s ≡ 0 mod g 且 s 与 m/g 互素
    have hsg : s₁.gcd (Fintype.card K - 1) =
        a.gcd (Fintype.card K - 1) := by
      have hgs : a.gcd (Fintype.card K - 1) ∣ s₁ :=
        Nat.modEq_zero_iff_dvd.mp hs₁g
      -- gcd(s₁, m/g) = gcd(s₀, m/g) = 1
      have hcop_s : Nat.gcd s₁ ((Fintype.card K - 1) /
          a.gcd (Fintype.card K - 1)) = 1 := by
        have hgcd : s₁.gcd ((Fintype.card K - 1) /
            a.gcd (Fintype.card K - 1)) =
            s₀.gcd ((Fintype.card K - 1) /
            a.gcd (Fintype.card K - 1)) := by
          apply Nat.dvd_antisymm
          · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
            apply Nat.modEq_zero_iff_dvd.mp
            have h1 : s₁ ≡ s₀ [MOD Nat.gcd s₁
                ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))] :=
              hs₁k.of_dvd (Nat.gcd_dvd_right _ _)
            have h2 : s₁ ≡ 0 [MOD Nat.gcd s₁
                ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))] :=
              Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
            exact h1.symm.trans h2
          · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
            apply Nat.modEq_zero_iff_dvd.mp
            have h1 : s₀ ≡ s₁ [MOD Nat.gcd s₀
                ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))] :=
              hs₁k.symm.of_dvd (Nat.gcd_dvd_right _ _)
            have h2 : s₀ ≡ 0 [MOD Nat.gcd s₀
                ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))] :=
              Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)
            exact h1.symm.trans h2
        -- gcd(s₀, m/g) | 1（s₀·r ≡ 1 的因子判别）
        have hs0d : s₀.gcd ((Fintype.card K - 1) /
            a.gcd (Fintype.card K - 1)) ∣ 1 := by
          have hdvd : s₀.gcd ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1)) ∣ s₀ * r :=
            (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
          have h3 : s₀ * r ≡ 0 [MOD s₀.gcd ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1))] :=
            Nat.modEq_zero_iff_dvd.mpr hdvd
          have h4 : s₀ * r ≡ 1 [MOD s₀.gcd ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1))] :=
            hs₀'.of_dvd (Nat.gcd_dvd_right _ _)
          have h5 : (0 : ℕ) ≡ 1 [MOD s₀.gcd ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1))] := h3.symm.trans h4
          exact Nat.modEq_zero_iff_dvd.mp h5.symm
        rw [hgcd]
        exact Nat.dvd_one.mp hs0d
      -- s₁ = g·σ，gcd(s₁,m) = g·gcd(σ, m/g) = g
      obtain ⟨σ, hσ⟩ := hgs
      have hco : Nat.gcd σ ((Fintype.card K - 1) /
          a.gcd (Fintype.card K - 1)) = 1 := by
        have hdvd : Nat.gcd σ ((Fintype.card K - 1) /
            a.gcd (Fintype.card K - 1)) ∣
            Nat.gcd s₁ ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1)) := by
          apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
          calc Nat.gcd σ ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1)) ∣ σ := Nat.gcd_dvd_left _ _
            _ ∣ a.gcd (Fintype.card K - 1) * σ :=
              ⟨a.gcd (Fintype.card K - 1), mul_comm _ _⟩
            _ = s₁ := hσ.symm
        rw [hcop_s] at hdvd
        exact Nat.dvd_one.mp hdvd
      calc s₁.gcd (Fintype.card K - 1)
          = (a.gcd (Fintype.card K - 1) * σ).gcd
              (a.gcd (Fintype.card K - 1) *
              ((Fintype.card K - 1) / a.gcd (Fintype.card K - 1))) := by
            rw [← hσ, Nat.mul_div_cancel' hgm]
        _ = a.gcd (Fintype.card K - 1) *
            Nat.gcd σ ((Fintype.card K - 1) /
              a.gcd (Fintype.card K - 1)) := Nat.gcd_mul_left _ _ _
        _ = a.gcd (Fintype.card K - 1) := by rw [hco, mul_one]
    -- s₁·r ≡ e (mod m)
    have hsr : s₁ * r ≡ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩
        [MOD Fintype.card K - 1] := by
      have h1 : s₁ * r ≡ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩
          [MOD a.gcd (Fintype.card K - 1)] := by
        have h2 : s₁ * r ≡ 0 [MOD a.gcd (Fintype.card K - 1)] :=
          Nat.modEq_zero_iff_dvd.mpr
            (dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hs₁g) _)
        have h3 : idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ ≡ 0
            [MOD a.gcd (Fintype.card K - 1)] := by
          have hdvd : a.gcd (Fintype.card K - 1) ∣
              idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ := by
            have hd : Nat.gcd (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
                (Fintype.card K - 1) ∣
                idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ :=
              Nat.gcd_dvd_left _ _
            rwa [hge] at hd
          exact Nat.modEq_zero_iff_dvd.mpr hdvd
        exact h2.trans h3.symm
      have h4 : s₁ * r ≡ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩
          [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] := by
        have h5 : s₁ * r ≡ 1
            [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] :=
          (hs₁k.mul_right r).trans hs₀'
        have h6 : idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩ ≡ 1
            [MOD (Fintype.card K - 1) / a.gcd (Fintype.card K - 1)] :=
          idExp_modEq_one hHall
        exact h5.trans h6.symm
      have h7 := (Nat.modEq_and_modEq_iff_modEq_mul
        (m := a.gcd (Fintype.card K - 1))
        (n := (Fintype.card K - 1) / a.gcd (Fintype.card K - 1))
        (a := s₁ * r)
        (b := idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩) hcop).mp ⟨h1, h4⟩
      rwa [Nat.mul_div_cancel' hgm] at h7
    -- v = d·(u^{s₁})⁻¹ ∈ c·H_a
    have hv : (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
        (u ^ s₁)⁻¹ ≠ 0 := mul_ne_zero
      (mul_ne_zero hc (inv_ne_zero (pow_ne_zero _ hc)))
      (inv_ne_zero (pow_ne_zero _ hu))
    have hvcoset : ∃ t : K, t ≠ 0 ∧
        (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
          (u ^ s₁)⁻¹ = c * t ^ a := by
      obtain ⟨te, hte, htea⟩ := pow_idExp_inv_image ha hc hHall
      have hus : ∃ t : K, t ≠ 0 ∧ u ^ s₁ = t ^ a := by
        have hcs : ∃ t : K, t ≠ 0 ∧ c ^ s₁ = t ^ a := by
          have hgs : a.gcd (Fintype.card K - 1) ∣ s₁ :=
            Nat.modEq_zero_iff_dvd.mp hs₁g
          apply (pow_image_iff_gcd_image ha (c ^ s₁)).mpr
          refine ⟨c ^ (s₁ / a.gcd (Fintype.card K - 1)),
            pow_ne_zero _ hc, ?_⟩
          rw [← pow_mul, Nat.div_mul_cancel hgs]
        obtain ⟨tc, htc, htca⟩ := hcs
        rw [hut, mul_pow]
        refine ⟨tc * t₀ ^ s₁, mul_ne_zero htc (pow_ne_zero _ ht₀), ?_⟩
        rw [mul_pow, ← pow_mul, mul_comm a s₁, pow_mul, htca]
      obtain ⟨tu1, htu1, htu1a⟩ := hus
      obtain ⟨tui, htui, htuia⟩ := powImage_inv ⟨tu1, htu1, htu1a⟩
      obtain ⟨tf, htf, htfa⟩ := powImage_mul ⟨te, hte, htea⟩
        ⟨tui, htui, htuia⟩
      refine ⟨tf, htf, ?_⟩
      rw [← htfa]
      rw [mul_assoc]
    refine ⟨⟨(monoFc s₁
        ((c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
          (u ^ s₁)⁻¹) : EvalQuotient K), monoClass_mem⟩, ?_, ?_⟩
    · exact ⟨s₁, (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
        (u ^ s₁)⁻¹, hs1', hv, hsg, hvcoset, rfl⟩
    · apply Subtype.ext
      show (monoFc s₁
          ((c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
            (u ^ s₁)⁻¹) : EvalQuotient K) * (monoFc r u) =
          (monoFc (idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)
            (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹)
          : EvalQuotient K)
      rw [ff_monomial_quotient_mul]
      have hcoef : (c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹) *
          (u ^ s₁)⁻¹ * u ^ s₁ =
          c * (c ^ idExp ⟨a.gcd (Fintype.card K - 1), hHall⟩)⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu), mul_one]
      exact (ff_monomial_quotient_iff (Nat.mul_le_mul hs1' hr) he1).mpr
        ⟨hcoef, fun _ => hsr⟩

/-- **H-类逆元函数**：`hClass_inv_exists` 的选择封装。 -/
noncomputable def hClassInv {a : ℕ} {c : K} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    (x : ↥(hClassCarrier (K := K) a c)) :
    ↥(hClassCarrier (K := K) a c) :=
  ⟨Classical.choose (hClass_inv_exists ha hc hHall x.2),
    (Classical.choose_spec (hClass_inv_exists ha hc hHall x.2)).1⟩

/-- **逆元规格**：`(hClassInv x)·x = hClassOne`（商半群层）。 -/
theorem hClassInv_spec {a : ℕ} {c : K} (ha : 1 ≤ a) (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K))
    (x : ↥(hClassCarrier (K := K) a c)) :
    (hClassInv ha hc hHall x).1 * x.1 = hClassOne a c hHall :=
  (Classical.choose_spec (hClass_inv_exists ha hc hHall x.2)).2

/-- **正则 J-类的每个 H-类是群**：`hClassCarrier a c` 在商
半群乘法下构成群——单位元 `hClassOne = ⟦c·(c^e)⁻¹ X^e⟧`
（`e` 为 Hall 因子 `gcd(a,m)` 的典范幂等指数），封闭性、
双边单位元、逆元均由 CRT 构造性给出。 -/
@[instance_reducible]
noncomputable def hClassGroup {a : ℕ} {c : K} (ha : 1 ≤ a)
    (hc : c ≠ 0)
    (hHall : a.gcd (Fintype.card K - 1) ∈ hallDivisors (K := K)) :
    Group ↥(hClassCarrier (K := K) a c) where
  mul x y := ⟨x.1 * y.1, hClass_mul_mem ha hc hHall x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one := ⟨hClassOne a c hHall, hClassOne_mem ha hc hHall⟩
  one_mul x := by
    obtain ⟨w, hw⟩ := x
    obtain ⟨r, u, hr, hu, hgr, huc, rfl⟩ := hw
    apply Subtype.ext
    apply Subtype.ext
    exact hClass_one_mul ha hc hHall hr hu hgr huc
  mul_one x := by
    obtain ⟨w, hw⟩ := x
    obtain ⟨r, u, hr, hu, hgr, huc, rfl⟩ := hw
    apply Subtype.ext
    apply Subtype.ext
    exact hClass_mul_one ha hc hHall hr hu hgr huc
  inv := hClassInv ha hc hHall
  div x y := ⟨x.1 * (hClassInv ha hc hHall y).1,
    hClass_mul_mem ha hc hHall x.2 (hClassInv ha hc hHall y).2⟩
  div_eq_mul_inv x y := rfl
  inv_mul_cancel x := Subtype.ext (hClassInv_spec ha hc hHall x)

end Fugue
