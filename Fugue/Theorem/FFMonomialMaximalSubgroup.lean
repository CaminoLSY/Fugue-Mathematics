  
                                 

                                                     
                                              
                                         

                                            
         
                                                 

                                              
                                  
                                              

       

                                                        
                                                   
                                                        
                                       
                                                     
                                                            
                                                                                       
              
  

import Fugue.Theorem.FFMonomialGroupOrder
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type u_1} [Field K] [Fintype K]

noncomputable section

/-! ## 指数算术与 `ZMod` 单位桥 -/

omit [Field K] in
/-- `gcd(r,m) = g` 且 `gcd(g, m/g) = 1` 时 `gcd(r, m/g) = 1`。 -/
theorem coprime_div_of_gcd_eq {g r : ℕ} (hg : g ∣ Fintype.card K - 1)
    (hcop : Nat.Coprime g ((Fintype.card K - 1) / g))
    (hr : r.gcd (Fintype.card K - 1) = g) :
    Nat.Coprime r ((Fintype.card K - 1) / g) := by
  have h1 : Nat.gcd r ((Fintype.card K - 1) / g) ∣
      Nat.gcd r (Fintype.card K - 1) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd hg))
  have h2 : Nat.gcd r ((Fintype.card K - 1) / g) ∣
      (Fintype.card K - 1) / g := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd r ((Fintype.card K - 1) / g) ∣
      Nat.gcd g ((Fintype.card K - 1) / g) := Nat.dvd_gcd (hr ▸ h1) h2
  rw [Nat.coprime_iff_gcd_eq_one] at hcop
  rw [hcop] at h3
  exact Nat.dvd_one.mp h3

/-- **指数单位化**：`gcd(r,m) = g`（Hall）时 `r mod (m/g)` 提升为
`(Z/(m/g))ˣ` 的元素。 -/
noncomputable def expUnit {g r : ℕ} (hg : g ∈ hallDivisors (K := K))
    (hr : r.gcd (Fintype.card K - 1) = g) :
    (ZMod ((Fintype.card K - 1) / g))ˣ :=
  ZMod.unitOfCoprime r (coprime_div_of_gcd_eq (mem_hallDivisors.mp hg).1
    (mem_hallDivisors.mp hg).2 hr)

theorem expUnit_val {g r : ℕ} (hg : g ∈ hallDivisors (K := K))
    (hr : r.gcd (Fintype.card K - 1) = g) :
    (expUnit hg hr).val = (r : ZMod ((Fintype.card K - 1) / g)) :=
  ZMod.coe_unitOfCoprime r _

theorem expUnit_val_modEq {g r : ℕ} (hg : g ∈ hallDivisors (K := K))
    (hr : r.gcd (Fintype.card K - 1) = g) :
    ZMod.val (expUnit hg hr).val ≡ r [MOD (Fintype.card K - 1) / g] := by
  rw [expUnit_val, ZMod.val_natCast]
  exact Nat.mod_modEq _ _

/-- 幂次的模周期（一般 Monoid）：`x^n = 1` 且 `a ≡ b (mod n)`
时 `x^a = x^b`。 -/
theorem pow_eq_pow_of_modEq {M : Type*} [Monoid M] {x : M} {a b n : ℕ}
    (h : a ≡ b [MOD n]) (hx : x ^ n = 1) : x ^ a = x ^ b := by
  rcases le_total a b with hle | hge
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp h
    conv_rhs => rw [← Nat.sub_add_cancel hle, hk]
    rw [add_comm, pow_add, pow_mul, hx, one_pow, mul_one]
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hge).mp h.symm
    conv_lhs => rw [← Nat.sub_add_cancel hge, hk]
    rw [add_comm, pow_add, pow_mul, hx, one_pow, mul_one]

/-- **幂子群的指数整除 `m/g`**：`x = u^g ∈ H_g` 时
`x^{m/g} = u^{g·(m/g)} = u^m = 1`。 -/
theorem powRange_pow_card_eq_one {g : ℕ} (hgm : g ∣ Fintype.card K - 1)
    (x : ↥(powMonoidHom g : Kˣ →* Kˣ).range) :
    x ^ ((Fintype.card K - 1) / g) = 1 := by
  classical
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp x.2
  rw [powMonoidHom_apply] at hu
  have hux : ((x : Kˣ) : K) = (u : K) ^ g :=
    ((Units.val_pow_eq_pow_val u g).trans (congrArg Units.val hu)).symm
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rw [hux, ← pow_mul]
  have hkm : g * ((Fintype.card K - 1) / g) = Fintype.card K - 1 :=
    Nat.mul_div_cancel' hgm
  rw [hkm]
  have hmu : (u : K) ^ (Fintype.card K - 1) = 1 := by
    have h : u ^ Fintype.card Kˣ = 1 := pow_card_eq_one
    rw [Fintype.card_units] at h
    simpa using congrArg Units.val h
  exact hmu

omit [Field K] in
/-- `val α · val α⁻¹ ≡ 1 (mod k)`——双向。 -/
theorem powAut_val_mul_inv_modEq {g : ℕ} (_hgm : g ∣ Fintype.card K - 1)
    (α : (ZMod ((Fintype.card K - 1) / g))ˣ) :
    ZMod.val α.val * ZMod.val (α⁻¹).val ≡ 1 [MOD (Fintype.card K - 1) / g] ∧
      ZMod.val (α⁻¹).val * ZMod.val α.val ≡ 1
        [MOD (Fintype.card K - 1) / g] := by
  constructor
  · have hu : (α.val * (α⁻¹).val : ZMod ((Fintype.card K - 1) / g)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    show ZMod.val α.val * ZMod.val (α⁻¹).val % ((Fintype.card K - 1) / g) =
      1 % ((Fintype.card K - 1) / g)
    rw [← ZMod.val_mul, hu, ZMod.val_one_eq_one_mod]
  · have hu : ((α⁻¹).val * α.val : ZMod ((Fintype.card K - 1) / g)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    show ZMod.val (α⁻¹).val * ZMod.val α.val % ((Fintype.card K - 1) / g) =
      1 % ((Fintype.card K - 1) / g)
    rw [← ZMod.val_mul, hu, ZMod.val_one_eq_one_mod]

/-- **幂作用**：`α ∈ (Z/(m/g))ˣ` 经 `x ↦ x^{val α}` 作用于 `H_g`——
良定义因 `H_g` 元素指数整除 `m/g`。 -/
noncomputable def hClassPowAut {g : ℕ} (hgm : g ∣ Fintype.card K - 1) :
    (ZMod ((Fintype.card K - 1) / g))ˣ →*
      MulAut ↥(powMonoidHom g : Kˣ →* Kˣ).range where
  toFun α :=
    { toFun := fun x => x ^ ZMod.val α.val
      invFun := fun x => x ^ ZMod.val (α⁻¹).val
      left_inv := fun x => by
        calc (x ^ ZMod.val α.val) ^ ZMod.val (α⁻¹).val
            = x ^ (ZMod.val α.val * ZMod.val (α⁻¹).val) := by rw [← pow_mul]
          _ = x ^ 1 := pow_eq_pow_of_modEq
                (powAut_val_mul_inv_modEq hgm α).1
                (powRange_pow_card_eq_one hgm x)
          _ = x := pow_one x
      right_inv := fun x => by
        calc (x ^ ZMod.val (α⁻¹).val) ^ ZMod.val α.val
            = x ^ (ZMod.val (α⁻¹).val * ZMod.val α.val) := by rw [← pow_mul]
          _ = x ^ 1 := pow_eq_pow_of_modEq
                (powAut_val_mul_inv_modEq hgm α).2
                (powRange_pow_card_eq_one hgm x)
          _ = x := pow_one x
      map_mul' := fun x y => by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_pow]
        exact mul_pow _ _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    show x ^ ZMod.val (1 : (ZMod ((Fintype.card K - 1) / g))ˣ).val = x
    have hx := powRange_pow_card_eq_one hgm x
    rw [Units.val_one, ZMod.val_one_eq_one_mod]
    exact (pow_eq_pow_of_modEq (Nat.mod_modEq 1 _) hx).trans (pow_one x)
  map_mul' := fun α β => by
    apply MulEquiv.ext
    intro x
    show x ^ ZMod.val (α * β).val =
      (x ^ ZMod.val β.val) ^ ZMod.val α.val
    rw [Units.val_mul, ZMod.val_mul]
    calc x ^ (ZMod.val α.val * ZMod.val β.val %
        ((Fintype.card K - 1) / g))
        = x ^ (ZMod.val β.val * ZMod.val α.val) :=
          pow_eq_pow_of_modEq
            ((Nat.mod_modEq _ _).trans (by rw [mul_comm]))
            (powRange_pow_card_eq_one hgm x)
      _ = (x ^ ZMod.val β.val) ^ ZMod.val α.val := by rw [pow_mul]

theorem hClassPowAut_apply {g : ℕ} (hgm : g ∣ Fintype.card K - 1)
    (α : (ZMod ((Fintype.card K - 1) / g))ˣ)
    (x : ↥(powMonoidHom g : Kˣ →* Kˣ).range) :
    hClassPowAut hgm α x = x ^ ZMod.val α.val := rfl

/-! ## 前向/后向坐标映射 -/

/-- **前向映射**：`⟦uX^r⟧ ↦ (mk0 u, expUnit r)`——系数入 `H_g`
（`u = t^e = (t^{e/g})^g`），指数入 `(Z/(m/g))ˣ`。 -/
noncomputable def hClassGroupFwd {g : ℕ} (hg : g ∈ hallDivisors (K := K))
    (x : ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1)) :
    ↥(powMonoidHom g : Kˣ →* Kˣ).range ⋊[hClassPowAut
      (mem_hallDivisors.mp hg).1] (ZMod ((Fintype.card K - 1) / g))ˣ :=
  ⟨⟨Units.mk0 (normalRep x.1).1.2 (hClass_normalRep_props x.1 x.2).2.1,
      by
        obtain ⟨_, _, _, t, ht, hut⟩ := hClass_normalRep_props x.1 x.2
        obtain ⟨e', he'⟩ := show g ∣ idExp ⟨g, hg⟩ from by
          have h := Nat.gcd_dvd_left (idExp ⟨g, hg⟩) (Fintype.card K - 1)
          rw [(idExp_spec ⟨g, hg⟩).2.1] at h
          exact h
        refine MonoidHom.mem_range.mpr
          ⟨Units.mk0 (t ^ e') (pow_ne_zero _ ht), ?_⟩
        apply Units.ext
        simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val,
          Units.val_mk0]
        rw [← pow_mul, mul_comm e' g, ← he', hut, one_mul]⟩,
    expUnit hg ((hClass_normalRep_props x.1 x.2).2.2.1.trans
      (idExp_spec ⟨g, hg⟩).2.1)⟩

/-- **后向映射**：`(u ∈ H_g, α)` ↦ `⟦uX^{normExp(e·val α)}⟧`。 -/
noncomputable def hClassGroupBwd {g : ℕ} (hg : g ∈ hallDivisors (K := K))
    (p : ↥(powMonoidHom g : Kˣ →* Kˣ).range ⋊[hClassPowAut
      (mem_hallDivisors.mp hg).1] (ZMod ((Fintype.card K - 1) / g))ˣ) :
    ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1) :=
  ⟨⟨monoFc (normExp (Fintype.card K - 1)
        (idExp ⟨g, hg⟩ * ZMod.val p.right.val)) ((p.left : Kˣ) : K),
      monoClass_mem⟩,
    by
      have hm1 : 1 ≤ Fintype.card K - 1 := by
        have := Fintype.one_lt_card (α := K); omega
      have spec := idExp_spec ⟨g, hg⟩
      have hgm := (mem_hallDivisors.mp hg).1
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgm (by
        have := Fintype.one_lt_card (α := K); omega)
      have hspec2 : (idExp ⟨g, hg⟩).gcd (Fintype.card K - 1) = g := spec.2.1
      obtain ⟨e', he'⟩ := show g ∣ idExp ⟨g, hg⟩ from by
        have h := Nat.gcd_dvd_left (idExp ⟨g, hg⟩) (Fintype.card K - 1)
        rw [hspec2] at h
        exact h
      have he'eq : e' = idExp ⟨g, hg⟩ / g :=
        (Nat.div_eq_of_eq_mul_left hg_pos (by
          rw [mul_comm]; exact he')).symm
      have hek : Nat.gcd e' ((Fintype.card K - 1) / g) = 1 := by
        have h := Nat.coprime_div_gcd_div_gcd (m := idExp ⟨g, hg⟩)
          (n := Fintype.card K - 1)
          (Nat.gcd_pos_of_pos_right _ (by
            have := Fintype.one_lt_card (α := K); omega))
        rw [hspec2, ← he'eq] at h
        exact h
      refine ⟨normExp (Fintype.card K - 1)
          (idExp ⟨g, hg⟩ * ZMod.val p.right.val), ((p.left : Kˣ) : K),
        (Finset.mem_Icc.mp (normExp_mem_Icc hm1 _)).1, Units.ne_zero _,
        ?_, ?_, rfl⟩
      · -- gcd(normExp(e·valα), m) = g
        rw [normExp_gcd]
        have hkm : g * ((Fintype.card K - 1) / g) = Fintype.card K - 1 :=
          Nat.mul_div_cancel' hgm
        have hcop_v : Nat.Coprime (ZMod.val p.right.val)
            ((Fintype.card K - 1) / g) :=
          ZMod.val_coe_unit_coprime p.right
        have h1 : idExp ⟨g, hg⟩ * ZMod.val p.right.val =
            g * (e' * ZMod.val p.right.val) := by rw [he', mul_assoc]
        have h2 : Fintype.card K - 1 = g * ((Fintype.card K - 1) / g) := hkm.symm
        rw [hspec2, h1]
        exact (congrArg (Nat.gcd (g * (e' * ZMod.val p.right.val))) h2).trans
          (by rw [Nat.gcd_mul_left, hcop_v.gcd_mul_right_cancel e', hek,
            mul_one])
      · -- 系数：↑↑p.left = 1 * s^e（H_g = H_{gcd(e,m)} = H_e）
        obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp p.left.2
        rw [powMonoidHom_apply] at hu
        have hpow : ∃ s : K, s ≠ 0 ∧ ((p.left : Kˣ) : K) = s ^ g :=
          ⟨(u : K), Units.ne_zero u, by rw [← hu, Units.val_pow_eq_pow_val]⟩
        have hge' : ∃ s, s ≠ 0 ∧ ((p.left : Kˣ) : K) =
            s ^ (idExp ⟨g, hg⟩).gcd (Fintype.card K - 1) := by
          rw [hspec2]
          exact hpow
        obtain ⟨s, hs, hseq⟩ :=
          (pow_image_iff_gcd_image spec.1 ((p.left : Kˣ) : K)).mpr hge'
        exact ⟨s, hs, hseq.trans (one_mul _).symm⟩⟩

/-! ## 双射与乘法相容 -/

/-- **H-类 ≃ 半直积**（双射）。 -/
noncomputable def hClassGroupEquiv {g : ℕ} (hg : g ∈ hallDivisors (K := K)) :
    ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1) ≃
      ↥(powMonoidHom g : Kˣ →* Kˣ).range ⋊[hClassPowAut
        (mem_hallDivisors.mp hg).1] (ZMod ((Fintype.card K - 1) / g))ˣ where
  toFun := hClassGroupFwd hg
  invFun := hClassGroupBwd hg
  left_inv := fun x => by
    classical
    obtain ⟨hr1, hu0, hgr, t, ht, hut⟩ := hClass_normalRep_props x.1 x.2
    have spec := idExp_spec ⟨g, hg⟩
    have hgm := (mem_hallDivisors.mp hg).1
    have hm1 : 1 ≤ Fintype.card K - 1 := by
      have := Fintype.one_lt_card (α := K); omega
    have hrg : (normalRep x.1).1.1.gcd (Fintype.card K - 1) = g :=
      hgr.trans spec.2.1
    have hqr : x.1.1 = (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 :
        EvalQuotient K) := (normalRep_spec x.1).1
    apply Subtype.ext
    apply Subtype.ext
    show (monoFc (normExp (Fintype.card K - 1)
          (idExp ⟨g, hg⟩ * ZMod.val (expUnit hg hrg).val))
        ((Units.mk0 (normalRep x.1).1.2
          (hClass_normalRep_props x.1 x.2).2.1 : Kˣ) : K) :
        EvalQuotient K) = x.1.1
    rw [expUnit_val, ZMod.val_natCast, Units.val_mk0]
    have hiff : (monoFc (normExp (Fintype.card K - 1)
        (idExp ⟨g, hg⟩ * ((normalRep x.1).1.1 % ((Fintype.card K - 1) / g))))
        (normalRep x.1).1.2 : EvalQuotient K) =
        (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 : EvalQuotient K) := by
      refine (ff_monomial_quotient_iff ?_ hr1).mpr ⟨rfl, fun _ => ?_⟩
      · exact (Finset.mem_Icc.mp (normExp_mem_Icc hm1 _)).1
      · obtain ⟨_, hcop⟩ := mem_hallDivisors.mp hg
        have hkm : g * ((Fintype.card K - 1) / g) =
            Fintype.card K - 1 := Nat.mul_div_cancel' hgm
        have hspec2 : (idExp ⟨g, hg⟩).gcd (Fintype.card K - 1) = g := spec.2.1
        have hgk : g ∣ idExp ⟨g, hg⟩ := by
          have h := Nat.gcd_dvd_left (idExp ⟨g, hg⟩) (Fintype.card K - 1)
          rw [hspec2] at h
          exact h
        have step1 : normExp (Fintype.card K - 1)
            (idExp ⟨g, hg⟩ * ((normalRep x.1).1.1 %
              ((Fintype.card K - 1) / g)))
            ≡ idExp ⟨g, hg⟩ * ((normalRep x.1).1.1 %
              ((Fintype.card K - 1) / g))
              [MOD Fintype.card K - 1] := normExp_modEq
        have step2 : idExp ⟨g, hg⟩ *
            ((normalRep x.1).1.1 % ((Fintype.card K - 1) / g))
            ≡ idExp ⟨g, hg⟩ * (normalRep x.1).1.1
              [MOD Fintype.card K - 1] := by
          have hA : idExp ⟨g, hg⟩ *
              ((normalRep x.1).1.1 % ((Fintype.card K - 1) / g))
              ≡ idExp ⟨g, hg⟩ * (normalRep x.1).1.1 [MOD g] := by
            have m1 : idExp ⟨g, hg⟩ *
                ((normalRep x.1).1.1 % ((Fintype.card K - 1) / g))
                ≡ 0 [MOD g] :=
              Nat.modEq_zero_iff_dvd.mpr
                (dvd_mul_of_dvd_left hgk _)
            have m2 : idExp ⟨g, hg⟩ * (normalRep x.1).1.1 ≡ 0 [MOD g] :=
              Nat.modEq_zero_iff_dvd.mpr
                (dvd_mul_of_dvd_left hgk _)
            exact m1.trans m2.symm
          have hB : idExp ⟨g, hg⟩ *
              ((normalRep x.1).1.1 % ((Fintype.card K - 1) / g))
              ≡ idExp ⟨g, hg⟩ * (normalRep x.1).1.1
              [MOD (Fintype.card K - 1) / g] :=
            (Nat.mod_modEq _ _).mul_left _
          have h1 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hA, hB⟩
          rwa [hkm] at h1
        exact (step1.trans step2).trans (idExp_mul_modEq hg hrg)
    exact hiff.trans hqr.symm
  right_inv := fun p => by
    classical
    obtain ⟨⟨n, hn⟩, α⟩ := p
    have hm1 : 1 ≤ Fintype.card K - 1 := by
      have := Fintype.one_lt_card (α := K); omega
    have spec := idExp_spec ⟨g, hg⟩
    have hgm := (mem_hallDivisors.mp hg).1
    -- 后向像的 normalRep 性质
    have hR1 : 1 ≤ normExp (Fintype.card K - 1)
        (idExp ⟨g, hg⟩ * ZMod.val α.val) :=
      (Finset.mem_Icc.mp (normExp_mem_Icc hm1 _)).1
    set hq := hClassGroupBwd hg ⟨⟨n, hn⟩, α⟩ with hqeq
    have hqr : (hq.1 : ↥(quotientSemigroup (monomialFamily (K := K)))).1 =
        (monoFc (normalRep hq.1).1.1 (normalRep hq.1).1.2 :
          EvalQuotient K) := (normalRep_spec hq.1).1
    have hnr : (normalRep hq.1).1.1 = 0 ∨
        1 ≤ (normalRep hq.1).1.1 ∧ (normalRep hq.1).1.2 ≠ 0 :=
      (normalRep_spec hq.1).2
    -- ↑hq.1 = monoFc R ↑↑n
    have hqe : (hq.1 : ↥(quotientSemigroup (monomialFamily (K := K)))).1 =
        (monoFc (normExp (Fintype.card K - 1)
          (idExp ⟨g, hg⟩ * ZMod.val α.val)) ((n : Kˣ) : K) :
          EvalQuotient K) := rfl
    have hre : (monoFc (normalRep hq.1).1.1 (normalRep hq.1).1.2 :
        EvalQuotient K) =
        (monoFc (normExp (Fintype.card K - 1)
          (idExp ⟨g, hg⟩ * ZMod.val α.val)) ((n : Kˣ) : K) :
          EvalQuotient K) := hqr.symm.trans hqe
    have hr1 : 1 ≤ (normalRep hq.1).1.1 := by
      rcases hnr with h0 | hpos
      · exfalso
        rw [h0] at hre
        exact monoFc_pos_ne_const hR1 (Units.ne_zero n) ⟨_, hre.symm⟩
      · exact hpos.1
    obtain ⟨hnc, hmod⟩ := (ff_monomial_quotient_iff hr1 hR1).mp hre
    have hnc0 : (normalRep hq.1).1.2 ≠ 0 := hnc.symm ▸ Units.ne_zero n
    refine SemidirectProduct.ext ?_ ?_
    · -- 系数分量
      apply Subtype.ext
      apply Units.ext
      show ((Units.mk0 (normalRep hq.1).1.2
            (hClass_normalRep_props hq.1 hq.2).2.1 : Kˣ) : K) =
        ((n : Kˣ) : K)
      rw [Units.val_mk0]
      exact hnc
    · -- 指数分量
      apply Units.ext
      show ((expUnit hg ((hClass_normalRep_props hq.1 hq.2).2.2.1.trans
            (idExp_spec ⟨g, hg⟩).2.1) : (ZMod _)ˣ) : ZMod _) = α.val
      rw [expUnit_val]
      have hmod' : (normalRep hq.1).1.1 ≡ ZMod.val α.val
          [MOD (Fintype.card K - 1) / g] := by
        calc (normalRep hq.1).1.1
            ≡ normExp (Fintype.card K - 1)
                (idExp ⟨g, hg⟩ * ZMod.val α.val)
                [MOD (Fintype.card K - 1) / g] :=
              (hmod hnc0).of_dvd (Nat.div_dvd_of_dvd hgm)
          _ ≡ idExp ⟨g, hg⟩ * ZMod.val α.val
              [MOD (Fintype.card K - 1) / g] :=
            normExp_modEq.of_dvd (Nat.div_dvd_of_dvd hgm)
          _ ≡ ZMod.val α.val [MOD (Fintype.card K - 1) / g] := by
              have h := (idExp_modEq_one hg).mul_right (ZMod.val α.val)
              rwa [one_mul] at h
      have hcast : (((normalRep hq.1).1.1 : ZMod ((Fintype.card K - 1) / g))) =
          ((ZMod.val α.val : ℕ) : ZMod ((Fintype.card K - 1) / g)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
      rw [hcast]
      have : NeZero ((Fintype.card K - 1) / g) :=
        ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos
          (Nat.le_of_dvd (by have := Fintype.one_lt_card (α := K); omega) hgm)
          (Nat.pos_of_dvd_of_pos hgm (by
            have := Fintype.one_lt_card (α := K); omega)))⟩
      exact (ZMod.natCast_val α.val).trans (ZMod.cast_id _ _)

/-- `fwd`/`bwd` 应用引理（`rfl`）。 -/
theorem hClassGroupFwd_left_val {g : ℕ} (hg : g ∈ hallDivisors (K := K))
    (x : ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1)) :
    (hClassGroupFwd hg x).left.val =
      Units.mk0 (normalRep x.1).1.2 (hClass_normalRep_props x.1 x.2).2.1 := rfl

theorem hClassGroupFwd_right_val {g : ℕ} (hg : g ∈ hallDivisors (K := K))
    (x : ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1)) :
    (hClassGroupFwd hg x).right.val =
      ((normalRep x.1).1.1 : ZMod ((Fintype.card K - 1) / g)) := rfl

/-- **乘法相容**：`fwd` 是群同态。 -/
theorem hClassGroupEquiv_map_mul {g : ℕ} (hg : g ∈ hallDivisors (K := K))
    (x y : ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1)) :
    hClassGroupFwd hg (⟨x.1 * y.1,
      hClass_mul_mem (idExp_spec ⟨g, hg⟩).1 one_ne_zero
        (by rw [(idExp_spec ⟨g, hg⟩).2.1]; exact hg) x.2 y.2⟩ :
        ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1)) =
      hClassGroupFwd hg x * hClassGroupFwd hg y := by
  classical
  obtain ⟨hrx1, hux0, hgrx, _, _, _⟩ := hClass_normalRep_props x.1 x.2
  obtain ⟨hry1, huy0, hgry, ty, hty, huty⟩ := hClass_normalRep_props y.1 y.2
  have spec := idExp_spec ⟨g, hg⟩
  have hgm := (mem_hallDivisors.mp hg).1
  have hrgx : (normalRep x.1).1.1.gcd (Fintype.card K - 1) = g :=
    hgrx.trans spec.2.1
  have hmem := hClass_mul_mem spec.1 one_ne_zero
    (by rw [spec.2.1]; exact hg) x.2 y.2
  have hspec2 : (idExp ⟨g, hg⟩).gcd (Fintype.card K - 1) = g := spec.2.1
  have hge : g ∣ idExp ⟨g, hg⟩ := by
    have h := Nat.gcd_dvd_left (idExp ⟨g, hg⟩) (Fintype.card K - 1)
    rw [hspec2] at h
    exact h
  -- ↑(x*y) = monoFc (r_x·r_y) (u_x·u_y^{r_x})
  have hxy : (x.1 * y.1).1 = (monoFc
      ((normalRep x.1).1.1 * (normalRep y.1).1.1)
      ((normalRep x.1).1.2 * (normalRep y.1).1.2 ^ (normalRep x.1).1.1) :
        EvalQuotient K) := by
    have hmul : (x.1 * y.1).1 =
        (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 : EvalQuotient K) *
          (monoFc (normalRep y.1).1.1 (normalRep y.1).1.2 : EvalQuotient K) := by
      show (x.1.1 * y.1.1 : EvalQuotient K) = _
      exact (congrArg (· * y.1.1) (normalRep_spec x.1).1).trans
        (congrArg (fun z =>
          (monoFc (normalRep x.1).1.1 (normalRep x.1).1.2 : EvalQuotient K) * z)
          (normalRep_spec y.1).1)
    exact hmul.trans ff_monomial_quotient_mul
  have hqr_z : (x.1 * y.1).1 =
      (monoFc (normalRep (x.1 * y.1)).1.1 (normalRep (x.1 * y.1)).1.2 :
        EvalQuotient K) := (normalRep_spec (x.1 * y.1)).1
  have hnr_z := (normalRep_spec (x.1 * y.1)).2
  have hre : (monoFc (normalRep (x.1 * y.1)).1.1
      (normalRep (x.1 * y.1)).1.2 : EvalQuotient K) =
      (monoFc ((normalRep x.1).1.1 * (normalRep y.1).1.1)
        ((normalRep x.1).1.2 * (normalRep y.1).1.2 ^ (normalRep x.1).1.1) :
          EvalQuotient K) := hqr_z.symm.trans hxy
  have hw0 : (normalRep x.1).1.2 * (normalRep y.1).1.2 ^ (normalRep x.1).1.1 ≠ 0 :=
    mul_ne_zero hux0 (pow_ne_zero _ huy0)
  have hpos_z : 1 ≤ (normalRep (x.1 * y.1)).1.1 ∧
      (normalRep (x.1 * y.1)).1.2 ≠ 0 := by
    rcases hnr_z with h0 | hpos
    · exfalso
      rw [h0] at hre
      exact monoFc_pos_ne_const (Nat.mul_pos hrx1 hry1) hw0 ⟨_, hre.symm⟩
    · exact hpos
  have hnc_eq : (normalRep (x.1 * y.1)).1.2 =
      (normalRep x.1).1.2 * (normalRep y.1).1.2 ^ (normalRep x.1).1.1 :=
    ((ff_monomial_quotient_iff hpos_z.1 (Nat.mul_pos hrx1 hry1)).mp hre).1
  have hnr_mod : (normalRep (x.1 * y.1)).1.1 ≡
      (normalRep x.1).1.1 * (normalRep y.1).1.1 [MOD Fintype.card K - 1] :=
    ((ff_monomial_quotient_iff hpos_z.1 (Nat.mul_pos hrx1 hry1)).mp hre).2 hpos_z.2
  -- u_y^k = 1（u_y = t^e，e·k = e'·m）
  have huyk : (normalRep y.1).1.2 ^ ((Fintype.card K - 1) / g) = 1 := by
    obtain ⟨e', he'⟩ := hge
    have h1 : (normalRep y.1).1.2 = ty ^ idExp ⟨g, hg⟩ := by
      rw [huty, one_mul]
    have hek : idExp ⟨g, hg⟩ * ((Fintype.card K - 1) / g) =
        e' * (Fintype.card K - 1) := by
      rw [he', show g * e' * ((Fintype.card K - 1) / g) =
        e' * (g * ((Fintype.card K - 1) / g)) from by ring,
        Nat.mul_div_cancel' hgm]
    rw [h1, ← pow_mul, hek, mul_comm e' (Fintype.card K - 1), pow_mul]
    have hty : ty ^ (Fintype.card K - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one ty hty
    rw [hty, one_pow]
  -- 指数分量 mod k
  have hnrk : (normalRep (x.1 * y.1)).1.1 ≡
      (normalRep x.1).1.1 * (normalRep y.1).1.1
        [MOD (Fintype.card K - 1) / g] :=
    hnr_mod.of_dvd (Nat.div_dvd_of_dvd hgm)
  refine SemidirectProduct.ext ?_ ?_
  · -- 系数分量：mk0 nc_z = mk0 u_x * (mk0 u_y)^{val α_x}
    apply Subtype.ext
    rw [SemidirectProduct.mul_left, hClassPowAut_apply]
    apply Units.ext
    simp only [hClassGroupFwd_left_val, Subgroup.coe_mul,
      Subgroup.coe_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_mk0, hClassGroupFwd_right_val]
    rw [hnc_eq]
    congr 1
    exact pow_eq_pow_of_modEq (expUnit_val_modEq hg hrgx).symm huyk
  · -- 指数分量：expUnit r_z = α_x * α_y
    rw [SemidirectProduct.mul_right]
    apply Units.ext
    rw [hClassGroupFwd_right_val, Units.val_mul, hClassGroupFwd_right_val,
      hClassGroupFwd_right_val]
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hnrk

/-- **半直积群同构**：`H(⟦X^e⟧) ≃* H_g ⋊ (Z/(m/g))ˣ`。 -/
noncomputable def hClassGroupMulEquiv {g : ℕ} (hg : g ∈ hallDivisors (K := K)) :
    letI := hClassGroup (idExp_spec ⟨g, hg⟩).1 one_ne_zero
      (by rw [(idExp_spec ⟨g, hg⟩).2.1]; exact hg)
    ↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1) ≃*
      ↥(powMonoidHom g : Kˣ →* Kˣ).range ⋊[hClassPowAut
        (mem_hallDivisors.mp hg).1] (ZMod ((Fintype.card K - 1) / g))ˣ := by
  letI := hClassGroup (idExp_spec ⟨g, hg⟩).1 one_ne_zero
    (by rw [(idExp_spec ⟨g, hg⟩).2.1]; exact hg)
  exact { toEquiv := hClassGroupEquiv hg,
          map_mul' := fun x y => hClassGroupEquiv_map_mul hg x y }

/-- **极大子群同构型**：典范代表 `⟦X^e⟧` 的正则 H-类群
同构于 `H_g ⋊ (Z/(m/g))ˣ`。 -/
theorem hClass_maximalSubgroup_semidirect {g : ℕ}
    (hg : g ∈ hallDivisors (K := K)) :
    letI := hClassGroup (idExp_spec ⟨g, hg⟩).1 one_ne_zero
      (by rw [(idExp_spec ⟨g, hg⟩).2.1]; exact hg)
    Nonempty (↥(hClassCarrier (K := K) (idExp ⟨g, hg⟩) 1) ≃*
      ↥(powMonoidHom g : Kˣ →* Kˣ).range ⋊[hClassPowAut
        (mem_hallDivisors.mp hg).1] (ZMod ((Fintype.card K - 1) / g))ˣ) :=
  ⟨hClassGroupMulEquiv hg⟩

end

end Fugue
