  
                                   
                       

                                 
                        
                                   
                                                     
                              
                                      
                                  
                                                
                          
                                    
                      
                                             
                                    
                                             
  

import Fugue.Theorem.FFMonomialGreen
import Mathlib

namespace Fugue

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- **幂次像对称化**：`a` 次幂与 `gcd(a,m)` 次幂的像相同
（`H_a = H_g`）。`g | a` 给 `s^a = (s^{a/g})^g`；
反向即 `exists_pow_eq_pow_gcd`。 -/
theorem pow_image_iff_gcd_image {a : ℕ} (_ha : 1 ≤ a) (u : K) :
    (∃ s : K, s ≠ 0 ∧ u = s ^ a) ↔
      ∃ s : K, s ≠ 0 ∧ u = s ^ (a.gcd (Fintype.card K - 1)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hga : a.gcd (Fintype.card K - 1) ∣ a := Nat.gcd_dvd_left a _
    refine ⟨s ^ (a / a.gcd (Fintype.card K - 1)), pow_ne_zero _ hs, ?_⟩
    rw [← pow_mul, Nat.div_mul_cancel hga]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, htg⟩ := exists_pow_eq_pow_gcd hs
    exact ⟨t, ht, htg.symm⟩

/-- **H = R**（正指数层）：`xLy ∧ xRy ⟺ xRy`——
coset 条件已含 `gcd` 等，即蕴含 `xLy`。 -/
theorem hRel_pos_iff {a b : ℕ} {c d : K} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c ≠ 0) (hd : d ≠ 0) :
    ({q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          s * (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) = q} =
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          s * (⟨(monoFc b d : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) = q} ∧
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} =
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc b d : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q}) ↔
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} =
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc b d : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} := by
  constructor
  · exact And.right
  · intro hR
    refine ⟨?_, hR⟩
    obtain ⟨hg, _⟩ := (rightIdeal_eq_iff ha hb hc hd).mp hR
    exact (leftIdeal_eq_iff_gcd_eq ha hb hc hd).mpr hg

/-- **典范代表**：J-类内右理想 `I_{c,a}` 可用 `gcd(a,m)`
作指数——`I_{c,a} = I_{c,g}`（`g = gcd(a,m)`）。 -/
theorem rightIdeal_eq_canon {a : ℕ} {c : K} (ha : 1 ≤ a)
    (hc : c ≠ 0) :
    {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} =
      {q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc (a.gcd (Fintype.card K - 1)) c : EvalQuotient K),
            monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} := by
  have hg : 1 ≤ a.gcd (Fintype.card K - 1) :=
    Nat.gcd_pos_of_pos_left _ ha
  rw [rightIdeal_eq_iff ha hg hc hc]
  refine ⟨?_, 1, one_ne_zero, ?_⟩
  · exact (Nat.gcd_eq_left (Nat.gcd_dvd_right a _)).symm
  · rw [one_pow, mul_one]

omit [Fintype K] in
/-- **`g` 次幂像 = `ζ^g` 的幂子群**：`Kˣ` 循环
（有限域单位群），每个 `x = ζ^j` 给
`x^g = (ζ^g)^j`。 -/
theorem powMonoidHom_range_eq_zpowers (g : ℕ) {ζ : Kˣ}
    (hζ : ∀ x : Kˣ, x ∈ Subgroup.zpowers ζ) :
    MonoidHom.range (powMonoidHom g : Kˣ →* Kˣ) =
      Subgroup.zpowers (ζ ^ g) := by
  ext x
  have key : ∀ j : ℤ, (ζ ^ j) ^ g = (ζ ^ g) ^ j := fun j => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm j (g : ℤ), zpow_mul,
      zpow_natCast]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hζ y)
    rw [powMonoidHom_apply, key j]
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩
  · intro hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact ⟨ζ ^ j, by rw [powMonoidHom_apply, key j]⟩

/-- **陪集→右理想映射**：`⟦u⟧ ↦ ⟦uX^g⟧·S`。
`⟦u⟧ = ⟦v⟧` ⟺ `u⁻¹v = t^g` ⟺ `v = u·t^g` ⟺
`I_u = I_v`（`rightIdeal_eq_iff` 陪集刻画），
故映射良定义且单射；`I_{c,g}` 形右理想全覆盖
（典范代表），故满射。 -/
noncomputable def hIdealMap {g : ℕ}
    (_hg : g ∣ Fintype.card K - 1) (hg0 : 1 ≤ g) :
    Kˣ ⧸ MonoidHom.range (powMonoidHom g : Kˣ →* Kˣ) →
      {I : Set ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ c : K, c ≠ 0 ∧
          I = {q | ∃ s : ↥(quotientSemigroup
              (monomialFamily (K := K))),
            (⟨(monoFc g c : EvalQuotient K), monoClass_mem⟩ :
              ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q}} :=
  Quotient.lift (fun u : Kˣ =>
    ⟨{q : ↥(quotientSemigroup (monomialFamily (K := K))) |
        ∃ s : ↥(quotientSemigroup (monomialFamily (K := K))),
          (⟨(monoFc g (u : K) : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q},
      (u : K), Units.ne_zero u, rfl⟩)
    (fun u v huv => by
      obtain ⟨w, hw⟩ := QuotientGroup.leftRel_apply.mp huv
      rw [powMonoidHom_apply] at hw
      have hv : v = u * w ^ g := by rw [hw, mul_inv_cancel_left]
      have hvk : (v : K) = (u : K) * (w : K) ^ g := by
        rw [hv]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      exact Subtype.ext ((rightIdeal_eq_iff hg0 hg0 (Units.ne_zero u)
        (Units.ne_zero v)).mpr ⟨rfl, (w : K), Units.ne_zero w, hvk⟩))

/-- **每 J-类 `g` 个 H-类**：`J_g` 内右理想集（= H-类）
基数恰为 `g`。典范化 `I_{c,a} = I_{c,g}` 后
`hIdealMap` 双射 `Kˣ/H_g`；`|H_g| = orderOf(ζ^g) = m/g`
（`orderOf_pow` + `orderOf ζ = m`），
`index · |H_g| = m` 得 `index = g`。 -/
theorem rightIdeal_jclass_card {g : ℕ}
    (hg : g ∣ Fintype.card K - 1) :
    Nat.card {I : Set ↥(quotientSemigroup
        (monomialFamily (K := K))) |
        ∃ (c : K) (a : ℕ), c ≠ 0 ∧ 1 ≤ a ∧
          a.gcd (Fintype.card K - 1) = g ∧
          I = {q | ∃ s : ↥(quotientSemigroup
              (monomialFamily (K := K))),
            (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
              ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q}} =
      g := by
  set m := Fintype.card K - 1 with hm
  have hm0 : 1 ≤ m := Nat.le_sub_one_of_lt Fintype.one_lt_card
  have hg0 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg hm0
  have hcanon : {I : Set ↥(quotientSemigroup
      (monomialFamily (K := K))) |
      ∃ (c : K) (a : ℕ), c ≠ 0 ∧ 1 ≤ a ∧
        a.gcd m = g ∧
        I = {q | ∃ s : ↥(quotientSemigroup
            (monomialFamily (K := K))),
          (⟨(monoFc a c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q}} =
    {I : Set ↥(quotientSemigroup (monomialFamily (K := K))) |
      ∃ c : K, c ≠ 0 ∧
        I = {q | ∃ s : ↥(quotientSemigroup
            (monomialFamily (K := K))),
          (⟨(monoFc g c : EvalQuotient K), monoClass_mem⟩ :
            ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q}} := by
    ext I
    constructor
    · rintro ⟨c, a, hc, ha, hgcd, hI⟩
      refine ⟨c, hc, ?_⟩
      rw [hI]
      exact hgcd ▸ rightIdeal_eq_canon ha hc
    · rintro ⟨c, hc, hI⟩
      exact ⟨c, g, hc, hg0, Nat.gcd_eq_left hg, hI⟩
  rw [hcanon]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  set H : Subgroup Kˣ := MonoidHom.range (powMonoidHom g) with hH
  -- `hIdealMap` 双射 ⟹ Nat.card 等
  have hinj : Function.Injective (hIdealMap hg hg0) := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    have hI := congrArg Subtype.val hxy
    obtain ⟨_, t, ht, htvd⟩ := (rightIdeal_eq_iff hg0 hg0
      (Units.ne_zero u) (Units.ne_zero v)).mp hI
    apply (QuotientGroup.eq (s := H)).mpr
    refine ⟨Units.mk0 t ht, ?_⟩
    rw [powMonoidHom_apply]
    apply Units.ext
    push_cast
    rw [htvd, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero u), one_mul,
      Units.val_mk0]
  have hsurj : Function.Surjective (hIdealMap hg hg0) := by
    rintro ⟨I, c, hc, hI⟩
    refine ⟨(Units.mk0 c hc : Kˣ ⧸ H), ?_⟩
    apply Subtype.ext
    show {q | ∃ s : ↥(quotientSemigroup
        (monomialFamily (K := K))),
      (⟨(monoFc g c : EvalQuotient K), monoClass_mem⟩ :
        ↥(quotientSemigroup (monomialFamily (K := K)))) * s = q} = I
    exact hI.symm
  have hHz : H = Subgroup.zpowers (ζ ^ g) :=
    powMonoidHom_range_eq_zpowers g hζ
  have hord : orderOf (ζ ^ g) = m / g := by
    rw [orderOf_pow, orderOf_eq_card_of_forall_mem_zpowers hζ,
      Nat.card_units, Nat.card_eq_fintype_card, ← hm,
      Nat.gcd_eq_right hg]
  have hHcard : Nat.card ↥H = m / g := by
    rw [hHz, Nat.card_zpowers, hord]
  have hidx : H.index * (m / g) = m := by
    rw [← hHcard, Subgroup.index_mul_card (H := H), Nat.card_units,
      Nat.card_eq_fintype_card, hm]
  have hge : g * (m / g) = m := Nat.mul_div_cancel' hg
  have hidxg : H.index = g :=
    Nat.mul_right_cancel (Nat.div_pos
      (Nat.le_of_dvd hm0 hg) hg0) (hidx.trans hge.symm)
  have hcard : Nat.card (Kˣ ⧸ H) = g :=
    (Subgroup.index_eq_card H).symm.trans hidxg
  have : Finite (EvalQuotient K) := evalQuotient_finite_of_finite
  have : Finite ↥(quotientSemigroup (monomialFamily (K := K))) :=
    inferInstance
  conv_rhs => rw [← hcard]
  exact le_antisymm
    (Nat.card_le_card_of_surjective _ hsurj)
    (Nat.card_le_card_of_injective _ hinj)

end Fugue
