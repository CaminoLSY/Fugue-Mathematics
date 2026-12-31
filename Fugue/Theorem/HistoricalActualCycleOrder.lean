import Fugue.Theorem.HistoricalActualCyclicLifts
import Fugue.Theorem.FiveLinearTernaryPower

namespace Fugue

local notation "Z5" => ZMod 5
local instance historicalActualCycleOrderPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

section Actual
variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)

local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))
private abbrev ternaryIdentity : Function.End (Fin 9) := prefixRetraction (by decide) 3

private theorem forward_cycle_pow_three_mul_add_one (k : ℕ) :
    forwardTernaryCycle ^ (3 * k + 1) = forwardTernaryCycle := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega
    rw [h, pow_add, ih]
    have hc : forwardTernaryCycle ^ 3 = ternaryIdentity := by
      funext i
      fin_cases i <;> decide
    rw [hc]
    funext i
    fin_cases i <;> decide

private theorem left_absorbs_positive_pow {M : Type*} [Monoid M]
    (p u : M) (h : p * u = u) (m : ℕ) (hm : 0 < m) : p * u ^ m = u ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ', ← mul_assoc, h]

private theorem right_absorbs_positive_pow {M : Type*} [Monoid M]
    (p u : M) (h : u * p = u) (m : ℕ) (hm : 0 < m) : u ^ m * p = u ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ, mul_assoc, h]

set_option maxHeartbeats 1400000 in
/-- A ternary cycle has actual mutually inverse lifts whose ninth powers are
the corner identity. Thus the remaining higher-order possibility is nine. -/
theorem historical_rank_seven_ternary_cycle_lift_ninth_power
    (hgen : Function.Surjective interpret) (p : S.transitionMonoid)
    (hp : sem p = ternaryIdentity) (hpp : p * p = p) (hp7 : rnk(p) = 7) :
    ∃ w z : S.transitionMonoid, sem w = forwardTernaryCycle ∧ sem z = inverseTernaryCycle ∧
      p * w = w ∧ w * p = w ∧ p * z = z ∧ z * p = z ∧ w * z = p ∧ z * w = p ∧ w ^ 9 = p := by
  obtain ⟨u, v, hu, _, huL, huR, _, _, huv, _⟩ :=
    historical_rank_seven_ternary_units_lift S hgen p hp hpp hp7
      forwardTernaryCycle inverseTernaryCycle
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
      (by funext i; fin_cases i <;> decide)
  have hr : u.val.range = p.val.range := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨u.val x, congrArg (fun t : S.transitionMonoid => t.val x) huL⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨v.val x, congrArg (fun t : S.transitionMonoid => t.val x) huv⟩
  obtain ⟨n, hn, heq⟩ := finite_linear_pow_eq_of_range_eq_and_right_absorb p.val u.val hr
    (congrArg Subtype.val huR)
  have hpow : u ^ n = p := Subtype.ext heq
  obtain ⟨k, m, hm, hnkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  have hmpos : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    exact hm (hm0 ▸ dvd_zero _)
  let c : ℕ := if m % 3 = 1 then 1 else 2
  let e := m * c
  have hepos : 0 < e := by
    apply Nat.mul_pos hmpos
    dsimp [c]
    split <;> decide
  have he : e % 3 = 1 := by
    have hmrem := mt Nat.dvd_of_mod_eq_zero hm
    dsimp [e, c]
    split <;> omega
  let w := u ^ e
  have hw : sem w = forwardTernaryCycle := by
    change sem (u ^ e) = _
    rw [map_pow, hu, show e = 3 * (e / 3) + 1 by omega, forward_cycle_pow_three_mul_add_one]
  have hwL := left_absorbs_positive_pow p u huL e hepos
  have hwR := right_absorbs_positive_pow p u huR e hepos
  have hprimePower : w ^ (3 ^ k) = p := by
    change (u ^ (m * c)) ^ (3 ^ k) = p
    rw [← pow_mul, Nat.mul_right_comm m c, Nat.mul_comm m (3 ^ k), ← hnkm, pow_mul, hpow]
    dsimp [c]
    split <;> simp [pow_succ, hpp]
  let T : Module.End Z5 p.val.range :=
    LinearMap.codRestrict p.val.range (w.val.comp p.val.range.subtype)
      (fun y => ⟨w.val y, congrArg (fun t : S.transitionMonoid => t.val y) hwL⟩)
  have happly (j : ℕ) (y : p.val.range) : ((T ^ j) y : _) = (w ^ j).val y := by
    induction j generalizing y with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
      rfl
  have hresPower : T ^ (3 ^ k) = 1 := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change ((T ^ (3 ^ k)) y : (Fin D → Z5)) = (y : (Fin D → Z5))
    rw [happly, hprimePower]
    obtain ⟨x, hx⟩ := y.property
    rw [← hx]
    exact congrArg (fun t : S.transitionMonoid => t.val x) hpp
  have hresNine := five_linear_ninth_power_of_three_power T hp7.le k hresPower
  have hNine : w ^ 9 = p := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hfix := right_absorbs_positive_pow p w hwR 9 (by decide)
    change (w ^ 9).val x = p.val x
    calc
      (w ^ 9).val x = (w ^ 9).val (p.val x) := by
        have hval : (w ^ 9).val * p.val = (w ^ 9).val := congrArg Subtype.val hfix
        rw [← Module.End.mul_apply, hval]
      _ = ((T ^ 9) ⟨p.val x, LinearMap.mem_range_self p.val x⟩ : (Fin D → Z5)) :=
        (happly 9 ⟨p.val x, LinearMap.mem_range_self p.val x⟩).symm
      _ = p.val x := by rw [hresNine]; rfl
  let z := w ^ 8
  have hzL := left_absorbs_positive_pow p w hwL 8 (by decide)
  have hzR := right_absorbs_positive_pow p w hwR 8 (by decide)
  have hwz : w * z = p := by rw [← pow_succ']; exact hNine
  have hzw : z * w = p := by rw [← pow_succ]; exact hNine
  have hz : sem z = inverseTernaryCycle := by
    have hzf : sem z * forwardTernaryCycle = ternaryIdentity := by
      rw [← hw, ← map_mul, hzw, hp]
    have hsemInv : forwardTernaryCycle * inverseTernaryCycle = ternaryIdentity := by
      funext i
      fin_cases i <;> decide
    have hsemFix : ternaryIdentity * inverseTernaryCycle = inverseTernaryCycle := by
      funext i
      fin_cases i <;> decide
    calc
      sem z = sem z * ternaryIdentity := by rw [← hp, ← map_mul, hzR]
      _ = sem z * (forwardTernaryCycle * inverseTernaryCycle) := by rw [hsemInv]
      _ = inverseTernaryCycle := by rw [← mul_assoc, hzf, hsemFix]
  exact ⟨w, z, hw, hz, hwL, hwR, hzL, hzR, hwz, hzw, hNine⟩

end Actual
end Fugue
