import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.LinearAlgebra.Charpoly.Basic

namespace Fugue

local notation "Z5" => ZMod 5
local instance fiveLinearTernaryPowerPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance fiveLinearTernaryPowerPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem cyclotomic_twenty_seven_irreducible :
    Irreducible (Polynomial.cyclotomic 27 Z5) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬ 5 ∣ 27) dvd_rfl
  rw [Polynomial.natDegree_cyclotomic]
  change 18 = orderOf (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 27))
  symm
  apply (orderOf_eq_iff (by decide : 0 < 18)).2
  refine ⟨by decide, ?_⟩
  intro m hm hmpos
  interval_cases m <;> decide

open Polynomial in
/-- An `F₅`-linear operator in dimension at most seven with 27th power one
already has ninth power one. A hypothetical 27th order would require the
irreducible cyclotomic factor of degree eighteen. -/
theorem five_linear_ninth_power_of_twenty_seventh
    {V : Type*} [AddCommGroup V] [Module Z5 V] [FiniteDimensional Z5 V]
    (T : Module.End Z5 V) (hV : Module.finrank Z5 V ≤ 7)
    (hT : T ^ 27 = 1) : T ^ 9 = 1 := by
  have hC : (cyclotomic 27 Z5).natDegree = 18 := by
    rw [natDegree_cyclotomic]
    decide
  have hcp : IsCoprime (cyclotomic 27 Z5) T.charpoly := by
    apply (cyclotomic_twenty_seven_irreducible.isCoprime_or_dvd _).resolve_right
    intro h
    have hd := natDegree_le_of_dvd h (LinearMap.charpoly_monic T).ne_zero
    rw [hC, LinearMap.charpoly_natDegree] at hd
    omega
  obtain ⟨a, b, hab⟩ := hcp
  have heval : aeval T a * aeval T (cyclotomic 27 Z5) = 1 := by
    have hc := congrArg (aeval T) hab
    simpa only [map_add, map_mul, LinearMap.aeval_self_charpoly, mul_zero, add_zero, map_one] using hc
  have hprod : aeval T (cyclotomic 27 Z5) * (T ^ 9 - 1) = 0 := by
    have hfactor : cyclotomic 27 Z5 * (X ^ 9 - 1) = X ^ 27 - 1 :=
      cyclotomic_prime_pow_mul_X_pow_sub_one Z5 3 2
    have hf := congrArg (aeval T) hfactor
    simpa only [map_mul, map_sub, map_pow, aeval_X, map_one, hT, sub_self] using hf
  apply sub_eq_zero.mp
  calc
    T ^ 9 - 1 = (aeval T a * aeval T (cyclotomic 27 Z5)) * (T ^ 9 - 1) := by
      rw [heval, one_mul]
    _ = 0 := by rw [mul_assoc, hprod, mul_zero]

/-- Remove all factors of three above the square from a prime-power relation. -/
theorem five_linear_ninth_power_of_three_power
    {V : Type*} [AddCommGroup V] [Module Z5 V] [FiniteDimensional Z5 V]
    (T : Module.End Z5 V) (hV : Module.finrank Z5 V ≤ 7)
    (k : ℕ) (hk : T ^ (3 ^ k) = 1) : T ^ 9 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k ≤ 2
    · have hdiv : 3 ^ k ∣ (9 : ℕ) := Nat.pow_dvd_pow 3 h
      obtain ⟨a, ha⟩ := hdiv
      rw [ha, pow_mul, hk, one_pow]
    · have hkeq : k = (k - 3) + 3 := by omega
      have htriple : (T ^ (3 ^ (k - 3))) ^ 27 = 1 := by
        rw [← pow_mul, ← show (3 : ℕ) ^ 3 = 27 by decide, ← pow_add, ← hkeq, hk]
      have hsmaller := five_linear_ninth_power_of_twenty_seventh _ hV htriple
      have hnew : T ^ (3 ^ (k - 1)) = 1 := by
        have hs : k - 1 = (k - 3) + 2 := by omega
        rw [hs, pow_add, pow_mul]
        exact hsmaller
      exact ih (k - 1) (by omega) hnew



private theorem cyclotomic_nine_irreducible :
    Irreducible (Polynomial.cyclotomic 9 Z5) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬ 5 ∣ 9) dvd_rfl
  rw [Polynomial.natDegree_cyclotomic]
  change 6 = orderOf (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 9))
  symm
  apply (orderOf_eq_iff (by decide : 0 < 6)).2
  refine ⟨by decide, ?_⟩
  intro m hm hmpos
  interval_cases m <;> decide

private theorem cyclotomic_nine_shape :
    Polynomial.cyclotomic 9 Z5 = (Polynomial.X ^ 3) ^ 2 + Polynomial.X ^ 3 + 1 := by
  have h : Polynomial.cyclotomic 9 Z5 =
      ∑ i ∈ Finset.range 3, ((Polynomial.X : Polynomial Z5) ^ 3) ^ i :=
    Polynomial.cyclotomic_prime_pow_eq_geom_sum (p := 3) (n := 1) (by decide)
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ac_rfl

open Polynomial in
/-- The nontrivial cube of a ninth-root operator has moving rank at least
six over F₅. The image is a module annihilated by the irreducible ninth
cyclotomic polynomial. -/
theorem five_linear_ninth_root_nontrivial_cube_moving_rank
    {V : Type*} [AddCommGroup V] [Module Z5 V] [FiniteDimensional Z5 V]
    (T : Module.End Z5 V) (hT : T ^ 9 = 1) (hne : T ^ 3 ≠ 1) :
    6 ≤ Module.finrank Z5 (T ^ 3 - 1).range := by
  let R : Module.End Z5 V := T ^ 3 - 1
  have hTR : T * R = R * T := by
    dsimp [R]
    rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_succ', ← pow_succ]
  let U := R.range
  let P : Module.End Z5 U := LinearMap.codRestrict U (T.comp U.subtype) fun y => by
    obtain ⟨x, hx⟩ := y.property
    change T (y : V) ∈ R.range
    rw [← hx]
    exact ⟨T x, (congrArg (fun s : Module.End Z5 V => s x) hTR).symm⟩
  have happly (i : ℕ) (y : U) : ((P ^ i) y : V) = (T ^ i) y := by
    induction i generalizing y with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
      rfl
  have hC : (cyclotomic 9 Z5).natDegree = 6 := by
    rw [natDegree_cyclotomic]
    decide
  have hR : aeval T (cyclotomic 9 Z5) * R = 0 := by
    have hf : cyclotomic 9 Z5 * (X ^ 3 - 1) = X ^ 9 - 1 :=
      cyclotomic_prime_pow_mul_X_pow_sub_one Z5 3 1
    simpa only [R, map_mul, map_sub, map_pow, aeval_X, map_one, hT, sub_self]
      using congrArg (aeval T) hf
  have hpoly : aeval P (cyclotomic 9 Z5) = 0 := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    conv_lhs => rw [cyclotomic_nine_shape, map_add, map_add, map_one, map_pow, map_pow, aeval_X,
      ← pow_mul]
    change (((P ^ (3 * 2)) y : U) : V) + (((P ^ 3) y : U) : V) + (y : V) = 0
    rw [happly, happly]
    have hy : aeval T (cyclotomic 9 Z5) (y : V) = 0 := by
      obtain ⟨x, hx⟩ := y.property
      rw [← hx, ← Module.End.mul_apply, hR, LinearMap.zero_apply]
    simpa only [cyclotomic_nine_shape, map_add, map_pow, map_one, aeval_X, ← pow_mul,
      LinearMap.add_apply, Module.End.one_apply] using hy
  by_contra! hU
  have hcp : IsCoprime (cyclotomic 9 Z5) P.charpoly := by
    apply (cyclotomic_nine_irreducible.isCoprime_or_dvd _).resolve_right
    intro h
    have hd := natDegree_le_of_dvd h (LinearMap.charpoly_monic P).ne_zero
    rw [hC, LinearMap.charpoly_natDegree] at hd
    exact (not_le_of_gt hU) hd
  obtain ⟨a, b, hab⟩ := hcp
  have heval : (0 : Module.End Z5 U) = 1 := by
    simpa only [map_add, map_mul, hpoly, LinearMap.aeval_self_charpoly, mul_zero, add_zero, map_one]
      using congrArg (aeval P) hab
  apply hne
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro x
  let y : U := ⟨R x, LinearMap.mem_range_self R x⟩
  have hy := congrArg (fun t : Module.End Z5 U => (t y : V)) heval
  exact hy.symm

end Fugue
