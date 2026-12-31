/-
# MinimumDimension：带不可行值的最小维数

`0` 表示零维已经可行，`⊤` 表示不存在任何有限可行维数。
本接口不预设可行性对维数单调；所有比较直接来自见证的转换。
-/

import Mathlib

namespace Fugue

open scoped Classical

/-- 一个逐维可行性谓词的最小维数；没有有限见证时取 `⊤`。 -/
noncomputable def minimumDimension (P : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if h : ∃ d, P d then (Nat.find h : WithTop ℕ) else ⊤

theorem minimumDimension_of_exists {P : ℕ → Prop} (h : ∃ d, P d) :
    minimumDimension P = (Nat.find h : WithTop ℕ) := by
  classical
  simp [minimumDimension, h]

theorem minimumDimension_eq_top_iff {P : ℕ → Prop} :
    minimumDimension P = ⊤ ↔ ¬ ∃ d, P d := by
  classical
  by_cases h : ∃ d, P d <;> simp [minimumDimension, h]

theorem minimumDimension_le_of_feasible {P : ℕ → Prop} {d : ℕ} (hd : P d) :
    minimumDimension P ≤ (d : WithTop ℕ) := by
  classical
  rw [minimumDimension_of_exists ⟨d, hd⟩]
  exact_mod_cast Nat.find_min' ⟨d, hd⟩ hd

/-- 精确值需要一个可行见证和所有更小维数的阻碍。 -/
theorem minimumDimension_eq_coe_iff {P : ℕ → Prop} {d : ℕ} :
    minimumDimension P = (d : WithTop ℕ) ↔ P d ∧ ∀ k < d, ¬ P k := by
  classical
  by_cases h : ∃ k, P k
  · rw [minimumDimension_of_exists h]
    exact WithTop.coe_inj.trans (Nat.find_eq_iff h)
  · have hpd : ¬ P d := fun hd => h ⟨d, hd⟩
    simp [minimumDimension, h, hpd]

/-- 没有补维假设时，维数上界表示某个不超过预算的维数可行。 -/
theorem minimumDimension_le_coe_iff {P : ℕ → Prop} {d : ℕ} :
    minimumDimension P ≤ (d : WithTop ℕ) ↔ ∃ k ≤ d, P k := by
  classical
  constructor
  · intro hle
    by_cases hp : ∃ k, P k
    · rw [minimumDimension_of_exists hp] at hle
      exact ⟨Nat.find hp, WithTop.coe_le_coe.mp hle, Nat.find_spec hp⟩
    · rw [minimumDimension_eq_top_iff.mpr hp] at hle
      exact False.elim (WithTop.not_top_le_coe _ hle)
  · rintro ⟨k, hkd, hk⟩
    exact (minimumDimension_le_of_feasible hk).trans (WithTop.coe_le_coe.mpr hkd)

theorem minimumDimension_eq_zero_iff {P : ℕ → Prop} :
    minimumDimension P = 0 ↔ P 0 := by
  simpa using (minimumDimension_eq_coe_iff (P := P) (d := 0))

/-- 在每个可行维数上成立的下界，自动也是统一最小值的下界。 -/
theorem le_minimumDimension_of_feasible_bound {P : ℕ → Prop} {n : ℕ}
    (h : ∀ d, P d → n ≤ d) :
    (n : WithTop ℕ) ≤ minimumDimension P := by
  classical
  by_cases hp : ∃ d, P d
  · rw [minimumDimension_of_exists hp]
    exact WithTop.coe_le_coe.mpr (h _ (Nat.find_spec hp))
  · rw [minimumDimension_eq_top_iff.mpr hp]
    exact le_top

/-- 同维见证转换使目标类别的最小维数不增。 -/
theorem minimumDimension_mono {P Q : ℕ → Prop} (h : ∀ d, P d → Q d) :
    minimumDimension Q ≤ minimumDimension P := by
  classical
  by_cases hp : ∃ d, P d
  · rw [minimumDimension_of_exists hp]
    exact minimumDimension_le_of_feasible (h _ (Nat.find_spec hp))
  · rw [minimumDimension_eq_top_iff.mpr hp]
    exact le_top

/-- 增加一维的见证转换给出最小维数的上夹律，包括 `⊤` 情形。 -/
theorem minimumDimension_le_add_one {P Q : ℕ → Prop}
    (h : ∀ d, P d → Q (d + 1)) :
    minimumDimension Q ≤ minimumDimension P + 1 := by
  classical
  by_cases hp : ∃ d, P d
  · rw [minimumDimension_of_exists hp]
    simpa only [Nat.cast_add, Nat.cast_one] using
      minimumDimension_le_of_feasible (h _ (Nat.find_spec hp))
  · rw [minimumDimension_eq_top_iff.mpr hp, top_add]
    exact le_top

theorem minimumDimension_congr {P Q : ℕ → Prop} (h : ∀ d, P d ↔ Q d) :
    minimumDimension P = minimumDimension Q :=
  le_antisymm (minimumDimension_mono (fun d => (h d).mpr))
    (minimumDimension_mono (fun d => (h d).mp))

end Fugue
