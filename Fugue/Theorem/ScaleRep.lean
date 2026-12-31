import Fugue.Def.CompositionSemigroup
import Fugue.Theorem.ScaleCollapse

   
                                   

                                             
                 

                                                           
                                             
                                   
                                   
                                                       
                                            
                                                               

                                                    
                                 
  

namespace Fugue

open Polynomial

/-- 尺度半群元素都是正系数单项式：`g ∈ compSemigroup (scaledP q)` 时
`g = C c · X^{q^j}`（`c > 0`、`j ≥ 1`）。`comp` 给出半直积律：
`(C c·X^{q^j}) ∘ (C d·X^{q^k}) = C(c·d^{q^j})·X^{q^{j+k}}`。 -/
lemma scaled_semigroup_form (q : ℕ) (_hq : 2 ≤ q) {g : PolyComp ℝ}
    (hg : g ∈ compSemigroup (scaledP q)) :
    ∃ (c : ℝ) (j : ℕ), 0 < c ∧ 1 ≤ j ∧
      g = C c * X ^ (q ^ j) := by
  induction hg using Subsemigroup.closure_induction with
  | mem p hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a, 1, a.2, le_rfl, by rw [pow_one]; rfl⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨c, j, hc, hj, ha'⟩ := iha
    obtain ⟨d, k, hd, hk, hb'⟩ := ihb
    refine ⟨c * d ^ (q ^ j), j + k, mul_pos hc (pow_pos hd _), by omega, ?_⟩
    rw [ha', hb']
    show (C c * X ^ (q ^ j) : Polynomial ℝ).comp (C d * X ^ (q ^ k)) = _
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, ← pow_mul,
      ← mul_assoc, ← C_mul, ← pow_add, Nat.add_comm k j]
    rfl

/-- **尺度单项式族的忠实表示**：`compSemigroup (scaledP q)` ≅
`{(c,j) : c > 0, j ≥ 1}`（半直积 `(c,j)·(d,k) = (c·d^{q^j}, j+k)`）
经 `(u,e)·s = (e·s₀ + u, e·s₁)` 忠实作用于 `ℝ²`——
`e = natDegree g`、`u = log(leadingCoeff g)`。
`map_mul` 由 `natDegree_comp`（次数相乘）与
`leadingCoeff` 的半直积律 `log(c·d^{q^j}) = log c + q^j·log d` 给出。 -/
noncomputable def scaleRep (q : ℕ) (hq : 2 ≤ q) :
    FaithfulRep (scaledP q) 2 where
  toFun := fun g s =>
    ![((g.1 : Polynomial ℝ).natDegree : ℝ) * s 0 +
        Real.log (g.1 : Polynomial ℝ).leadingCoeff,
      ((g.1 : Polynomial ℝ).natDegree : ℝ) * s 1]
  map_mul := fun g h => by
    obtain ⟨c, j, hc, hj, hg'⟩ := scaled_semigroup_form q hq g.2
    obtain ⟨d, k, hd, hk, hh'⟩ := scaled_semigroup_form q hq h.2
    have hgh' : (g * h).1 = C (c * d ^ (q ^ j)) * X ^ (q ^ (j + k)) := by
      show (g.1 : PolyComp ℝ).comp (h.1 : PolyComp ℝ) = _
      rw [hg', hh']
      show (C c * X ^ (q ^ j) : Polynomial ℝ).comp (C d * X ^ (q ^ k)) = _
      rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, ← pow_mul,
        ← mul_assoc, ← C_mul, ← pow_add, Nat.add_comm k j]
      rfl
    have hndg : (g.1 : Polynomial ℝ).natDegree = q ^ j := by
      rw [hg']; exact (natDegree_C_mul (ne_of_gt hc)).trans (natDegree_X_pow _)
    have hndh : (h.1 : Polynomial ℝ).natDegree = q ^ k := by
      rw [hh']; exact (natDegree_C_mul (ne_of_gt hd)).trans (natDegree_X_pow _)
    have hndgh : ((g * h).1 : Polynomial ℝ).natDegree = q ^ (j + k) := by
      rw [hgh']; exact (natDegree_C_mul
        (ne_of_gt (mul_pos hc (pow_pos hd _)))).trans (natDegree_X_pow _)
    have hlcg : (g.1 : Polynomial ℝ).leadingCoeff = c := by
      rw [hg']; exact leadingCoeff_C_mul_X_pow _ _
    have hlch : (h.1 : Polynomial ℝ).leadingCoeff = d := by
      rw [hh']; exact leadingCoeff_C_mul_X_pow _ _
    have hlcgh : ((g * h).1 : Polynomial ℝ).leadingCoeff = c * d ^ (q ^ j) := by
      rw [hgh']; exact leadingCoeff_C_mul_X_pow _ _
    funext s i
    fin_cases i
    · show ((g * h).1 : Polynomial ℝ).natDegree * s 0 +
          Real.log ((g * h).1 : Polynomial ℝ).leadingCoeff
        = (g.1 : Polynomial ℝ).natDegree *
            ((h.1 : Polynomial ℝ).natDegree * s 0 +
              Real.log (h.1 : Polynomial ℝ).leadingCoeff) +
          Real.log (g.1 : Polynomial ℝ).leadingCoeff
      rw [hndgh, hndg, hndh, hlcg, hlch, hlcgh,
        Real.log_mul (ne_of_gt hc) (ne_of_gt (pow_pos hd _)), Real.log_pow]
      push_cast
      rw [pow_add]
      ring
    · show ((g * h).1 : Polynomial ℝ).natDegree * s 1
        = (g.1 : Polynomial ℝ).natDegree *
            ((h.1 : Polynomial ℝ).natDegree * s 1)
      rw [hndgh, hndg, hndh]
      push_cast
      rw [pow_add]
      ring
  injective := fun g h heq => by
    obtain ⟨c, j, hc, hj, hg'⟩ := scaled_semigroup_form q hq g.2
    obtain ⟨d, k, hd, hk, hh'⟩ := scaled_semigroup_form q hq h.2
    have hdeg : (g.1 : Polynomial ℝ).natDegree = (h.1 : Polynomial ℝ).natDegree := by
      have h1 := congrFun (congrFun heq ![0, 1]) 1
      simpa [Matrix.cons_val_one, Matrix.cons_val_zero] using h1
    have hU : Real.log (g.1 : Polynomial ℝ).leadingCoeff
        = Real.log (h.1 : Polynomial ℝ).leadingCoeff := by
      have h0 := congrFun (congrFun heq ![0, 0]) 0
      simpa [Matrix.cons_val_one, Matrix.cons_val_zero] using h0
    have hndg : (g.1 : Polynomial ℝ).natDegree = q ^ j := by
      rw [hg']; exact (natDegree_C_mul (ne_of_gt hc)).trans (natDegree_X_pow _)
    have hndh : (h.1 : Polynomial ℝ).natDegree = q ^ k := by
      rw [hh']; exact (natDegree_C_mul (ne_of_gt hd)).trans (natDegree_X_pow _)
    have hjk : j = k := by
      apply pow_right_injective₀ (show (0 : ℕ) < q by omega) (show q ≠ 1 by omega)
      show q ^ j = q ^ k
      rw [← hndg, ← hndh]; exact hdeg
    have hlcg : (g.1 : Polynomial ℝ).leadingCoeff = c := by
      rw [hg']; exact leadingCoeff_C_mul_X_pow _ _
    have hlch : (h.1 : Polynomial ℝ).leadingCoeff = d := by
      rw [hh']; exact leadingCoeff_C_mul_X_pow _ _
    have hcd : c = d := by
      have key : Real.exp (Real.log c) = Real.exp (Real.log d) := by
        rw [← hlcg, ← hlch, hU]
      rw [Real.exp_log hc, Real.exp_log hd] at key
      exact key
    apply Subtype.ext
    rw [hg', hh', hjk, hcd]
  continuous := fun g => by
    apply continuous_pi
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · show Continuous fun s : Fin 2 → ℝ =>
        ((g.1 : Polynomial ℝ).natDegree : ℝ) * s 0 +
          Real.log (g.1 : Polynomial ℝ).leadingCoeff
      exact (continuous_const.mul (continuous_apply 0)).add continuous_const
    · show Continuous fun s : Fin 2 → ℝ =>
        ((g.1 : Polynomial ℝ).natDegree : ℝ) * s 1
      exact continuous_const.mul (continuous_apply 1)

end Fugue
