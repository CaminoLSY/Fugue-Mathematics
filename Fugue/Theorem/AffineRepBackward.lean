  
                                      
                            

                                      
                

                                            
                                                       
                                            
                                   
                                      
                                                

                                                    
                                   
                                                    
                                       
  
import Fugue.Theorem.AffineSummary
import Fugue.Theorem.QuotientRepBackward
import Mathlib

namespace Fugue

open Polynomial

section

variable {p : ℕ} [Fact p.Prime]

/-- **复合幺半群正规形的 eval 闭式**：`compMonoid affineFamily`
的每个元（生成元 `aX+b` 的 comp 积与 `X`）eval 为
`t ↦ A·t + B`——归纳基 `X ↦ 1·t+0`；生成元 `u.1·t+u.2`；
乘法保持仿射合成 `Aff(K)` 群律。 -/
private lemma monoid_aff_eval {a : PolyComp (ZMod p)}
    (ha : a ∈ compMonoid (affineFamily (K := ZMod p))) :
    ∃ A B : ZMod p, ∀ t : ZMod p, PolyComp.eval a t = A * t + B := by
  induction ha using Submonoid.closure_induction with
  | mem a hgen =>
    obtain ⟨u, rfl⟩ := hgen
    refine ⟨u.1, u.2, fun t => ?_⟩
    show Polynomial.eval t (C u.1 * X + C u.2) = u.1 * t + u.2
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  | one =>
    refine ⟨1, 0, fun t => ?_⟩
    show PolyComp.eval (1 : PolyComp (ZMod p)) t = 1 * t + 0
    simp only [PolyComp.eval,
      show (1 : PolyComp (ZMod p)) = Polynomial.X from rfl,
      Polynomial.eval_X, one_mul, add_zero]
  | mul a b _ _ iha ihb =>
    obtain ⟨A, B, hAB⟩ := iha
    obtain ⟨C, D, hCD⟩ := ihb
    refine ⟨A * C, A * D + B, fun t => ?_⟩
    rw [PolyComp.eval_mul a b t, hCD, hAB]
    ring

/-- 斜率坐标：`qA q = evalClass q.1 1 − evalClass q.1 0`。 -/
private noncomputable def qA
    (q : ↥(quotientMonoid (affineFamily (K := ZMod p))).toSubsemigroup) : ZMod p :=
  evalClass q.1 1 - evalClass q.1 0

/-- 截距坐标：`qB q = evalClass q.1 0`。 -/
private noncomputable def qB
    (q : ↥(quotientMonoid (affineFamily (K := ZMod p))).toSubsemigroup) : ZMod p :=
  evalClass q.1 0

/-- 坐标决定类：正规形下 `(qA, qB)` 相等 ⟹ evalCon ⟹ 类相等。 -/
private lemma aff_coords_inj
    {g h : ↥(quotientMonoid (affineFamily (K := ZMod p))).toSubsemigroup}
    (eA : qA g = qA h) (eB : qB g = qB h) : g = h := by
  obtain ⟨a, ha, hga⟩ := Submonoid.mem_map.mp g.2
  obtain ⟨b, hb, hgb⟩ := Submonoid.mem_map.mp h.2
  have hga' : g.1 = ((a : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) := hga.symm
  have hgb' : h.1 = ((b : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) := hgb.symm
  obtain ⟨A, B, hAB⟩ := monoid_aff_eval ha
  obtain ⟨C, D, hCD⟩ := monoid_aff_eval hb
  have hB : B = D := by
    have e := eB
    simp only [qB] at e
    rw [hga', hgb'] at e
    simp only [evalClass_coe, hAB, hCD, mul_zero, zero_add] at e
    exact e
  have hA : A = C := by
    have e := eA
    simp only [qA] at e
    rw [hga', hgb'] at e
    simp only [evalClass_coe, hAB, hCD, mul_one, mul_zero, zero_add,
      add_sub_cancel_right] at e
    exact e
  have hab : evalCon (ZMod p) a b := by
    intro t
    rw [hAB t, hCD t, hA, hB]
  apply Subtype.ext
  show g.1 = h.1
  rw [hga', hgb']
  exact (Con.eq (evalCon (ZMod p))).mpr hab

/-- 乘法坐标律：`qA (g*h) = qA g · qA h`、
`qB (g*h) = qA g · qB h + qB g`——`Aff(K)` 群律的坐标镜像。 -/
private lemma aff_coords_mul
    {g h : ↥(quotientMonoid (affineFamily (K := ZMod p))).toSubsemigroup} :
    qA (g * h) = qA g * qA h ∧
      qB (g * h) = qA g * qB h + qB g := by
  obtain ⟨a, ha, hga⟩ := Submonoid.mem_map.mp g.2
  obtain ⟨b, hb, hgb⟩ := Submonoid.mem_map.mp h.2
  have hga' : g.1 = ((a : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) := hga.symm
  have hgb' : h.1 = ((b : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) := hgb.symm
  obtain ⟨A, B, hAB⟩ := monoid_aff_eval ha
  obtain ⟨C, D, hCD⟩ := monoid_aff_eval hb
  have hmul : (g * h).1 =
      ((a * b : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) := by
    have h1 : (g * h).1 = g.1 * h.1 := rfl
    rw [h1, hga', hgb', ← Con.coe_mul]
  have hev : ∀ t, evalClass (g * h).1 t = A * (C * t + D) + B := by
    intro t
    rw [hmul, evalClass_coe, PolyComp.eval_mul a b t, hCD, hAB]
  have hqAg : qA g = A := by
    simp only [qA]
    rw [hga']
    simp only [evalClass_coe, hAB, mul_one, mul_zero, zero_add,
      add_sub_cancel_right]
  have hqBg : qB g = B := by
    simp only [qB]
    rw [hga']
    simp only [evalClass_coe, hAB, mul_zero, zero_add]
  have hqAh : qA h = C := by
    simp only [qA]
    rw [hgb']
    simp only [evalClass_coe, hCD, mul_one, mul_zero, zero_add,
      add_sub_cancel_right]
  have hqBh : qB h = D := by
    simp only [qB]
    rw [hgb']
    simp only [evalClass_coe, hCD, mul_zero, zero_add]
  constructor
  · rw [hqAg, hqAh]
    simp only [qA]
    rw [hev 1, hev 0]
    ring
  · rw [hqAg, hqBh, hqBg]
    simp only [qB]
    rw [hev 0]
    ring

/-- **仿射商幺半群的 𝔽_p² 忠实表示**：
`toFun q v = ![qA·v₀+qB, qA·v₁]`——`Aff(K)` 左作用
`x ↦ a·x + b` 在 `(截距, 斜率)` 双坐标上的态实现。 -/
private noncomputable def affMonoidRep :
    KFaithfulRep ((quotientMonoid (affineFamily (K := ZMod p))).toSubsemigroup) 2 where
  toFun := fun q v => ![qA q * v 0 + qB q, qA q * v 1]
  map_mul := fun g h => by
    obtain ⟨hA, hB⟩ := aff_coords_mul (g := g) (h := h)
    funext v i
    fin_cases i
    · show qA (g * h) * v 0 + qB (g * h) =
        qA g * (qA h * v 0 + qB h) + qB g
      rw [hA, hB]
      ring
    · show qA (g * h) * v ⟨1, by omega⟩ =
        qA g * (qA h * v ⟨1, by omega⟩)
      rw [hA]
      ring
  injective := fun g h e => by
    have e0 := congrFun (congrFun e ![0, 1]) ⟨0, by omega⟩
    have e1 := congrFun (congrFun e ![0, 1]) ⟨1, by omega⟩
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    rw [mul_zero, zero_add, mul_zero, zero_add] at e0
    rw [mul_one, mul_one] at e1
    exact aff_coords_inj e1 e0

/-- **仿射往返闭合**：商幺半群忠实表示 + 循环向量
`v₀ = ![0, 1]` ⟹ 二维精确摘要（独立路径再造
`affineSummary` 的 D=2 见证）。`ρ(q)![0,1] = ![qB, qA]`
直读截距/斜率坐标，坐标单射（`aff_coords_inj`）即轨道
单射——**循环向量条件的第一个非平凡实例**（`v₁ ≠ 0`
不可缺：`v₁ = 0` 时斜率坐标恒 `0`，`q ↦ ρ(q)v₀` 失去
`a` 的分辨力）。与 `affine_quotient_rep`/`affineSummary`
构成仿射线摘要 ⇄ 表示的完整往返。 -/
theorem affine_rep_backward :
    Nonempty (FiniteSegmentSummary (affineFamily (K := ZMod p)) 2) := by
  refine summary_of_cyclic_rep _ affMonoidRep ![0, 1] ?_
  intro g h e
  have e0 := congrFun e ⟨0, by omega⟩
  have e1 := congrFun e ⟨1, by omega⟩
  simp only [affMonoidRep, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  rw [mul_zero, zero_add, mul_zero, zero_add] at e0
  rw [mul_one, mul_one] at e1
  exact aff_coords_inj e1 e0

end

end Fugue
