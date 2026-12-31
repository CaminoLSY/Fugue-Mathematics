  
                                        

                             

                                             
                                                   
                                
                                    
  

import Fugue.Theorem.QuotientCyclicCriterion
import Fugue.Theorem.FrobeniusQuotientRep
import Fugue.Theorem.FrobeniusUnitalQuotient
import Fugue.Theorem.MonomialSummary
import Fugue.Theorem.MonomialUnitalQuotient
import Fugue.Theorem.ResidualSummary
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- 将摘要侧的 `evalFaithfulRep` 沿商幺半群与商半群的同体等式搬运，
得到含幺可观测商上的忠实表示。 -/
noncomputable def evalFaithfulMonoidRep {D : ℕ}
    (W : FaithfulSummaryWitness P D)
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    KFaithfulRep ((quotientMonoid P).toSubsemigroup) D where
  toFun := fun q v =>
    (evalFaithfulRep P W.summary W.eval_faithful).toFun
      ⟨q.1, le_of_eq hsub q.2⟩ v
  map_mul := by
    intro g h
    funext v
    simpa [Function.comp_def] using congrFun
      ((evalFaithfulRep P W.summary W.eval_faithful).map_mul
        ⟨g.1, le_of_eq hsub g.2⟩
        ⟨h.1, le_of_eq hsub h.2⟩) v
  injective := by
    intro g h e
    have e' :
        (evalFaithfulRep P W.summary W.eval_faithful).toFun
            ⟨g.1, le_of_eq hsub g.2⟩ =
          (evalFaithfulRep P W.summary W.eval_faithful).toFun
            ⟨h.1, le_of_eq hsub h.2⟩ := by
      funext v
      exact congrFun e v
    have hq := (evalFaithfulRep P W.summary W.eval_faithful).injective e'
    exact Subtype.ext (congrArg (fun q : quotientSemigroup P => q.1) hq)

/-- **同维桥接正向半定理**：带 eval-忠实性和可达态分离条件的 `D` 维摘要，
在商幺半群已经退化为商半群时，给出同一维数的循环忠实表示。 -/
theorem cyclic_rep_of_faithful_summary {D : ℕ}
    (W : FaithfulSummaryWitness P D)
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    Nonempty (KFaithfulCyclicRep
      ((quotientMonoid P).toSubsemigroup) D) := by
  refine ⟨{
    rep := evalFaithfulMonoidRep P W hsub
    v₀ := W.v₀
    cyclic := ?_ }⟩
  intro g h e
  let g' : quotientSemigroup P := ⟨g.1, le_of_eq hsub g.2⟩
  let h' : quotientSemigroup P := ⟨h.1, le_of_eq hsub h.2⟩
  have e' :
      W.summary.merge W.v₀ (quotientState P W.summary g') =
        W.summary.merge W.v₀ (quotientState P W.summary h') := by
    simpa [evalFaithfulMonoidRep, evalFaithfulRep, g', h', Function.comp_def]
      using e
  have hev := W.separating_on_reachable
    (segRep P g').2 (segRep P h').2 e'
  have hquot :
      ((finψC P (segRep P g').2) :
        (evalCon (ZMod p)).Quotient) =
      ((finψC P (segRep P h').2) :
        (evalCon (ZMod p)).Quotient) :=
    (Con.eq (evalCon (ZMod p))).mpr hev
  have hclass : g'.1 = h'.1 := by
    calc
      g'.1 = ((finψC P (segRep P g').2) :
        (evalCon (ZMod p)).Quotient) := (segRep_spec P g').2.symm
      _ = ((finψC P (segRep P h').2) :
        (evalCon (ZMod p)).Quotient) := hquot
      _ = h'.1 := (segRep_spec P h').2
  apply Subtype.ext
  simpa [g', h'] using hclass

/-- **同维桥接定理**：在商幺半群退化为商半群的条件下，
`FaithfulSummaryWitness` 与带循环向量的忠实表示在每个固定维数 `D`
上等价。这里的摘要侧分离条件只要求可达态，正好匹配反向构造。 -/
theorem faithful_summary_iff_cyclic_rep {D : ℕ}
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    Nonempty (FaithfulSummaryWitness P D) ↔
      Nonempty (KFaithfulCyclicRep
        ((quotientMonoid P).toSubsemigroup) D) := by
  constructor
  · rintro ⟨W⟩
    exact cyclic_rep_of_faithful_summary P W hsub
  · rintro ⟨R⟩
    exact faithful_summary_of_cyclic_rep P R.rep R.v₀ R.cyclic

/-- **维数集合等价**：同一假设下，所有可行摘要维数与所有可行循环表示
维数完全相同。这是最小维数定律的桥接层版本。 -/
theorem faithful_summary_exists_iff_cyclic_rep_exists
    (hsub : (quotientMonoid P).toSubsemigroup = quotientSemigroup P) :
    (∃ D : ℕ, Nonempty (FaithfulSummaryWitness P D)) ↔
      (∃ D : ℕ, Nonempty (KFaithfulCyclicRep
        ((quotientMonoid P).toSubsemigroup) D)) := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D, (faithful_summary_iff_cyclic_rep P hsub).mp hD⟩
  · rintro ⟨D, hD⟩
    exact ⟨D, (faithful_summary_iff_cyclic_rep P hsub).mpr hD⟩

/-- Frobenius 的摘要满足新的可达态分离条件：`v₀ = 0` 时，`merge` 直接
读出两个段的和，而 Frobenius 的 eval 闭式正由这个和决定。 -/
theorem frobenius_faithful_summary_witness :
    Nonempty (FaithfulSummaryWitness
      (frobeniusP : ZMod p → Polynomial (ZMod p)) 1) := by
  refine ⟨{
    summary := frobeniusSummary
    eval_faithful := frobeniusSummary_eval_faithful
    v₀ := fun _ => 0
    separating_on_reachable := ?_ }⟩
  intro m n x y h t
  have h0 := congrFun h (0 : Fin 1)
  have hsum : (∑ i : Fin m, x i) = ∑ i : Fin n, y i := by
    simpa [frobeniusSummary] using h0
  rw [finψ_frobenius_eval, finψ_frobenius_eval, hsum]

/-- 将 Frobenius 的已有 `D=1` 摘要通过新的同维桥接定理重新组织为
循环忠实表示见证；这是新结构的第一个实例回归。 -/
theorem frobenius_cyclic_rep_bridge :
    Nonempty (KFaithfulCyclicRep
      ((quotientMonoid (frobeniusP : ZMod p → Polynomial (ZMod p))).toSubsemigroup) 1) := by
  obtain ⟨W⟩ := frobenius_faithful_summary_witness (p := p)
  exact cyclic_rep_of_faithful_summary
    (frobeniusP : ZMod p → Polynomial (ZMod p)) W
    frobenius_quotient_monoid_eq_semigroup

/-- 单项式的摘要也满足可达态分离条件：`![1,1]` 是 `merge` 的左单位，
所以轨道相等先给出摘要态相等，再由摘要精确性给出 eval 商相等。 -/
theorem monomial_faithful_summary_witness :
    Nonempty (FaithfulSummaryWitness
      (monomialFamily (K := ZMod p)) 2) := by
  refine ⟨{
    summary := monomialSummary
    eval_faithful := monomialSummary_eval_faithful
    v₀ := ![1, 1]
    separating_on_reachable := ?_ }⟩
  intro m n x y h t
  have hσ : monomialSummary.σ m x = monomialSummary.σ n y := by
    simpa only [monomialSummary_merge_unit] using h
  calc
    (finψ (monomialFamily (K := ZMod p)) x).eval t =
        monomialSummary.eval (monomialSummary.σ m x) t :=
      (monomialSummary.exact m x t).symm
    _ = monomialSummary.eval (monomialSummary.σ n y) t := by rw [hσ]
    _ = (finψ (monomialFamily (K := ZMod p)) y).eval t :=
      monomialSummary.exact n y t

/-- 单项式的 `D=2` 摘要通过新桥接定理得到同维循环忠实表示，
从而把 Frobenius 的加法型和单项式的半直积型放进同一接口。 -/
theorem monomial_cyclic_rep_bridge :
    Nonempty (KFaithfulCyclicRep
      ((quotientMonoid (monomialFamily (K := ZMod p))).toSubsemigroup) 2) := by
  obtain ⟨W⟩ := monomial_faithful_summary_witness (p := p)
  exact cyclic_rep_of_faithful_summary
    (monomialFamily (K := ZMod p)) W
    monomial_quotient_monoid_eq_semigroup

/-! 具体残差商实例：Frobenius 与单项式摘要的状态映射都在对应的
段观察残差商上给出单射因子。这样 `EvalFaithful` 和可达态分离不再只是
桥接结构体中的字段，而是可直接用于残差商容量下界的定理。 -/

theorem frobenius_residual_summary_factor_injective :
    Nonempty {W : FaithfulSummaryWitness
        (frobeniusP : ZMod p → Polynomial (ZMod p)) 1 //
      Function.Injective
        (residualSummaryFactor
          (frobeniusP : ZMod p → Polynomial (ZMod p))
          W.summary W.eval_faithful)} := by
  obtain ⟨W⟩ := frobenius_faithful_summary_witness (p := p)
  exact ⟨⟨W, faithfulSummary_residual_factor_injective
    (frobeniusP : ZMod p → Polynomial (ZMod p)) W⟩⟩

theorem monomial_residual_summary_factor_injective :
    Nonempty {W : FaithfulSummaryWitness
        (monomialFamily (K := ZMod p)) 2 //
      Function.Injective
        (residualSummaryFactor
          (monomialFamily (K := ZMod p))
          W.summary W.eval_faithful)} := by
  obtain ⟨W⟩ := monomial_faithful_summary_witness (p := p)
  exact ⟨⟨W, faithfulSummary_residual_factor_injective
    (monomialFamily (K := ZMod p)) W⟩⟩

end Fugue
