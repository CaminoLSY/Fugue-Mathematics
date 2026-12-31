/-
# FrobeniusQuotientRep：eval-商 ≅ (ZMod p,+) 忠实作用于 𝔽_p¹

修正版母定理（`QuotientMotherConjecture`）的**首个完整验证实例**：

- `frobenius_quotient_rep`：商半群 `(ZMod p,+)` 经
  `v ↦ v + s·1` 忠实作用于 `𝔽_p¹`——平移 `s` 的阶恰为 `p`。
  **这在 ℝ¹ 上不可能**（ℝ 无 `p ≥ 3` 阶连续自映射，最小 ℝ-表示
  是 ℝ² 旋转）——证实表示维数必须在 `K^D` 范畴衡量，
  这正是 `KFaithfulRep` 与 `FaithfulRep` 的分工。
- `frobenius_quotient_mother`：配合 `frobeniusSummary`（D=1），
  修正版猜想两侧同以 `D = 1` 见证——而原始猜想右项
  （半群自身 ℝ^D-表示）在 D=1 为假，修正版恢复等维。
-/

import Fugue.Def.QuotientRep
import Fugue.Theorem.FiniteCollapse
import Fugue.Theorem.FrobeniusQuotient
import Fugue.Theorem.QuotientRepForward
import Mathlib

namespace Fugue

variable {p : ℕ} [Fact p.Prime]

/-- 商元的移位坐标：`⟦a⟧ ↦ a.eval 0`。良定义性直接来自
`evalCon`——等价元在 0 点求值相等；frobenius 正规形下即 `shift`。 -/
private noncomputable def qshift : EvalQuotient (ZMod p) → ZMod p :=
  Quotient.lift (fun a : PolyComp (ZMod p) => PolyComp.eval a 0)
    (fun _ _ hab => hab 0)

private lemma qshift_coe (a : PolyComp (ZMod p)) :
    qshift ((a : (evalCon (ZMod p)).Quotient)) = PolyComp.eval a 0 := rfl

/-- 商半群元的代表元与坐标：像中元皆 `⟦a⟧`，`a` 为复合半群元，
`qshift` 即其 `FrobeniusRep.shift`。 -/
private lemma qshift_spec
    (g : quotientSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) :
    ∃ a : PolyComp (ZMod p),
      ∃ ha : a ∈ compSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p)),
        g.1 = ((a : (evalCon (ZMod p)).Quotient)) ∧
        qshift g.1 = FrobeniusRep.shift p ⟨a, ha⟩ := by
  obtain ⟨a, ha, hmk⟩ := Subsemigroup.mem_map.mp g.2
  have hga : g.1 = ((a : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) :=
    hmk.symm
  refine ⟨a, ha, hga, ?_⟩
  rw [hga, qshift_coe, frobenius_eval_form ⟨a, ha⟩, zero_add]

/-- **eval-商忠实作用于 𝔽_p¹**：`v ↦ v + qshift·1`。
阶为 p 的平移在 ℝ¹ 不存在——商半群的忠实表示维数必须按 `K^D`
范畴计。修正版猜想的首个等维实例（D = 1 = `frobeniusSummary`）。 -/
theorem frobenius_quotient_rep :
    Nonempty (KFaithfulRep (quotientSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) 1) := by
  refine ⟨{ toFun := fun g v => fun i => v i + qshift g.1
            map_mul := ?_
            injective := ?_ }⟩
  · intro g h
    obtain ⟨a, ha, hga, _⟩ := qshift_spec g
    obtain ⟨b, hb, hgb, _⟩ := qshift_spec h
    funext v i
    show v i + qshift (g * h).1 = v i + qshift h.1 + qshift g.1
    have hmul : (g * h).1 =
        ((a * b : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) := by
      have h1 : (g * h).1 = g.1 * h.1 := rfl
      rw [h1, hga, hgb, ← Con.coe_mul]
    rw [hmul, qshift_coe, PolyComp.eval_mul, hga, hgb]
    simp only [qshift_coe]
    rw [frobenius_eval_form ⟨a, ha⟩, frobenius_eval_form ⟨a, ha⟩ 0,
      frobenius_eval_form ⟨b, hb⟩ 0]
    simp only [zero_add]
    exact (add_assoc _ _ _).symm
  · intro g h e
    obtain ⟨a, ha, hga, hsa⟩ := qshift_spec g
    obtain ⟨b, hb, hgb, hsb⟩ := qshift_spec h
    have e0 := congrFun (congrFun e (0 : Fin 1 → ZMod p)) 0
    have es : qshift g.1 = qshift h.1 := by simpa using e0
    rw [hsa, hsb] at es
    have hab : evalCon (ZMod p) a b :=
      (frobenius_evalCon_iff_shift ⟨a, ha⟩ ⟨b, hb⟩).mpr es
    have hquot : ((a : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) =
        ((b : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) :=
      (Con.eq (evalCon (ZMod p))).mpr hab
    exact Subtype.ext (hga.trans (hquot.trans hgb.symm))

/-- **修正版母定理首个完整验证**：`frobeniusP` 两侧同以 `D = 1`
见证——`frobeniusSummary`（摘要）与 `frobenius_quotient_rep`
（商半群 𝔽_p¹-表示）。原始猜想在该族上等维失败（摘要 D=1 vs
半群 ℝ-表示需 D=2），修正版在 eval-商 + `K^D` 范畴下恢复。 -/
theorem frobenius_quotient_mother :
    QuotientMotherConjecture (frobeniusP : ZMod p → Polynomial (ZMod p)) :=
  ⟨fun _ => ⟨1, frobenius_quotient_rep⟩,
    fun _ => ⟨1, ⟨frobeniusSummary⟩⟩⟩

/-- `frobeniusSummary` 是 eval-忠实的：`finψ` 的 eval 闭式
`t ↦ t + ∑xᵢ` 使 eval-等价 ⟺ 和相等——`σ = ∑` 只读该和。
商版 ⟹（`quotient_rep_of_eval_faithful`）的首个实例检验。 -/
theorem frobeniusSummary_eval_faithful :
    (frobeniusSummary (p := p)).EvalFaithful := by
  intro m n x y hev
  have h0 := hev 0
  rw [finψ_frobenius_eval, finψ_frobenius_eval, zero_add, zero_add] at h0
  funext i
  show (∑ j : Fin m, x j) = (∑ j : Fin n, y j)
  exact h0

/-- **商版 ⟹ 二次实例化**：由 eval-忠实的 `frobeniusSummary`
经 `quotient_rep_of_eval_faithful` 独立再造 `KFaithfulRep`——
与 `frobenius_quotient_rep` 的显式构造互为验证。 -/
theorem frobenius_rep_forward :
    Nonempty (KFaithfulRep (quotientSemigroup (frobeniusP : ZMod p → Polynomial (ZMod p))) 1) :=
  quotient_rep_of_eval_faithful frobeniusP frobeniusSummary
    frobeniusSummary_eval_faithful

end Fugue
