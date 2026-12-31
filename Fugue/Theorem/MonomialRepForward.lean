/- **单项式族的商表示实例化与母定理验证**——`monomialSummary`
eval-忠实（`monomialSummary_eval_faithful`）⟹ 商版 ⟹
（`quotient_rep_of_eval_faithful`）给出 `quotientSemigroup
monomialFamily` 的 `𝔽_p²` 忠实表示：`p²−p+1` 元商半群
（`ff_monomial_quotient_card`）嵌入 `End(𝔽_p²)`。

配合 `monomialSummary`（D = 2 摘要）与 `monomial_summary_min_dim`
（两侧最小维数均为 2），完成**修正版母定理的第二个完整验证实例**
——首为 frobenius（`frobenius_quotient_mother`，两侧 D_min = 1）。 -/
import Fugue.Theorem.MonomialSummary
import Fugue.Theorem.QuotientRepForward

namespace Fugue

section

variable {p : ℕ} [Fact p.Prime]

/-- **商版 ⟹ 的单项式实例**：`quotientSemigroup monomialFamily`
忠实作用于 `𝔽_p²`——`p²−p+1` 元半群经 `toFun q v = merge(v, σ̄q)`
嵌入 `End(𝔽_p²)`。 -/
theorem monomial_quotient_rep :
    Nonempty (KFaithfulRep
      (quotientSemigroup (monomialFamily (K := ZMod p))) 2) :=
  quotient_rep_of_eval_faithful (monomialFamily (K := ZMod p))
    monomialSummary monomialSummary_eval_faithful

/-- **修正版母定理第二验证实例**：单项式族两侧同取 `D = 2`——
`monomialSummary` 见证左项，`monomial_quotient_rep` 见证右项，
`monomial_summary_min_dim` 钉死两侧最小维数一致。 -/
theorem monomial_quotient_mother :
    QuotientMotherConjecture (monomialFamily (K := ZMod p)) := by
  constructor
  · exact fun _ => ⟨2, monomial_quotient_rep⟩
  · exact fun _ => ⟨2, ⟨monomialSummary⟩⟩

end

end Fugue
