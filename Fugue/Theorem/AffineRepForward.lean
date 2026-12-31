/- **仿射族的商表示实例化与母定理验证**——`affineSummary`
eval-忠实（`affineSummary_eval_faithful`）⟹ 商版 ⟹
（`quotient_rep_of_eval_faithful`）给出 `quotientSemigroup
affineFamily` 的 `𝔽_p²` 忠实表示：`p²` 元商半群
（`affine_quotient_card`）嵌入 `End(𝔽_p²)`。

配合 `affineSummary`（D = 2 摘要）与 `affine_summary_min_dim`
（两侧最小维数均为 2），完成**修正版母定理的第三个完整
验证实例**——前为 frobenius（D_min = 1）与单项式（D_min = 2）。
仿射是首个**非交换群核**实例：群核 `Aff(K) ≅ Kˣ ⋉ K`
（`affine_isUnit_iff`），商半群 ≅ `K ⋊ K` 仿射幺半群。 -/
import Fugue.Theorem.AffineSummary
import Fugue.Theorem.QuotientRepForward

namespace Fugue

section

variable {p : ℕ} [Fact p.Prime]

/-- **商版 ⟹ 的仿射实例**：`quotientSemigroup affineFamily`
忠实作用于 `𝔽_p²`——`p²` 元商半群经
`toFun q v = merge(v, σ̄q)` 嵌入 `End(𝔽_p²)`，
merge 为 `Aff(K)` 半直积律 `(b₁,a₁)⋄(b₂,a₂) = (a₂b₁+b₂, a₂a₁)`。 -/
theorem affine_quotient_rep :
    Nonempty (KFaithfulRep
      (quotientSemigroup (affineFamily (K := ZMod p))) 2) :=
  quotient_rep_of_eval_faithful (affineFamily (K := ZMod p))
    affineSummary affineSummary_eval_faithful

/-- **修正版母定理第三验证实例**：仿射族两侧同取 `D = 2`——
`affineSummary` 见证左项，`affine_quotient_rep` 见证右项，
`affine_summary_min_dim` 钉死两侧最小维数一致（一切素数含
`p = 2`）。三种商结构型全部完成往返：frobenius 加法群 /
单项式半群 / 仿射群核。 -/
theorem affine_quotient_mother :
    QuotientMotherConjecture (affineFamily (K := ZMod p)) := by
  constructor
  · exact fun _ => ⟨2, affine_quotient_rep⟩
  · exact fun _ => ⟨2, ⟨affineSummary⟩⟩

end

end Fugue
