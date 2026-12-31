import Fugue.Theorem.ResidualQuotient
import Fugue.Def.QuotientRep
import Fugue.Theorem.EvalQuotientFinite
import Mathlib

/-!
# QuotientResidual：eval 商在全后缀观察下的残差最小性

对任意有限域多项式族 `P`，令状态取为 `quotientMonoid P`，后缀也取同一个
商幺半群，并让后缀通过左乘作用。观察读取作用后商元的点值。由于允许单位
后缀，残差等价不会再合并两个不同的 `evalCon` 类；本文件把这一点形式化为
`quotientResidualEquiv_iff`。这给出 `evalCon` 商作为残差商的一个严格具体实例。
-/

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- 商幺半群上的全后缀观察系统：后缀 `h` 先左乘状态 `q`，观察者在
`t : 𝔽ₚ` 处读取 `h * q` 的函数值。 -/
noncomputable def quotientResidualSystem :
    ResidualActionSystem (quotientMonoid P) (ZMod p) (ZMod p)
      (quotientMonoid P) where
  observe := fun t h q => evalClass (h * q).1 t
  act := fun h q => h * q
  act_one := by
    intro q
    simp
  act_mul := by
    intro h k q
    simp [mul_assoc]
  compatible := by
    intro t h k q
    simp [mul_assoc]

/-- 在包含单位后缀的观察系统中，残差等价恰好等于商元相等。 -/
theorem quotientResidualEquiv_iff {q r : quotientMonoid P} :
    ResidualEquiv (quotientResidualSystem P).toObservationSystem q r ↔
      q = r := by
  constructor
  · intro h
    apply Subtype.ext
    apply evalClass_injective
    funext t
    have ht := h t (1 : quotientMonoid P)
    change evalClass (((1 : quotientMonoid P) * q).1) t =
      evalClass (((1 : quotientMonoid P) * r).1) t at ht
    simpa using ht
  · intro h
    subst h
    exact residualEquiv_refl _ _

/-- 因此 `residualQuotientMk` 在该具体系统上是单射：残差商没有额外压缩。 -/
theorem quotientResidual_mk_injective :
    Function.Injective
      (residualQuotientMk (quotientResidualSystem P).toObservationSystem) := by
  intro q r hqr
  exact (quotientResidualEquiv_iff P).mp (Quotient.exact hqr)

end Fugue
