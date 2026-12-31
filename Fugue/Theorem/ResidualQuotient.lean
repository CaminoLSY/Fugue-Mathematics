/-
# ResidualQuotient：未来观察诱导的残差等价

本文件只固定残差商的最小接口。它不预先假设具体的多项式族、后缀作用或表示
范畴，从而可以作为 `evalCon`、有限变换表和受限表示容量之间的共同底层对象。
-/

import Mathlib

namespace Fugue

structure ObservationSystem (S Y O H : Type*) where
  observe : O → H → S → Y

/-! 带后缀作用的观察系统。`compatible` 表示先作用一个后缀，再观察另一个
后缀，等价于把两个后缀复合后一次观察。 -/
structure ResidualActionSystem (S Y O H : Type*) [Monoid H]
    extends ObservationSystem S Y O H where
  act : H → S → S
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ h k x, act (h * k) x = act h (act k x)
  compatible : ∀ o h k x, observe o k (act h x) = observe o (k * h) x

def ResidualEquiv {S Y O H : Type*} (sys : ObservationSystem S Y O H)
    (x y : S) : Prop :=
  ∀ o h, sys.observe o h x = sys.observe o h y

theorem residualEquiv_refl {S Y O H : Type*} (sys : ObservationSystem S Y O H)
    (x : S) : ResidualEquiv sys x x := by
  intro o h
  rfl

theorem residualEquiv_symm {S Y O H : Type*} (sys : ObservationSystem S Y O H)
    {x y : S} (hxy : ResidualEquiv sys x y) : ResidualEquiv sys y x := by
  intro o h
  exact (hxy o h).symm

theorem residualEquiv_trans {S Y O H : Type*} (sys : ObservationSystem S Y O H)
    {x y z : S} (hxy : ResidualEquiv sys x y) (hyz : ResidualEquiv sys y z) :
    ResidualEquiv sys x z := by
  intro o h
  exact (hxy o h).trans (hyz o h)

theorem residualEquiv_equivalence {S Y O H : Type*}
    (sys : ObservationSystem S Y O H) : Equivalence (ResidualEquiv sys) := by
  exact ⟨residualEquiv_refl sys, @residualEquiv_symm _ _ _ _ sys,
    @residualEquiv_trans _ _ _ _ sys⟩

theorem residualEquiv_act {S Y O H : Type*} [Monoid H]
    (sys : ResidualActionSystem S Y O H) {x y : S}
    (hxy : ResidualEquiv sys.toObservationSystem x y) (h : H) :
    ResidualEquiv sys.toObservationSystem (sys.act h x) (sys.act h y) := by
  intro o k
  rw [sys.compatible o h k x, sys.compatible o h k y]
  exact hxy o (k * h)

def residualSetoid {S Y O H : Type*}
    (sys : ObservationSystem S Y O H) : Setoid S where
  r := ResidualEquiv sys
  iseqv := residualEquiv_equivalence sys

def ResidualQuotient {S Y O H : Type*}
    (sys : ObservationSystem S Y O H) := Quotient (residualSetoid sys)

def residualQuotientMk {S Y O H : Type*}
    (sys : ObservationSystem S Y O H) (x : S) : ResidualQuotient sys :=
  Quotient.mk (residualSetoid sys) x

/-!
## 残差商的规范因子化

`ResidualQuotient` 不只是一个可以承载作用的商：它是所有“只依赖残差类”
摘要的规范初始对象。下面的三个结果把这句话拆成可复用的形式化接口：

* `residualFactor`：任何对残差等价类常值的摘要都下降到商；
* `residualFactor_unique`：下降映射由原摘要唯一决定；
* `residualFactor_injective_iff`：下降映射单射，恰当摘要正好分离全部残差类。

这一步不假设有限性、具体多项式族或表示范畴，因此可作为后续
`d_set`、`d_aff`、`d_lin` 比较的共同语义底座。
-/

/-- 摘要 `f` 对残差等价类常值时的商因子。 -/
def residualFactor {S Y O H T : Type*}
    (sys : ObservationSystem S Y O H) (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys x y → f x = f y) :
    ResidualQuotient sys → T :=
  Quotient.lift f (by
    intro x y hxy
    exact hf x y hxy)

@[simp] theorem residualFactor_mk {S Y O H T : Type*}
    (sys : ObservationSystem S Y O H) (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys x y → f x = f y) (x : S) :
    residualFactor sys f hf (residualQuotientMk sys x) = f x := by
  rfl

/-- 因子化的唯一性：任何在商生成元上恢复 `f` 的映射都等于规范因子。 -/
theorem residualFactor_unique {S Y O H T : Type*}
    (sys : ObservationSystem S Y O H) (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys x y → f x = f y)
    (g : ResidualQuotient sys → T)
    (hg : ∀ x, g (residualQuotientMk sys x) = f x) :
    g = residualFactor sys f hf := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change g (residualQuotientMk sys x) =
    residualFactor sys f hf (residualQuotientMk sys x)
  rw [hg]
  rfl

/-- 摘要对残差类完备（其碰撞不会超出残差等价）的定义。 -/
def ResidualComplete {S Y O H T : Type*}
    (sys : ObservationSystem S Y O H) (f : S → T) : Prop :=
  ∀ ⦃x y⦄, f x = f y → ResidualEquiv sys x y

/-- 若 `f` 恰好分离所有残差类，则其商因子是单射。 -/
theorem residualFactor_injective
    {S Y O H T : Type*} (sys : ObservationSystem S Y O H)
    (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys x y → f x = f y)
    (hcomplete : ResidualComplete sys f) :
    Function.Injective (residualFactor sys f hf) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x r
  refine Quotient.inductionOn r ?_
  intro y hqr
  apply Quotient.sound
  apply hcomplete
  change residualFactor sys f hf (residualQuotientMk sys x) =
    residualFactor sys f hf (residualQuotientMk sys y) at hqr
  simpa only [residualFactor_mk] using hqr

/-- 完备性也可由商因子的单射性反推出；合起来得到
`Injective (residualFactor ...) ↔ ResidualComplete sys f`。 -/
theorem residualComplete_of_factor_injective
    {S Y O H T : Type*} (sys : ObservationSystem S Y O H)
    (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys x y → f x = f y)
    (hinj : Function.Injective (residualFactor sys f hf)) :
    ResidualComplete sys f := by
  intro x y hxy
  have hq : residualQuotientMk sys x = residualQuotientMk sys y := by
    apply hinj
    simpa only [residualFactor_mk] using hxy
  exact Quotient.exact hq

/-- 残差商因子单射的精确判据。 -/
theorem residualFactor_injective_iff
    {S Y O H T : Type*} (sys : ObservationSystem S Y O H)
    (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys x y → f x = f y) :
    Function.Injective (residualFactor sys f hf) ↔ ResidualComplete sys f := by
  constructor
  · exact residualComplete_of_factor_injective sys f hf
  · intro hcomplete
    exact residualFactor_injective sys f hf hcomplete

def residualQuotientAct {S Y O H : Type*} [Monoid H]
    (sys : ResidualActionSystem S Y O H) (h : H) :
    ResidualQuotient sys.toObservationSystem → ResidualQuotient sys.toObservationSystem :=
  Quotient.lift
    (fun x => residualQuotientMk sys.toObservationSystem (sys.act h x))
    (by
      intro x y hxy
      change ResidualEquiv sys.toObservationSystem x y at hxy
      exact Quotient.sound (s := residualSetoid sys.toObservationSystem)
        (residualEquiv_act sys hxy h))

@[simp] theorem residualQuotientAct_mk {S Y O H : Type*} [Monoid H]
    (sys : ResidualActionSystem S Y O H) (h : H) (x : S) :
    residualQuotientAct sys h (residualQuotientMk sys.toObservationSystem x) =
      residualQuotientMk sys.toObservationSystem (sys.act h x) := by
  apply Quotient.sound
  exact residualEquiv_refl sys.toObservationSystem (sys.act h x)

/-- 因子化映射与后缀作用交换：若摘要 `f` 将状态作用映到目标上的
`actT`，则其残差商因子自动是作用等变的。这是残差商从语义商升级为
表示对象所需的自然性定律。 -/
theorem residualFactor_act {S Y O H T : Type*} [Monoid H]
    (sys : ResidualActionSystem S Y O H) (f : S → T)
    (hf : ∀ x y, ResidualEquiv sys.toObservationSystem x y → f x = f y)
    (actT : H → T → T)
    (hact : ∀ h x, f (sys.act h x) = actT h (f x))
    (h : H) (q : ResidualQuotient sys.toObservationSystem) :
    residualFactor sys.toObservationSystem f hf
        (residualQuotientAct sys h q) =
      actT h (residualFactor sys.toObservationSystem f hf q) := by
  refine Quotient.inductionOn q ?_
  intro x
  change residualFactor sys.toObservationSystem f hf
      (residualQuotientAct sys h
        (residualQuotientMk sys.toObservationSystem x)) =
    actT h (residualFactor sys.toObservationSystem f hf
      (residualQuotientMk sys.toObservationSystem x))
  rw [residualQuotientAct_mk]
  simp only [residualFactor_mk]
  exact hact h x

theorem residualQuotientAct_one {S Y O H : Type*} [Monoid H]
    (sys : ResidualActionSystem S Y O H) (q : ResidualQuotient sys.toObservationSystem) :
    residualQuotientAct sys 1 q = q := by
  refine Quotient.inductionOn q ?_
  intro x
  apply Quotient.sound
  rw [sys.act_one]

theorem residualQuotientAct_mul {S Y O H : Type*} [Monoid H]
    (sys : ResidualActionSystem S Y O H) (h k : H)
    (q : ResidualQuotient sys.toObservationSystem) :
    residualQuotientAct sys (h * k) q =
      residualQuotientAct sys h (residualQuotientAct sys k q) := by
  refine Quotient.inductionOn q ?_
  intro x
  apply Quotient.sound
  rw [sys.act_mul]

end Fugue
