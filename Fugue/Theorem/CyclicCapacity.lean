/-
# CyclicCapacity：集合、仿射、线性和对角 merge 的最小维数

数值取 `WithTop ℕ`：零维可行取 `0`，所有有限维均不可行取 `⊤`。
不假设维数补零，也不把集合层的计数定律推广到受限表示类别。
-/

import Fugue.Theorem.MinimumDimension
import Fugue.Theorem.AffineLinearGap
import Fugue.Theorem.PerfectPacking
import Fugue.Theorem.OrbitMergeClassification
import Fugue.Theorem.FrobeniusMergeObstruction
import Fugue.Theorem.ResidualRefinement

namespace Fugue

open scoped Classical

noncomputable def setCyclicDimension (M K : Type*) [Monoid M] : WithTop ℕ :=
  minimumDimension (fun d => Nonempty (FiniteCyclicRep M (Fin d → K)))

noncomputable def affineCyclicDimension (M K : Type*) [Monoid M] [Semiring K] :
    WithTop ℕ :=
  minimumDimension (fun d => Nonempty (AffineCyclicRep M K d))

noncomputable def linearCyclicDimension (M K : Type*) [Monoid M] [Semiring K] :
    WithTop ℕ :=
  minimumDimension (fun d => Nonempty (LinearCyclicRep M K d))

/-- 此处只度量仓内的对角等变 merge 类别，不度量所有顺序合并。 -/
noncomputable def diagonalMergeDimension (M K : Type*) [Monoid M] [Semiring K] :
    WithTop ℕ :=
  minimumDimension (fun d => Nonempty (CyclicMergeRep M K d))

theorem set_dimension_le_affine_dimension
    (M K : Type*) [Monoid M] [Semiring K] :
    setCyclicDimension M K ≤ affineCyclicDimension M K :=
  minimumDimension_mono (fun _ h => h.map AffineCyclicRep.toFiniteCyclicRep)

theorem affine_dimension_le_linear_dimension
    (M K : Type*) [Monoid M] [Semiring K] :
    affineCyclicDimension M K ≤ linearCyclicDimension M K :=
  minimumDimension_mono (fun _ h => h.map LinearCyclicRep.toAffineCyclicRep)

theorem linear_dimension_le_diagonal_merge_dimension
    (M K : Type*) [Monoid M] [Semiring K] :
    linearCyclicDimension M K ≤ diagonalMergeDimension M K :=
  minimumDimension_mono (fun _ h => h.map CyclicMergeRep.rep)

theorem linear_dimension_le_affine_dimension_add_one
    (M K : Type*) [Monoid M] [CommSemiring K] :
    linearCyclicDimension M K ≤ affineCyclicDimension M K + 1 :=
  minimumDimension_le_add_one (fun _ h => affine_nonempty_to_linear_nonempty h)

theorem affine_dimension_eq_top_iff_linear_dimension_eq_top
    (M K : Type*) [Monoid M] [CommSemiring K] :
    affineCyclicDimension M K = ⊤ ↔ linearCyclicDimension M K = ⊤ := by
  simp only [affineCyclicDimension, linearCyclicDimension, minimumDimension_eq_top_iff]
  constructor
  · intro ha ⟨d, hd⟩
    exact ha ⟨d, hd.map LinearCyclicRep.toAffineCyclicRep⟩
  · intro hl ⟨d, hd⟩
    exact hl ⟨d + 1, affine_nonempty_to_linear_nonempty hd⟩

/-- 有限仿射容量时，真正的数值间隙只能是零或一。 -/
theorem affine_linear_dimension_zero_one
    {M K : Type*} [Monoid M] [CommSemiring K]
    (h : ∃ d, Nonempty (AffineCyclicRep M K d)) :
    linearCyclicDimension M K = affineCyclicDimension M K ∨
      linearCyclicDimension M K = affineCyclicDimension M K + 1 := by
  have hl : ∃ d, Nonempty (LinearCyclicRep M K d) := by
    obtain ⟨d, hd⟩ := h
    exact ⟨d + 1, affine_nonempty_to_linear_nonempty hd⟩
  have hlo := affine_dimension_le_linear_dimension M K
  have hhi := linear_dimension_le_affine_dimension_add_one M K
  simp only [affineCyclicDimension, linearCyclicDimension,
    minimumDimension_of_exists h, minimumDimension_of_exists hl] at hlo hhi ⊢
  have hlo' : Nat.find h ≤ Nat.find hl := by exact_mod_cast hlo
  have hhi' : Nat.find hl ≤ Nat.find h + 1 := by exact_mod_cast hhi
  rcases (show Nat.find hl = Nat.find h ∨ Nat.find hl = Nat.find h + 1 by omega)
    with he | he
  · exact Or.inl (congrArg (fun n : ℕ => (n : WithTop ℕ)) he)
  · right
    exact_mod_cast he

theorem affine_linear_dimension_eq_of_card_ne_zero
    (G K : Type*) [Group G] [Fintype G] [Field K]
    (hcard : (Fintype.card G : K) ≠ 0) :
    affineCyclicDimension G K = linearCyclicDimension G K :=
  minimumDimension_congr (fun _ => affine_linear_nonempty_iff_of_card_ne_zero hcard)

theorem affine_dimension_transport
    {M N K : Type*} [Monoid M] [Monoid N] [Semiring K] (e : M ≃* N) :
    affineCyclicDimension M K = affineCyclicDimension N K := by
  apply minimumDimension_congr
  intro d
  exact ⟨fun h => h.map (AffineCyclicRep.transport e),
    fun h => h.map (AffineCyclicRep.transport e.symm)⟩

theorem linear_dimension_transport
    {M N K : Type*} [Monoid M] [Monoid N] [Semiring K] (e : M ≃* N) :
    linearCyclicDimension M K = linearCyclicDimension N K := by
  apply minimumDimension_congr
  intro d
  exact ⟨fun h => h.map (LinearCyclicRep.transport e),
    fun h => h.map (LinearCyclicRep.transport e.symm)⟩

/-! ## 集合层的计数容量与观察细化 -/

/-- 任意有限幺半群的循环变换容量恰好等于状态基数界。 -/
theorem finite_cyclic_rep_iff_card_le
    {M K : Type*} [Monoid M] [Fintype M] [Fintype K] (d : ℕ) :
    Nonempty (FiniteCyclicRep M (Fin d → K)) ↔
      Fintype.card M ≤ Fintype.card K ^ d := by
  constructor
  · rintro ⟨R⟩
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective _ R.cyclic
  · intro h
    apply finiteCyclicRep_of_card_le d
    simpa only [Fintype.card_fun, Fintype.card_fin] using h

/-- 纯计数层的最小维数，允许零状态和不足以编码的字母表。 -/
noncomputable def finiteStateDimension (alphabetSize stateCount : ℕ) : WithTop ℕ :=
  minimumDimension (fun d => stateCount ≤ alphabetSize ^ d)

theorem set_dimension_eq_counting_dimension
    (M K : Type*) [Monoid M] [Fintype M] [Fintype K] :
    setCyclicDimension M K = finiteStateDimension (Fintype.card K) (Fintype.card M) :=
  minimumDimension_congr finite_cyclic_rep_iff_card_le

theorem finiteStateDimension_mono {p a b : ℕ} (h : a ≤ b) :
    finiteStateDimension p a ≤ finiteStateDimension p b :=
  minimumDimension_mono (fun _ hd => h.trans hd)

/-- 这里只对有限残差商定义计数容量，避免 `Nat.card` 在无限类型上取零的歧义。 -/
noncomputable def residualSetDimension {S Y O H : Type*}
    (alphabetSize : ℕ) (obs : ObservationSystem S Y O H)
    [Finite (ResidualQuotient obs)] : WithTop ℕ :=
  finiteStateDimension alphabetSize (Nat.card (ResidualQuotient obs))

/-- 观察细化的数值单调性仅在集合计数层成立；不推断线性商表示可下降。 -/
theorem residual_set_dimension_mono {S Y O H : Type*}
    (p : ℕ) (fine coarse : ObservationSystem S Y O H)
    (href : ResidualRefines fine coarse)
    [Finite (ResidualQuotient fine)] [Finite (ResidualQuotient coarse)] :
    residualSetDimension p coarse ≤ residualSetDimension p fine :=
  finiteStateDimension_mono (residualQuotient_card_le_of_refines fine coarse href)

/-! ## 无限族与具体 Frobenius 容量谱 -/

theorem vector_translation_set_dimension
    {p n : ℕ} [Fact p.Prime] :
    setCyclicDimension (Multiplicative (Fin n → ZMod p)) (ZMod p) = (n : WithTop ℕ) := by
  apply minimumDimension_eq_coe_iff.mpr
  constructor
  · apply (finite_cyclic_rep_iff_card_le n).mpr
    simp [Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]
  · intro d hd h
    have hcard := (finite_cyclic_rep_iff_card_le d).mp h
    have hpow : p ^ n ≤ p ^ d := by
      simpa [Fintype.card_fin, Fintype.card_multiplicative, ZMod.card] using hcard
    exact (Nat.not_le_of_lt
      (Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt hd)) hpow

theorem vector_translation_numeric_gap
    {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    affineCyclicDimension (Multiplicative (Fin n → ZMod p)) (ZMod p) = (n : WithTop ℕ) ∧
      linearCyclicDimension (Multiplicative (Fin n → ZMod p)) (ZMod p) =
        ((n + 1 : ℕ) : WithTop ℕ) := by
  obtain ⟨ha, hna, hl, hnl⟩ := vector_translation_capacity_gap (p := p) hn
  exact ⟨minimumDimension_eq_coe_iff.mpr ⟨hna, ha⟩,
    minimumDimension_eq_coe_iff.mpr ⟨hnl, fun d hd => hl d (by omega)⟩⟩

theorem diagonal_merge_dimension_eq_top_of_not_left_regular_band
    {M K : Type*} [Monoid M] [Semiring K] (h : ¬ IsLeftRegularBand M) :
    diagonalMergeDimension M K = ⊤ := by
  apply minimumDimension_eq_top_iff.mpr
  rintro ⟨d, hd⟩
  exact cyclic_merge_absent_of_not_left_regular_band h hd

/-- 同一观察商在四种指定类别中的精确容量谱。 -/
theorem frobenius_numeric_capacity_spectrum
    {p : ℕ} [Fact p.Prime] :
    setCyclicDimension (FrobeniusQuotient p) (ZMod p) = 1 ∧
      affineCyclicDimension (FrobeniusQuotient p) (ZMod p) = 1 ∧
      linearCyclicDimension (FrobeniusQuotient p) (ZMod p) = 2 ∧
      diagonalMergeDimension (FrobeniusQuotient p) (ZMod p) = ⊤ := by
  obtain ⟨⟨hs0, hs1⟩, ⟨ha0, ha1⟩, hl0, hl1, hl2⟩ :=
    frobenius_capacity_ladder (p := p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (minimumDimension_eq_coe_iff (d := 1)).mpr
    refine ⟨hs1, ?_⟩
    intro d hd
    have : d = 0 := by omega
    subst d
    exact hs0
  · apply (minimumDimension_eq_coe_iff (d := 1)).mpr
    refine ⟨ha1, ?_⟩
    intro d hd
    have : d = 0 := by omega
    subst d
    exact ha0
  · apply (minimumDimension_eq_coe_iff (d := 2)).mpr
    refine ⟨hl2, ?_⟩
    intro d hd
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact hl0
    · exact hl1
  · apply minimumDimension_eq_top_iff.mpr
    rintro ⟨d, hd⟩
    exact frobenius_cyclic_merge_absent d hd

end Fugue
