/-
# SequentialMergeCapacity：结合顺序合并不额外消耗集合状态容量

每个嵌入 `M ↪ V` 都可扩展为整个 `V` 上的结合、含单位元、单侧兼容的
忠实轨道 merge。像外状态采用“第一个像外输入吸收”的规则，故证明
不只在可达子集成立。该扩展不声称是线性、连续或可高效计算的。
-/

import Fugue.Theorem.CyclicCapacity

namespace Fugue

def SequentialOrbitMergeWitness.transportState
    {M X Y : Type*} [Monoid M] (e : X ≃ Y) (R : SequentialOrbitMergeWitness M X) :
    SequentialOrbitMergeWitness M Y where
  act := fun s y => e (R.act s (e.symm y))
  act_one := by intro y; simp only [R.act_one, e.apply_symm_apply]
  act_mul := by
    intro g h y
    simp only [R.act_mul, e.symm_apply_apply]
  v₀ := e R.v₀
  merge := fun x y => e (R.merge (e.symm x) (e.symm y))
  merge_assoc := by
    intro x y z
    simp only [e.symm_apply_apply, R.merge_assoc]
  merge_left_unit := by
    intro x
    simp only [e.symm_apply_apply, R.merge_left_unit, e.apply_symm_apply]
  merge_right_unit := by
    intro x
    simp only [e.symm_apply_apply, R.merge_right_unit, e.apply_symm_apply]
  merge_orbit_law := by
    intro a b
    simp only [e.symm_apply_apply, R.merge_orbit_law]
  merge_right_compatible := by
    intro s x y
    simp only [e.symm_apply_apply, R.merge_right_compatible]
  cyclic := by
    intro a b hab
    apply R.cyclic
    exact e.injective (by simpa only [e.symm_apply_apply] using hab)

private def envelopeAct {M Z : Type*} [Monoid M] (s : M) : M ⊕ Z → M ⊕ Z
  | Sum.inl a => Sum.inl (s * a)
  | Sum.inr z => Sum.inr z

private def envelopeMerge {M Z : Type*} [Monoid M] : (M ⊕ Z) → (M ⊕ Z) → (M ⊕ Z)
  | Sum.inr z, _ => Sum.inr z
  | Sum.inl _, Sum.inr z => Sum.inr z
  | Sum.inl a, Sum.inl b => Sum.inl (b * a)

/-- 正规模型加任意像外状态，仍拥有全局结合的顺序合并。 -/
def envelopedSequentialOrbitMerge (M Z : Type*) [Monoid M] :
    SequentialOrbitMergeWitness M (M ⊕ Z) where
  act := envelopeAct
  act_one := by intro x; cases x <;> simp [envelopeAct]
  act_mul := by intro g h x; cases x <;> simp [envelopeAct, mul_assoc]
  v₀ := Sum.inl 1
  merge := envelopeMerge
  merge_assoc := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [envelopeMerge, mul_assoc]
  merge_left_unit := by intro x; cases x <;> simp [envelopeMerge]
  merge_right_unit := by intro x; cases x <;> simp [envelopeMerge]
  merge_orbit_law := by intro a b; simp [envelopeAct, envelopeMerge]
  merge_right_compatible := by
    intro s x y
    cases x <;> cases y <;> simp [envelopeAct, envelopeMerge, mul_assoc]
  cyclic := by
    intro a b hab
    simpa only [envelopeAct, mul_one, Sum.inl.injEq] using hab

/-- 嵌入像使用正规作用；补集状态由吸收规则扩展，不增加状态。 -/
noncomputable def sequentialOrbitMergeOfEmbedding
    {M V : Type*} [Monoid M] (e : M ↪ V) : SequentialOrbitMergeWitness M V := by
  classical
  let stateEquiv : M ⊕ ((Set.range e)ᶜ : Set V) ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  exact (envelopedSequentialOrbitMerge M ((Set.range e)ᶜ : Set V)).transportState stateEquiv

/-- 有限状态上，结合、单位元和单侧兼容没有在计数界之外增加要求。 -/
theorem sequential_orbit_merge_iff_card_le
    {M K : Type*} [Monoid M] [Fintype M] [Fintype K] (d : ℕ) :
    Nonempty (SequentialOrbitMergeWitness M (Fin d → K)) ↔
      Fintype.card M ≤ Fintype.card K ^ d := by
  constructor
  · rintro ⟨R⟩
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective _ R.cyclic
  · intro h
    have hc : Fintype.card M ≤ Fintype.card (Fin d → K) := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using h
    let e : M ↪ (Fin d → K) :=
      (Fintype.equivFin M).toEmbedding.trans
        ((Fin.castLEEmb hc).trans (Fintype.equivFin (Fin d → K)).symm.toEmbedding)
    exact ⟨sequentialOrbitMergeOfEmbedding e⟩

noncomputable def sequentialMergeDimension (M K : Type*) [Monoid M] : WithTop ℕ :=
  minimumDimension (fun d => Nonempty (SequentialOrbitMergeWitness M (Fin d → K)))

theorem sequential_merge_dimension_eq_set_dimension
    (M K : Type*) [Monoid M] [Fintype M] [Fintype K] :
    sequentialMergeDimension M K = setCyclicDimension M K := by
  apply minimumDimension_congr
  intro d
  exact (sequential_orbit_merge_iff_card_le d).trans (finite_cyclic_rep_iff_card_le d).symm

/-- 不依赖 Frobenius 商有限性实例，直接沿一维集合见证的轨道嵌入构造 merge。 -/
theorem frobenius_sequential_merge_dimension_one
    {p : ℕ} [Fact p.Prime] :
    sequentialMergeDimension (FrobeniusQuotient p) (ZMod p) = 1 := by
  obtain ⟨h0, ⟨R1⟩⟩ := (frobenius_capacity_ladder (p := p)).1
  apply (minimumDimension_eq_coe_iff (d := 1)).mpr
  refine ⟨⟨sequentialOrbitMergeOfEmbedding ⟨_, R1.cyclic⟩⟩, ?_⟩
  intro d hd h
  have : d = 0 := by omega
  subst d
  obtain ⟨R⟩ := h
  apply h0
  exact finiteCyclicRep_of_embedding ⟨_, R.cyclic⟩

end Fugue
