/-
# PerfectPacking：线性容量的完美填充阻碍

本文件把现有 `C_p` 的 `d_aff = 1 < 2 = d_lin` 提升为一个可复用的
“完美填充”定理：若有限群的大小恰好等于 `|K|^D`，则 `D` 维线性
循环轨道若单射就必须覆盖整个向量空间；然而群表示中的每个矩阵可逆，
非零轨道不可能包含固定的零向量。因此只要群非平凡，`D` 维线性循环
表示不存在。

再把该阻碍与标准齐次化桥接合并，得到所有 `n > 0` 的平移群族：

  `d_aff (F_p^n) = n`,   `d_lin (F_p^n) = n + 1`.

这里的数学群论背景（regular orbit / minimal faithful degree）是经典邻域；
本文件的研究增量是把它接到 Fugue 的可观测容量谱和 `LinearCyclicRep` /
`AffineCyclicRep` 接口上。暂不对外宣称该背景定理本身新颖。
-/

import Fugue.Theorem.AffineToLinear

namespace Fugue

/-! ## 完美填充阻碍 -/

/--
若有限群的阶恰好填满 `D` 维 `K`-向量空间，且群非平凡，则不存在
`D` 维线性循环表示。

证明只用一个固定点障碍：循环轨道的单射性加上基数相等使轨道映射满射，
所以零向量在轨道中；但群表示的矩阵有逆，轨道命中零会迫使初始向量为零，
进而整个轨道恒定，与群非平凡矛盾。
-/
theorem no_linear_cyclic_rep_of_card_eq
    {G K : Type*} [Group G] [Semiring K] [Fintype G] [Fintype K]
    {D : ℕ}
    (hcard : Fintype.card G = Fintype.card K ^ D)
    (hgt : 1 < Fintype.card G) :
    ¬ Nonempty (LinearCyclicRep G K D) := by
  rintro ⟨R⟩
  have hcardV : Fintype.card G = Fintype.card (Fin D → K) := by
    calc
      Fintype.card G = Fintype.card K ^ D := hcard
      _ = Fintype.card (Fin D → K) := by
        rw [Fintype.card_fun, Fintype.card_fin]
  have hbij : Function.Bijective
      (fun g => Matrix.mulVec (R.rep.toFun g) R.v₀) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨R.cyclic, hcardV⟩
  obtain ⟨g, hg⟩ := hbij.2 0
  change Matrix.mulVec (R.rep.toFun g) R.v₀ = 0 at hg
  have hmul : R.rep.toFun g⁻¹ * R.rep.toFun g = 1 := by
    calc
      R.rep.toFun g⁻¹ * R.rep.toFun g = R.rep.toFun (g⁻¹ * g) :=
        (R.rep.map_mul _ _).symm
      _ = R.rep.toFun 1 := by rw [inv_mul_cancel]
      _ = 1 := R.rep.map_one
  have hv : R.v₀ = 0 := by
    calc
      R.v₀ = Matrix.mulVec 1 R.v₀ := by simp
      _ = Matrix.mulVec (R.rep.toFun g⁻¹ * R.rep.toFun g) R.v₀ := by
        rw [hmul]
      _ = Matrix.mulVec (R.rep.toFun g⁻¹)
          (Matrix.mulVec (R.rep.toFun g) R.v₀) := by
        exact (Matrix.mulVec_mulVec R.v₀
          (R.rep.toFun g⁻¹) (R.rep.toFun g)).symm
      _ = Matrix.mulVec (R.rep.toFun g⁻¹) 0 := by rw [hg]
      _ = 0 := Matrix.mulVec_zero _
  letI : Subsingleton G := ⟨fun a b => by
    apply R.cyclic
    simp [hv]⟩
  have hle : Fintype.card G ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  omega

/-! ## 饱和仿射表示的精确 `+1` 间隙 -/

/--
一个已经在 `D` 维达到状态空间基数上限的仿射循环表示，必然产生精确的
线性 `+1` 间隙：同维线性表示不存在，而 `D+1` 维线性表示由齐次化存在。
-/
theorem saturated_affine_group_gap
    {G K : Type*} [Group G] [CommSemiring K] [Fintype G] [Fintype K]
    {D : ℕ} (R : AffineCyclicRep G K D)
    (hcard : Fintype.card G = Fintype.card K ^ D)
    (hgt : 1 < Fintype.card G) :
    (¬ Nonempty (LinearCyclicRep G K D)) ∧
      Nonempty (LinearCyclicRep G K (D + 1)) := by
  constructor
  · exact no_linear_cyclic_rep_of_card_eq hcard hgt
  · exact ⟨affine_cyclic_to_linear R⟩

/-! ## 初等平移群的无限族 -/

/-- `F_p^n` 的平移作用：仿射部分是恒等线性部件加平移向量。 -/
def vector_translation_affine
    {p n : ℕ} [Fact p.Prime] :
    AffineCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) n where
  linear := fun _ => 1
  offset := fun g => Multiplicative.toAdd g
  map_linear := by
    intro g h
    simp
  map_offset := by
    intro g h
    funext i
    simp [add_comm]
  map_one_linear := by simp
  map_one_offset := by
    funext i
    simp
  injective := by
    intro g h e
    apply Multiplicative.toAdd.injective
    exact congrArg Prod.snd e
  v₀ := 0
  cyclic := by
    intro g h e
    apply Multiplicative.toAdd.injective
    simpa using e

private theorem no_small_affine_vector
    {p n d : ℕ} [Fact p.Prime] (h : d < n)
    (R : AffineCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) d) :
    False := by
  have hcard := Fintype.card_le_of_injective _ R.cyclic
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow : p ^ n ≤ p ^ d := by
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_multiplicative,
      ZMod.card] using hcard
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hp h)) hpow

private theorem no_small_linear_vector
    {p n d : ℕ} [Fact p.Prime] (h : d < n)
    (R : LinearCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) d) :
    False := by
  have hcard := Fintype.card_le_of_injective _ R.cyclic
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow : p ^ n ≤ p ^ d := by
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_multiplicative,
      ZMod.card] using hcard
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hp h)) hpow

/--
对每个 `n > 0`，`F_p^n` 的平移族在仿射层精确需要 `n` 维，而在线性层
精确需要 `n+1` 维。已有的 `C_p` 间隙是 `n=1` 的特例。

陈述使用“所有更低维不可行 + 一个达到维数的见证”，避免在仓内引入尚未
统一的数值型 `d_aff` / `d_lin` 定义。
-/
theorem vector_translation_capacity_gap
    {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    (∀ d < n,
      ¬ Nonempty
        (AffineCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) d)) ∧
      Nonempty
        (AffineCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) n) ∧
    (∀ d ≤ n,
      ¬ Nonempty
        (LinearCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) d)) ∧
      Nonempty
        (LinearCyclicRep (Multiplicative (Fin n → ZMod p)) (ZMod p) (n + 1)) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hcard :
      Fintype.card (Multiplicative (Fin n → ZMod p)) = p ^ n := by
    simp [Fintype.card_fin, Fintype.card_multiplicative, ZMod.card]
  have hgt : 1 < Fintype.card (Multiplicative (Fin n → ZMod p)) := by
    rw [hcard]
    exact Nat.one_lt_pow hn.ne' hp
  have hR : AffineCyclicRep
      (Multiplicative (Fin n → ZMod p)) (ZMod p) n :=
    vector_translation_affine
  have hgap := saturated_affine_group_gap hR (by
    simpa [ZMod.card] using hcard) hgt
  refine ⟨?_, ⟨hR⟩, ?_, hgap.2⟩
  · intro d hd h
    obtain ⟨R⟩ := h
    exact no_small_affine_vector hd R
  · intro d hd h
    rcases lt_or_eq_of_le hd with hlt | rfl
    · obtain ⟨R⟩ := h
      exact no_small_linear_vector hlt R
    · exact hgap.1 h

end Fugue
