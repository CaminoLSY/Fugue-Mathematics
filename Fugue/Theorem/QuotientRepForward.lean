/-
# QuotientRepForward：eval-忠实摘要 ⇒ 商半群 K^D 忠实表示（商版 ⟹）

修正版母定理 ⟹ 方向的**首个可证形态**：给定 `EvalFaithful` 的
`FiniteSegmentSummary P D`，构造 `KFaithfulRep (quotientSemigroup P) D`：

- 商元 `q` 取**代表段** `segRep q`（`compSemigroup` 的元都是某个
  段的 `finψ`——`closure_induction` 归纳），`σ̄ q := σ(segRep q)`；
- **右 merge 作用** `toFun q v := merge(v, σ̄ q)`：merge 是反同态
  （`merge(σx,σy) = σ(x⊕y)` 而 `finψ(x⊕y) = finψ y ∘ finψ x`，
  `eval_merge_segments` 的反序复合律），右 merge 把顺序转正：
  `toFun q₁ (toFun q₂ v) = merge(v, σ(q₂̄⊕q₁̄))` 恰对应 `q₁ * q₂`；
- `map_mul` 需 `EvalFaithful`：两侧 σ 的段 eval-等价但非同段，
  忠实性把 eval-等价提升为摘要态相等；
- 单射不需要它：`v = σ₀(∅)` 处 `merge` 的 eval 读出 `finψ` 的
  eval——evalCon 恢复商类相等（`Subtype.ext` 收束）。

`EvalFaithful` 为真条件：σ 注入段长奇偶等冗余坐标可构造非
eval-忠实的精确摘要；三实例摘要（frobenius Σ / shift / scale）
均满足。
-/

import Fugue.Def.QuotientRep
import Mathlib

namespace Fugue

open Polynomial

section

variable {K : Type*} [Field K] {U : Type*} (P : U → Polynomial K)

/-- 折叠分解（`SummaryMergeAction.foldl_comp_right` 的同型副本）：
折叠初值换成右复合因子。 -/
private lemma foldl_comp_right (l : List (Polynomial K)) (a : Polynomial K) :
    l.foldl (fun acc p => p.comp acc) a =
      (l.foldl (fun acc p => p.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (p.comp a), ih (p.comp X), comp_X, comp_assoc]

/-- `finψ` 的段拼接律：`finψ(x⊕y) = finψ(y) ∘ finψ(x)`——
先输入的段在复合内层（先作用）。 -/
private lemma finψ_append {m n : ℕ} (x : Fin m → U) (y : Fin n → U) :
    finψ P (Fin.append x y) = (finψ P y).comp (finψ P x) := by
  show (List.ofFn fun i => P (Fin.append x y i)).foldl
    (fun acc p => p.comp acc) X = _
  have hof : (List.ofFn fun i => P (Fin.append x y i)) =
      (List.ofFn fun i => P (x i)) ++ (List.ofFn fun i => P (y i)) := by
    have hcomp : (fun i => P (Fin.append x y i)) = P ∘ Fin.append x y := rfl
    rw [hcomp, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
      List.ofFn_fin_append, List.map_append,
      ← List.ofFn_comp', ← List.ofFn_comp']
  rw [hof, List.foldl_append, foldl_comp_right]
  rfl

/-- 单叶段：`finψ` 退化回生成元。 -/
private lemma finψ_single (u : U) :
    finψ P (fun _ : Fin 1 => u) = P u := by
  show (List.ofFn fun _ : Fin 1 => P u).foldl
    (fun acc p => p.comp acc) X = P u
  rw [List.ofFn_const, List.replicate_succ, List.replicate_zero,
    List.foldl_cons, List.foldl_nil, comp_X]

/-- **每个复合半群元都有代表段**：`closure` 的元素是 ≥1 个生成元
的 comp 积，即某个段的 `finψ`。 -/
private lemma finψ_surj {a : PolyComp K} (ha : a ∈ compSemigroup P) :
    ∃ m : ℕ, ∃ x : Fin m → U, finψ P x = a := by
  induction ha using Subsemigroup.closure_induction with
  | mem p hp =>
    obtain ⟨u, rfl⟩ := hp
    exact ⟨1, fun _ => u, finψ_single P u⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨m, x, hx⟩ := iha
    obtain ⟨n, y, hy⟩ := ihb
    refine ⟨n + m, Fin.append y x, ?_⟩
    rw [finψ_append, hy, hx]
    rfl

end

section

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

/-- `finψ` 的 `PolyComp` 包装——`evalCon`/`Con.Quotient` 的 `Coe`
实例 key 在 `PolyComp` 头符号，`finψ` 原生类型 `Polynomial`，
经本包装给字面 `PolyComp` 类型（同 `genComp` 模式）。 -/
noncomputable def finψC {m : ℕ} (x : Fin m → U) : PolyComp (ZMod p) :=
  finψ P x

/-- 商半群元的代表段存在性：`mem_map` 给半群代表元，
`finψ_surj` 给段。 -/
lemma segRep_exists (q : quotientSemigroup P) :
    ∃ s : Σ m : ℕ, Fin m → U,
      finψ P s.2 ∈ compSemigroup P ∧
      ((finψC P s.2 : (evalCon (ZMod p)).Quotient)) = q.1 := by
  have hmem : q.1 ∈ (compSemigroup P).map (Con.mk' (evalCon (ZMod p))).toMulHom :=
    q.2
  obtain ⟨a, ha, hmk⟩ := Subsemigroup.mem_map.mp hmem
  obtain ⟨m, x, hx⟩ := finψ_surj P ha
  have hq : ((a : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) = q.1 := hmk
  refine ⟨⟨m, x⟩, ?_, ?_⟩
  · rw [hx]; exact ha
  · have hxc : finψC P x = (a : PolyComp (ZMod p)) := hx
    rw [hxc]; exact hq

/-- 商元的**代表段**（选择公理取 `segRep_exists` 的见证）。 -/
noncomputable def segRep (q : quotientSemigroup P) : Σ m : ℕ, Fin m → U :=
  Classical.choose (segRep_exists P q)

lemma segRep_spec (q : quotientSemigroup P) :
    finψ P (segRep P q).2 ∈ compSemigroup P ∧
    ((finψC P (segRep P q).2 : (evalCon (ZMod p)).Quotient)) = q.1 :=
  Classical.choose_spec (segRep_exists P q)

/-- **商元的摘要态**：代表段 `segRep` 经 `S.σ` 读态
（`abbrev`——reducible 透明度让 `S.σ` 的 rewrite 模式
穿透本包装）。`EvalFaithful` 下与代表段选择无关
（σ 下降到商类），但本定义不经忠实性即良定义（选定
代表段）。 -/
noncomputable abbrev quotientState {D : ℕ} (S : FiniteSegmentSummary P D)
    (q : quotientSemigroup P) : Fin D → ZMod p :=
  S.σ (segRep P q).1 (segRep P q).2

/-- **eval-忠实摘要诱导的商半群忠实表示**（显式构造体）：
`toFun q v = merge(v, quotientState q)`——右 merge 作用
抵消 merge 的反同态性；忠实性经 `σ₀(∅)` 读回
`finψ(segRep q)` 的 eval。 -/
noncomputable def evalFaithfulRep {D : ℕ}
    (S : FiniteSegmentSummary P D) (hf : S.EvalFaithful) :
    KFaithfulRep (quotientSemigroup P) D where
  toFun := fun q v => S.merge v (quotientState P S q)
  map_mul := fun g h => by
    funext v
    show S.merge v (quotientState P S (g * h)) =
      S.merge (S.merge v (quotientState P S h)) (quotientState P S g)
    rw [S.merge_assoc, ← S.concat]
    -- 目标化为 σ̄(gh) = σ(h̄ ⊕ ḡ)：两段 finψ eval-等价，eval-忠实收束
    apply congrArg (S.merge v)
    apply hf
    intro t
    -- 两侧 eval 链：⟦finψ segRep(gh)⟧ = (g*h).1 = g.1*h.1 =
    --   ⟦finψ ḡ * finψ h̄⟧ = ⟦finψ (h̄⊕ḡ)⟧
    have hqc : ((finψC P (Fin.append (segRep P h).2 (segRep P g).2) :
          (evalCon (ZMod p)).Quotient)) = (g * h).1 := by
      have hfin : finψC P (Fin.append (segRep P h).2 (segRep P g).2) =
          ((finψC P (segRep P g).2 : PolyComp (ZMod p)) *
            (finψC P (segRep P h).2 : PolyComp (ZMod p)) : PolyComp (ZMod p)) := by
        show finψ P (Fin.append (segRep P h).2 (segRep P g).2) = _
        rw [finψ_append]; rfl
      rw [hfin, Con.coe_mul, (segRep_spec P g).2, (segRep_spec P h).2]
      rfl
    have e1 : (evalCon (ZMod p))
        ((finψC P (segRep P (g * h)).2 : PolyComp (ZMod p)))
        ((finψC P (Fin.append (segRep P h).2 (segRep P g).2) :
          PolyComp (ZMod p))) :=
      (Con.eq (evalCon (ZMod p))).mp ((segRep_spec P (g * h)).2.trans hqc.symm)
    exact e1 t
  injective := fun g h e => by
    -- v = σ₀(∅)：merge(σ∅, σ̄q) 的 eval 读出 finψ(segRep q) 的 eval
    have e0 : S.merge (S.σ 0 (fun i => i.elim0)) (quotientState P S g) =
        S.merge (S.σ 0 (fun i => i.elim0)) (quotientState P S h) :=
      congrFun e (S.σ 0 (fun i => i.elim0))
    rw [← S.concat] at e0
    -- e0 : σ(∅⊕ḡ) = σ(∅⊕h̄)；S.exact 读出 finψ eval 相等
    have hfin : ∀ s : Σ m : ℕ, Fin m → U,
        finψ P (Fin.append (fun i => i.elim0) s.2) = finψ P s.2 := by
      intro s
      rw [finψ_append]
      show (finψ P s.2).comp (finψ P (fun i : Fin 0 => i.elim0)) = _
      show (finψ P s.2).comp
          ((List.ofFn fun i : Fin 0 => P (i.elim0)).foldl
            (fun acc p => p.comp acc) X) = _
      rw [List.ofFn_zero, List.foldl_nil, comp_X]
    have hev : ∀ t : ZMod p,
        (finψ P (segRep P g).2).eval t = (finψ P (segRep P h).2).eval t := by
      intro t
      rw [← hfin (segRep P g), ← hfin (segRep P h),
        ← S.exact, ← S.exact, e0, ← S.concat]
    -- evalCon → 商类相等 → Subtype.ext
    have hquot : ((finψC P (segRep P g).2 : (evalCon (ZMod p)).Quotient)) =
        ((finψC P (segRep P h).2 : (evalCon (ZMod p)).Quotient)) :=
      (Con.eq (evalCon (ZMod p))).mpr (fun t => hev t)
    exact Subtype.ext ((segRep_spec P g).2 ▸ (segRep_spec P h).2 ▸ hquot)

/-- **商版 ⟹**：eval-忠实的 `D` 维摘要给出商半群的 `D` 维
`K^D` 忠实表示（`evalFaithfulRep` 的 `Nonempty` 包装）。 -/
theorem quotient_rep_of_eval_faithful {D : ℕ}
    (S : FiniteSegmentSummary P D) (hf : S.EvalFaithful) :
    Nonempty (KFaithfulRep (quotientSemigroup P) D) :=
  ⟨evalFaithfulRep P S hf⟩

end
end Fugue
