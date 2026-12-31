  
                              

                                                      
                                 
                                                 
                              

                                                       
                           
                                                             
                            
                                
                                              
                                    
                                           

                            
                                       
                          
  

import Fugue.Def.QuotientRep
import Fugue.Def.FiniteFamily
import Mathlib

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*} (P : U → Polynomial (ZMod p))

/-- `finψ` 的 `PolyComp` 包装（同 `QuotientRepForward` 局部版）。 -/
private noncomputable def finψC {m : ℕ} (x : Fin m → U) : PolyComp (ZMod p) :=
  finψ P x

/-- 折叠分解（`QuotientRepForward.foldl_comp_right` 的同型副本）。 -/
private lemma foldl_comp_right (l : List (Polynomial (ZMod p)))
    (a : Polynomial (ZMod p)) :
    l.foldl (fun acc q => q.comp acc) a =
      (l.foldl (fun acc q => q.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldl_cons]
    rw [ih (q.comp a), ih (q.comp X), comp_X, comp_assoc]

/-- `finψ` 的段拼接律：`finψ(x⊕y) = finψ(y) ∘ finψ(x)`。 -/
private lemma finψ_append {m n : ℕ} (x : Fin m → U) (y : Fin n → U) :
    finψ P (Fin.append x y) = (finψ P y).comp (finψ P x) := by
  show (List.ofFn fun i => P (Fin.append x y i)).foldl
    (fun acc q => q.comp acc) X = _
  have hof : (List.ofFn fun i => P (Fin.append x y i)) =
      (List.ofFn fun i => P (x i)) ++ (List.ofFn fun i => P (y i)) := by
    have hcomp : (fun i => P (Fin.append x y i)) = P ∘ Fin.append x y := rfl
    rw [hcomp, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
      List.ofFn_fin_append, List.map_append,
      ← List.ofFn_comp', ← List.ofFn_comp']
  rw [hof, List.foldl_append, foldl_comp_right]
  rfl

/-- **全段长成员性**：`finψ` 段总落在复合幺半群 `compMonoid`
（含空段 `X = 1`——与子半群的本质差异）。 -/
private lemma finψ_mem_monoid {m : ℕ} (x : Fin m → U) :
    (finψC P x : PolyComp (ZMod p)) ∈ compMonoid P := by
  have hgen : ∀ l : List (Polynomial (ZMod p)),
      (∀ q ∈ l, q ∈ Set.range fun u : U => (P u : PolyComp (ZMod p))) →
      ((l.foldl (fun acc q => q.comp acc) X : Polynomial (ZMod p)) :
        PolyComp (ZMod p)) ∈ compMonoid P := by
    intro l
    induction l with
    | nil => intro _; simp only [List.foldl_nil]; exact one_mem _
    | cons q l ih =>
      intro hl
      rw [List.foldl_cons, foldl_comp_right, comp_X]
      refine mul_mem ?_ (Submonoid.subset_closure (hl q List.mem_cons_self))
      exact ih fun r hr => hl r (List.mem_cons_of_mem q hr)
  unfold finψC finψ
  exact hgen _ fun q hq => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨x i, rfl⟩

/-- **商版 ⟸**：`quotientMonoid P` 的 `K^D` 忠实表示 + 循环向量
`v₀` ⟹ `D` 维可观测摘要见证。忠实性经 `invFun` 读出商元，`eval` 经
`evalClass` 读出类的点求值；摘要对 eval-商忠实，并在可达态上分离商元。 -/
theorem faithful_summary_of_cyclic_rep {D : ℕ}
    (ρ : KFaithfulRep ((quotientMonoid P).toSubsemigroup) D)
    (v₀ : Fin D → ZMod p)
    (hcyc : Function.Injective fun q => ρ.toFun q v₀) :
    Nonempty (FaithfulSummaryWitness P D) := by
  classical
  let f : ↥(quotientMonoid P).toSubsemigroup → Fin D → ZMod p :=
    fun q => ρ.toFun q v₀
  -- 循环向量读出器：态 ↦ 其商元原像（`hcyc` 保证良定义）
  let inv : (Fin D → ZMod p) → ↥(quotientMonoid P).toSubsemigroup := fun s =>
    if h : ∃ q, f q = s then Classical.choose h else
      ⟨1, Submonoid.one_mem (quotientMonoid P)⟩
  have hinv : ∀ q, inv (f q) = q := fun q => by
    have hex : ∃ q', f q' = f q := ⟨q, rfl⟩
    have hmem : inv (f q) = Classical.choose hex := by
      show (if h : ∃ q', f q' = f q then Classical.choose h else
        ⟨1, Submonoid.one_mem (quotientMonoid P)⟩) = _
      rw [dite_eq_left hex]
    rw [hmem]
    exact hcyc (Classical.choose_spec hex)
  -- 段的商幺半群元：`⟦finψ x⟧ ∈ quotientMonoid P`
  let qOf : (m : ℕ) → (Fin m → U) → ↥(quotientMonoid P).toSubsemigroup :=
    fun m x =>
      ⟨↑(finψC P x),
        Submonoid.mem_map.mpr ⟨finψC P x, finψ_mem_monoid P x, rfl⟩⟩
  -- 拼接的商元：`qOf(x⊕y) = qOf y * qOf x`（反序）
  have hqOf_append : ∀ {m n : ℕ} (x : Fin m → U) (y : Fin n → U),
      qOf (m + n) (Fin.append x y) = qOf n y * qOf m x := by
    intro m n x y
    apply Subtype.ext
    show ((finψC P (Fin.append x y) : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) = ↑(qOf n y) * ↑(qOf m x)
    rw [← Con.coe_mul]
    apply (Con.eq (evalCon (ZMod p))).mpr
    intro t
    have hfin : finψC P (Fin.append x y) =
        ((finψC P y : PolyComp (ZMod p)) * (finψC P x : PolyComp (ZMod p)) :
          PolyComp (ZMod p)) := by
      show finψ P (Fin.append x y) = (finψ P y).comp (finψ P x)
      rw [finψ_append]
    show PolyComp.eval (finψC P (Fin.append x y)) t =
      PolyComp.eval ((finψC P y : PolyComp (ZMod p)) * finψC P x) t
    rw [hfin]
  refine ⟨{
    summary := {
      merge := fun s₁ s₂ => f (inv s₂ * inv s₁)
      merge_assoc := ?_
      eval := fun s t => evalClass ((inv s).1) t
      σ := fun m x => f (qOf m x)
      concat := ?_
      exact := ?_ }
    eval_faithful := ?_
    v₀ := f ⟨1, Submonoid.one_mem (quotientMonoid P)⟩
    separating_on_reachable := ?_ }⟩
  · -- merge_assoc：`inv c * (inv b * inv a) = (inv c * inv b) * inv a`
    intro a b c
    show f (inv c * inv (f (inv b * inv a))) =
      f (inv (f (inv c * inv b)) * inv a)
    rw [hinv (inv b * inv a), hinv (inv c * inv b)]
    exact congrArg f (mul_assoc (inv c) (inv b) (inv a)).symm
  · -- concat
    intro m n x y
    show f (qOf (m + n) (Fin.append x y)) = f (inv (f (qOf n y)) * inv (f (qOf m x)))
    rw [hinv (qOf n y), hinv (qOf m x), hqOf_append x y]
  · -- exact
    intro m x t
    show evalClass ((inv (f (qOf m x))).1) t = (finψ P x).eval t
    rw [hinv (qOf m x)]
    show evalClass (↑(finψC P x) : EvalQuotient (ZMod p)) t =
      (finψ P x).eval t
    rw [evalClass_coe]
    rfl
  · -- eval_faithful：相同的 eval 类给出相同的 `qOf`，从而给出相同摘要。
    intro m n x y hev
    have hq : qOf m x = qOf n y := by
      apply Subtype.ext
      show ((finψC P x : PolyComp (ZMod p)) :
          (evalCon (ZMod p)).Quotient) =
        ((finψC P y : PolyComp (ZMod p)) :
          (evalCon (ZMod p)).Quotient)
      exact (Con.eq (evalCon (ZMod p))).mpr hev
    exact congrArg f hq
  · -- separating_on_reachable：取 `f(1)` 为状态，轨道单射读出商类。
    intro m n x y h t
    let qOne : ↥(quotientMonoid P).toSubsemigroup :=
      ⟨1, Submonoid.one_mem (quotientMonoid P)⟩
    have hfy : f (qOf m x) = f (qOf n y) := by
      have h' : f (inv (f (qOf m x)) * inv (f qOne)) =
          f (inv (f (qOf n y)) * inv (f qOne)) := by
        simpa [qOne] using h
      rw [hinv (qOf m x), hinv (qOf n y), hinv qOne] at h'
      have hqOne (q : ↥(quotientMonoid P).toSubsemigroup) :
          q * qOne = q := by
        apply Subtype.ext
        simp [qOne]
      simpa only [hqOne] using h'
    have hq : qOf m x = qOf n y := hcyc hfy
    have hclass :
        ((finψC P x : PolyComp (ZMod p)) :
          (evalCon (ZMod p)).Quotient) =
        ((finψC P y : PolyComp (ZMod p)) :
          (evalCon (ZMod p)).Quotient) :=
      congrArg Subtype.val hq
    exact (Con.eq (evalCon (ZMod p))).mp hclass t

/- **商版 ⟸ 的摘要投影**：保留旧接口，只丢弃
`FaithfulSummaryWitness` 中的两个额外字段。 -/
theorem summary_of_cyclic_rep {D : ℕ}
    (ρ : KFaithfulRep ((quotientMonoid P).toSubsemigroup) D)
    (v₀ : Fin D → ZMod p)
    (hcyc : Function.Injective fun q => ρ.toFun q v₀) :
    Nonempty (FiniteSegmentSummary P D) := by
  obtain ⟨W⟩ := faithful_summary_of_cyclic_rep P ρ v₀ hcyc
  exact ⟨W.summary⟩

end Fugue
