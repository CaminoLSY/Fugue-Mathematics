import Fugue.Theorem.ResidualSummary
import Fugue.Theorem.QuotientResidual
import Fugue.Theorem.QuotientRepForward
import Fugue.Def.FiniteFamily
import Mathlib

/-!
# SegmentQuotientResidual：有限段到残差商的规范桥

`ResidualSummary` 把段观察系统的摘要因子化到抽象残差商；
`QuotientResidual` 则把完整商幺半群实现成一个带后缀作用的残差系统。
本文件补上两者之间缺失的对象：每个有限段映到其 `evalCon` 商类，
并证明

* 段拼接映为商幺半群的反序乘法；
* 两段落入同一商类，当且仅当它们在段观察系统中残差等价。

因此，有限段残差商不是另一个任意构造，而是由 `evalCon` 商和段拼接
共同确定的规范状态对象。
-/

namespace Fugue

open Polynomial

variable {p : ℕ} [Fact p.Prime] {U : Type*}
  (P : U → Polynomial (ZMod p))

private lemma segmentFoldlCompRight (l : List (Polynomial (ZMod p)))
    (a : Polynomial (ZMod p)) :
    l.foldl (fun acc q => q.comp acc) a =
      (l.foldl (fun acc q => q.comp acc) X).comp a := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    simp only [List.foldl_cons]
    rw [ih (q.comp a), ih (q.comp X), comp_X, comp_assoc]

private lemma segmentFinψAppend {m n : ℕ} (x : Fin m → U) (y : Fin n → U) :
    finψ P (Fin.append x y) = (finψ P y).comp (finψ P x) := by
  show (List.ofFn fun i => P (Fin.append x y i)).foldl
      (fun acc q => q.comp acc) X = _
  have hof : (List.ofFn fun i => P (Fin.append x y i)) =
      (List.ofFn fun i => P (x i)) ++ (List.ofFn fun i => P (y i)) := by
    have hcomp : (fun i => P (Fin.append x y i)) = P ∘ Fin.append x y := rfl
    rw [hcomp, List.ofFn_comp', ← List.map_map, ← List.ofFn_comp',
      List.ofFn_fin_append, List.map_append,
      ← List.ofFn_comp', ← List.ofFn_comp']
  rw [hof, List.foldl_append, segmentFoldlCompRight]
  rfl

private lemma segmentFinψMemMonoid {m : ℕ} (x : Fin m → U) :
    (finψC P x : PolyComp (ZMod p)) ∈ compMonoid P := by
  have hgen : ∀ l : List (Polynomial (ZMod p)),
      (∀ q ∈ l, q ∈ Set.range fun u : U => (P u : PolyComp (ZMod p))) →
      ((l.foldl (fun acc q => q.comp acc) X : Polynomial (ZMod p)) :
        PolyComp (ZMod p)) ∈ compMonoid P := by
    intro l
    induction l with
    | nil =>
        intro _
        simp only [List.foldl_nil]
        exact one_mem _
    | cons q l ih =>
        intro hl
        rw [List.foldl_cons, segmentFoldlCompRight, comp_X]
        refine mul_mem ?_ (Submonoid.subset_closure (hl q List.mem_cons_self))
        exact ih (fun r hr => hl r (List.mem_cons_of_mem q hr))
  unfold finψC finψ
  exact hgen _ fun q hq => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨x i, rfl⟩

private lemma segmentFinψSingle (u : U) :
    finψ P (fun _ : Fin 1 => u) = P u := by
  show (List.ofFn fun _ : Fin 1 => P u).foldl
      (fun acc q => q.comp acc) X = P u
  rw [List.ofFn_const, List.replicate_succ, List.replicate_zero,
    List.foldl_cons, List.foldl_nil, comp_X]

private lemma segmentFinψSurjMonoid {a : PolyComp (ZMod p)}
    (ha : a ∈ compMonoid P) :
    ∃ s : SegmentState U, finψC P s.2 = a := by
  induction ha using Submonoid.closure_induction with
  | mem a hgen =>
      obtain ⟨u, rfl⟩ := hgen
      refine ⟨⟨1, fun _ => u⟩, ?_⟩
      exact segmentFinψSingle P u
  | one =>
      refine ⟨⟨0, fun i => i.elim0⟩, ?_⟩
      rfl
  | mul a b _ _ iha ihb =>
      obtain ⟨s, hs⟩ := iha
      obtain ⟨t, ht⟩ := ihb
      rcases s with ⟨m, x⟩
      rcases t with ⟨n, y⟩
      refine ⟨⟨n + m, Fin.append y x⟩, ?_⟩
      change finψ P (Fin.append y x) = a.comp b
      rw [segmentFinψAppend]
      change (finψC P x).comp (finψC P y) = a.comp b
      rw [hs, ht]

/-! The canonical eval quotient state of a finite segment. -/
noncomputable def segmentQuotientMap :
    SegmentState U → quotientMonoid P := fun s =>
  ⟨(finψC P s.2 : (evalCon (ZMod p)).Quotient),
    Submonoid.mem_map.mpr ⟨finψC P s.2, segmentFinψMemMonoid P s.2, rfl⟩⟩

theorem segmentQuotientMap_surjective :
    Function.Surjective (segmentQuotientMap P) := by
  intro q
  obtain ⟨a, ha, hqa⟩ := Submonoid.mem_map.mp q.2
  obtain ⟨s, hs⟩ := segmentFinψSurjMonoid P ha
  refine ⟨s, ?_⟩
  apply Subtype.ext
  change ((finψC P s.2 : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) = q.1
  rw [hs]
  exact hqa

theorem segmentQuotientMap_append {m n : ℕ}
    (x : Fin m → U) (y : Fin n → U) :
    segmentQuotientMap P ⟨m + n, Fin.append x y⟩ =
      segmentQuotientMap P ⟨n, y⟩ * segmentQuotientMap P ⟨m, x⟩ := by
  apply Subtype.ext
  change ((finψC P (Fin.append x y) : PolyComp (ZMod p)) :
      (evalCon (ZMod p)).Quotient) =
    ((finψC P y : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient) *
      ((finψC P x : PolyComp (ZMod p)) : (evalCon (ZMod p)).Quotient)
  rw [← Con.coe_mul]
  apply (Con.eq (evalCon (ZMod p))).mpr
  intro t
  have hfin : finψC P (Fin.append x y) =
      ((finψC P y : PolyComp (ZMod p)) *
        (finψC P x : PolyComp (ZMod p)) : PolyComp (ZMod p)) := by
    show finψ P (Fin.append x y) = (finψ P y).comp (finψ P x)
    rw [segmentFinψAppend]
  show PolyComp.eval (finψC P (Fin.append x y)) t =
    PolyComp.eval ((finψC P y : PolyComp (ZMod p)) * finψC P x) t
  rw [hfin]

theorem segmentQuotientMap_eq_iff_residualEquiv {s t : SegmentState U} :
    segmentQuotientMap P s = segmentQuotientMap P t ↔
      ResidualEquiv (segmentObservationSystem P) s t := by
  constructor
  · intro h
    rcases s with ⟨m, x⟩
    rcases t with ⟨n, y⟩
    have hclass :
        ((finψC P x : PolyComp (ZMod p)) :
          (evalCon (ZMod p)).Quotient) =
        ((finψC P y : PolyComp (ZMod p)) :
          (evalCon (ZMod p)).Quotient) := by
      exact congrArg (fun q : quotientMonoid P =>
        (q : (evalCon (ZMod p)).Quotient)) h
    intro z hz
    have hev : ∀ u : ZMod p,
        (finψ P x).eval u = (finψ P y).eval u :=
      (Con.eq (evalCon (ZMod p))).mp hclass
    simpa [segmentObservationSystem] using hev z
  · intro h
    rcases s with ⟨m, x⟩
    rcases t with ⟨n, y⟩
    apply Subtype.ext
    apply evalClass_injective
    funext z
    have hz := h z ()
    change evalClass ((finψC P x : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) z =
      evalClass ((finψC P y : PolyComp (ZMod p)) :
        (evalCon (ZMod p)).Quotient) z
    rw [evalClass_coe, evalClass_coe]
    simpa [segmentObservationSystem, finψC, PolyComp.eval] using hz

noncomputable def segmentResidualFactor :
    ResidualQuotient (segmentObservationSystem P) → quotientMonoid P :=
  residualFactor (S := SegmentState U) (Y := ZMod p) (O := ZMod p)
    (H := Unit) (T := quotientMonoid P)
    (segmentObservationSystem P) (segmentQuotientMap P)
    (by
      intro s t h
      exact (segmentQuotientMap_eq_iff_residualEquiv P).mpr h)

@[simp] theorem segmentResidualFactor_mk (s : SegmentState U) :
    segmentResidualFactor P
      (residualQuotientMk (S := SegmentState U) (Y := ZMod p)
          (O := ZMod p) (H := Unit) (segmentObservationSystem P) s) =
      segmentQuotientMap P s := by
  rfl

theorem segmentResidualFactor_injective :
    Function.Injective (segmentResidualFactor P) := by
  apply residualFactor_injective
    (segmentObservationSystem P)
    (segmentQuotientMap P)
    (by
      intro s t h
      exact (segmentQuotientMap_eq_iff_residualEquiv P).mpr h)
  intro s t h
  exact (segmentQuotientMap_eq_iff_residualEquiv P).mp h

theorem segmentResidualFactor_surjective :
    Function.Surjective (segmentResidualFactor P) := by
  intro q
  obtain ⟨s, hs⟩ := segmentQuotientMap_surjective P q
  refine ⟨residualQuotientMk (S := SegmentState U) (Y := ZMod p)
      (O := ZMod p) (H := Unit) (segmentObservationSystem P) s, ?_⟩
  rw [segmentResidualFactor_mk, hs]

noncomputable def segmentResidualEquiv :
    ResidualQuotient (segmentObservationSystem P) ≃ quotientMonoid P :=
  Equiv.ofBijective (segmentResidualFactor P)
    ⟨segmentResidualFactor_injective P, segmentResidualFactor_surjective P⟩

end Fugue
