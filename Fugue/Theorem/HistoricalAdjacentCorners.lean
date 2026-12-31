import Fugue.Theorem.HistoricalUpperForbiddenCorners

/-!
Propagation across tight adjacent prefixes. The larger corner has at most
two forbidden directions when the smaller one has at most one. Only the
six-label instance below discharges the smaller-corner hypothesis here.
-/
namespace Fugue

local notation "Z5" => ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {A : Type*} {D : ℕ} {interpret : FreeMonoid A →* Function.End (Fin 9)}
variable (S : ExactLinearStream A (Function.End (Fin 9)) Z5 (Fin 9 → Fin 9) interpret id D)
local notation "sem" => S.transitionMeaning Function.injective_id
local notation "rnk(" q ")" => Module.finrank Z5 (LinearMap.range (Subtype.val q))

private def disjointSwap (i : Fin 4) : Equiv.Perm (Fin (i.val+1+5)) :=
  Equiv.swap ⟨i.val+5, by omega⟩ ⟨i.val+4, by omega⟩ * Equiv.swap 0 1

private def disjointProduct (i : Fin 4) : Function.End (Fin 9) :=
  let a := prefixRetraction (by decide : 0 < 9) (i.val+5)
  let u := upperCornerPermutationMeaning (by omega : i.val+1 ≤ 4) (disjointSwap i)
  let v := upperCornerPermutationMeaning (by omega : i.val+1 ≤ 4) (disjointSwap i)⁻¹
  a * (u*a*v) * a

set_option maxHeartbeats 1200000 in
private theorem disjointProduct_spec (i : Fin 4) :
    IsIdempotentElem (disjointProduct i) ∧
      disjointProduct i ≠ prefixRetraction (by decide) (i.val+5) := by
  constructor
  · change disjointProduct i * disjointProduct i = disjointProduct i
    funext x
    fin_cases i <;> fin_cases x <;> decide
  · intro eq
    have atSource := congrFun eq (⟨i.val+4, by omega⟩ : Fin 9)
    fin_cases i <;> revert atSource <;> decide

set_option maxHeartbeats 1600000 in
theorem historical_adjacent_forbidden_le_two
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (i : Fin 4)
    (p : S.transitionMonoid) (hp : sem p = prefixRetraction (by decide) (i.val+1+5))
    (hpp : p*p=p) (rank : rnk(p)=11+2*(i.val+1))
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoid : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0)
    (lower : ∀ a : S.transitionMonoid, sem a = prefixRetraction (by decide) (i.val+5) →
      a*a=a → rnk(a)=11+2*i.val → Module.finrank Z5 (forbiddenRestrictionSpace S a.val.range) ≤ 1) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 2 := by
  obtain ⟨q,hq,_,qr⟩ := exact_transformation_five_nine_tight_upper_prefix hgen hD S i.val (by omega)
  obtain ⟨a,ha,haa,pa,ap,upper⟩ :=
    historical_nested_prefix_no_rank_increase S (i.val+5) (i.val+1+5) (by omega) p q hp hq hpp
  let labels : Fin (i.val+5) ↪ Fin 9 := Fin.castLEEmb (by omega)
  have present (j : Fin (i.val+5)) : labels j ∈ Set.range (sem a) := by
    refine ⟨labels j,?_⟩
    rw [ha]
    exact ite_eq_left j.isLt
  have low := exact_transformation_five_nine_history_rank_profile_nineteen hgen S i.val
    (by omega) a labels present
  have ar := Nat.le_antisymm (upper.trans qr.le) low
  obtain ⟨u,v,hu,hv,pu,_,pv,vp,uv,vu⟩ :=
    historical_tight_upper_prefix_permutation_unit S hgen (i.val+1) (by omega) p hp hpp rank (disjointSwap i)
  have meaning : sem (a*(u*a*v)*a) = disjointProduct i := by
    simp only [disjointProduct,map_mul,ha,hu,hv]
  obtain ⟨idem,different⟩ := disjointProduct_spec i
  exact historical_upper_forbidden_finrank_le_two_of_disjoint_conjugate S p a u v (10+2*i.val)
    hpp (rank.trans (by omega)) (ar.trans (by omega)) haa pa ap pu pv vp uv vu
    (lower a ha haa ar) phi avoid (meaning.symm ▸ idem) (by rw [meaning,ha]; exact different)

theorem historical_rank_thirteen_forbidden_restriction_finrank_le_two
    (hgen : Function.Surjective interpret) (hD : D ≤ 19) (p : S.transitionMonoid)
    (hp : sem p = prefixRetraction (by decide) 6) (hpp : p*p=p) (rank : rnk(p)=13)
    (phi : (Fin D → Z5) →ₗ[Z5] Z5)
    (avoid : ∀ t : S.transitionMonoid, phi (t.val S.initial) ≠ 0) :
    Module.finrank Z5 (forbiddenRestrictionSpace S p.val.range) ≤ 2 := by
  exact historical_adjacent_forbidden_le_two S hgen hD 0 p hp hpp rank phi avoid
    (fun a ha haa ar => historical_rank_eleven_forbidden_restriction_finrank_le_one
      S hgen hD a ha haa ar phi avoid)

end Fugue
