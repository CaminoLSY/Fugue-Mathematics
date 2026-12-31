/-
# ExactLinearStream: exact decoding with history-dependent linear states

Only the state vector is memory. Updates are linear, the decoder is arbitrary,
and exactness holds for every word. Equal semantic values need not have equal
states. In particular the canonical stream bridge cannot be used backwards.
-/

import Fugue.Theorem.CanonicalLinearStream

namespace Fugue

structure ExactLinearStream
    (A M K O : Type*) [Monoid M] [Field K]
    (interpret : FreeMonoid A →* M) (observe : M → O) (D : ℕ) where
  initial : Fin D → K
  step : A → Module.End K (Fin D → K)
  decode : (Fin D → K) → O
  exact_observation : ∀ w,
    decode ((FreeMonoid.lift step) w initial) = observe (interpret w)

namespace ExactLinearStream

variable {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O} {D : ℕ}
    (S : ExactLinearStream A M K O interpret observe D)

include S

def state (w : FreeMonoid A) : Fin D → K :=
  (FreeMonoid.lift S.step) w S.initial

theorem state_eq_implies_observation_eq {u v : FreeMonoid A}
    (h : S.state u = S.state v) : observe (interpret u) = observe (interpret v) := by
  rw [← S.exact_observation u, ← S.exact_observation v]
  exact congrArg S.decode h

theorem operator_eq_implies_semantics_eq (hobserve : Function.Injective observe)
    {u v : FreeMonoid A}
    (h : (FreeMonoid.lift S.step) u = (FreeMonoid.lift S.step) v) :
    interpret u = interpret v :=
  hobserve (S.state_eq_implies_observation_eq
    (congrArg (fun T => T S.initial) h))

/-- This bound also applies to a finite set of distinguishable words when the
semantic monoid has not been equipped with a finite enumeration. -/
theorem card_bound_of_words {I : Type*} [Fintype I] [Fintype K]
    (word : I → FreeMonoid A)
    (hinj : Function.Injective (fun i => observe (interpret (word i)))) :
    Fintype.card I ≤ Fintype.card K ^ D := by
  have hs : Function.Injective (fun i => S.state (word i)) := by
    intro i j hij
    exact hinj (S.state_eq_implies_observation_eq hij)
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hs

theorem card_bound [Fintype M] [Fintype K]
    (hgen : Function.Surjective interpret) (hobserve : Function.Injective observe) :
    Fintype.card M ≤ Fintype.card K ^ D := by
  classical
  apply S.card_bound_of_words (Function.surjInv hgen)
  intro a b hab
  exact hobserve (by simpa only [Function.surjInv_eq] using hab)

/-- The generated operator monoid covers the semantic monoid. It need not be
an isomorphic representation of that monoid. -/
abbrev transitionMonoid := ↥(MonoidHom.mrange (FreeMonoid.lift S.step))

private noncomputable def transitionWord (s : S.transitionMonoid) : FreeMonoid A :=
  s.property.choose

private theorem transitionWord_spec (s : S.transitionMonoid) :
    (FreeMonoid.lift S.step) (S.transitionWord s) = s.val :=
  s.property.choose_spec

noncomputable def transitionMeaning (hobserve : Function.Injective observe) :
    S.transitionMonoid →* M where
  toFun s := interpret (S.transitionWord s)
  map_one' := by
    rw [← interpret.map_one]
    apply S.operator_eq_implies_semantics_eq hobserve
    rw [S.transitionWord_spec, map_one]
    rfl
  map_mul' s t := by
    rw [← interpret.map_mul]
    apply S.operator_eq_implies_semantics_eq hobserve
    rw [S.transitionWord_spec, map_mul, S.transitionWord_spec, S.transitionWord_spec]
    rfl

theorem transitionMeaning_word (hobserve : Function.Injective observe) (w : FreeMonoid A) :
    S.transitionMeaning hobserve ((FreeMonoid.lift S.step).mrangeRestrict w) =
      interpret w := by
  apply S.operator_eq_implies_semantics_eq hobserve
  exact S.transitionWord_spec _

theorem transitionMeaning_eq_of_state_eq (hobserve : Function.Injective observe)
    {s t : S.transitionMonoid} (h : s.val S.initial = t.val S.initial) :
    S.transitionMeaning hobserve s = S.transitionMeaning hobserve t := by
  apply hobserve
  apply S.state_eq_implies_observation_eq
  change (FreeMonoid.lift S.step) (S.transitionWord s) S.initial =
    (FreeMonoid.lift S.step) (S.transitionWord t) S.initial
  rw [S.transitionWord_spec, S.transitionWord_spec]
  exact h

theorem transitionMeaning_surjective (hgen : Function.Surjective interpret)
    (hobserve : Function.Injective observe) :
    Function.Surjective (S.transitionMeaning hobserve) := by
  intro m
  obtain ⟨w, rfl⟩ := hgen m
  exact ⟨(FreeMonoid.lift S.step).mrangeRestrict w, S.transitionMeaning_word hobserve w⟩

/-- Replacing each input letter by a fixed word preserves exactness and
dimension, including when equal meanings have different states. -/
def alongWords {B : Type*} (replace : FreeMonoid B →* FreeMonoid A) :
    ExactLinearStream B M K O (interpret.comp replace) observe D where
  initial := S.initial
  step b := (FreeMonoid.lift S.step) (replace (FreeMonoid.of b))
  decode := S.decode
  exact_observation w := by
    have he : FreeMonoid.lift
        (fun b => (FreeMonoid.lift S.step) (replace (FreeMonoid.of b))) =
        (FreeMonoid.lift S.step).comp replace :=
      FreeMonoid.hom_eq (fun _ => rfl)
    rw [he]
    exact S.exact_observation (replace w)

noncomputable def changeGenerators {B : Type*}
    (other : FreeMonoid B →* M) (hgen : Function.Surjective interpret) :
    ExactLinearStream B M K O other observe D := by
  let word : B → FreeMonoid A := fun b => Function.surjInv hgen (other (FreeMonoid.of b))
  let replace : FreeMonoid B →* FreeMonoid A := FreeMonoid.lift word
  have he : interpret.comp replace = other := by
    apply FreeMonoid.hom_eq
    intro b
    change interpret ((FreeMonoid.lift word) (FreeMonoid.of b)) = other (FreeMonoid.of b)
    rw [FreeMonoid.lift_eval_of]
    exact Function.surjInv_eq hgen _
  exact he ▸ S.alongWords replace

end ExactLinearStream

def CanonicalLinearStream.toExactLinearStream
    {A M K O : Type*} [Monoid M] [Field K]
    {interpret : FreeMonoid A →* M} {observe : M → O} {D : ℕ}
    (S : CanonicalLinearStream A M K O interpret observe D) :
    ExactLinearStream A M K O interpret observe D where
  initial := S.initial
  step := S.step
  decode := S.decode
  exact_observation := S.exact_observation

/-- A separating linear action of a covering monoid gives a stream for its
homomorphic image. Histories may retain the element of the cover. -/
noncomputable def LinearCyclicRep.toExactLinearStreamOfCover
    {A H M K O : Type*} [Monoid H] [Monoid M] [Field K] {D : ℕ}
    (R : LinearCyclicRep H K D) (letters : FreeMonoid A →* H)
    (project : H →* M) (observe : M → O) :
    ExactLinearStream A M K O (project.comp letters) observe D := by
  let S := ((R.toCanonicalLinearSummary (observe ∘ project)).toCanonicalLinearStream
    letters).toExactLinearStream
  exact {
    initial := S.initial
    step := S.step
    decode := S.decode
    exact_observation := S.exact_observation }

noncomputable def exactLinearStreamDimension
    (A M K O : Type*) [Monoid M] [Field K]
    (interpret : FreeMonoid A →* M) (observe : M → O) : WithTop ℕ :=
  minimumDimension (fun D => Nonempty (ExactLinearStream A M K O interpret observe D))

theorem exact_stream_feasible_generator_independent
    {A B M K O : Type*} [Monoid M] [Field K]
    {left : FreeMonoid A →* M} {right : FreeMonoid B →* M} (observe : M → O)
    (hleft : Function.Surjective left) (hright : Function.Surjective right) (D : ℕ) :
    Nonempty (ExactLinearStream A M K O left observe D) ↔
      Nonempty (ExactLinearStream B M K O right observe D) :=
  ⟨fun h => h.map (fun S => S.changeGenerators right hleft),
    fun h => h.map (fun S => S.changeGenerators left hright)⟩

/-- The unrestricted optimum is an invariant of the semantic task, rather
than of a choice of surjective generating alphabet. -/
theorem exact_stream_dimension_generator_independent
    {A B M K O : Type*} [Monoid M] [Field K]
    {left : FreeMonoid A →* M} {right : FreeMonoid B →* M} (observe : M → O)
    (hleft : Function.Surjective left) (hright : Function.Surjective right) :
    exactLinearStreamDimension A M K O left observe =
      exactLinearStreamDimension B M K O right observe :=
  minimumDimension_congr (exact_stream_feasible_generator_independent observe hleft hright)

theorem exact_stream_dimension_le_canonical
    {A M K O : Type*} [Monoid M] [Field K]
    (interpret : FreeMonoid A →* M) (observe : M → O) :
    exactLinearStreamDimension A M K O interpret observe ≤
      canonicalLinearStreamDimension A M K O interpret observe :=
  minimumDimension_mono (fun _ h => h.map CanonicalLinearStream.toExactLinearStream)

theorem exact_stream_dimension_le_linear
    {A M K O : Type*} [Monoid M] [Field K]
    (interpret : FreeMonoid A →* M) (observe : M → O) :
    exactLinearStreamDimension A M K O interpret observe ≤ linearCyclicDimension M K :=
  minimumDimension_mono (fun _ h => h.map (fun R =>
    ((R.toCanonicalLinearSummary observe).toCanonicalLinearStream interpret).toExactLinearStream))

theorem counting_dimension_le_exact_stream
    {A M K O : Type*} [Monoid M] [Field K] [Fintype M] [Fintype K]
    {interpret : FreeMonoid A →* M} {observe : M → O}
    (hgen : Function.Surjective interpret) (hobserve : Function.Injective observe) :
    finiteStateDimension (Fintype.card K) (Fintype.card M) ≤
      exactLinearStreamDimension A M K O interpret observe :=
  minimumDimension_mono (fun _ h => by
    obtain ⟨S⟩ := h
    exact S.card_bound hgen hobserve)

end Fugue
