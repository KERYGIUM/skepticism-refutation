/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Paraconsistent

/-!
# Non-vacuity: the hypotheses of every main theorem can hold together

A theorem proved from hypotheses that can never hold together would be empty. For each of the
main theorems this file exhibits a concrete frame in which all of its hypotheses hold at once.
Theorems whose conclusion is "these cannot all hold" (a contradiction) get a different check:
each part of the contradiction is shown to be satisfiable on its own, so that the contradiction
lies in the combination and not in one part.

## The skeptic's frame

`skepticFrame` models a person who believes that determinism is true, believes that they have
beliefs, believes "nothing can be known for certain" and "I know nothing for certain", and
cannot tell from the inside whether determinism is true (the hallucination premise holds for
it). Two situations, `true` (determinism holds) and `false` (it does not), with the same mental
state. The person believes: determinism (`det`), every necessary claim, and every impossible
claim. The last clause is forced, not chosen: by `believing_cannotKnow_false`, anyone who
believes "nothing can be known for certain" (on these standards) believes an impossible claim.
-/

namespace Skepticism

/-- The skeptic's frame. -/
def skepticFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ φ => (∀ v, φ v ↔ v = true) ∨ (∀ v, φ v) ∨ (∀ v, ¬ φ v)

/-- "Determinism is true" (a claim about the world). -/
def det : Claim skepticFrame := fun v => v = true

theorem sk_believes_det (w : Bool) : Believes det w := Or.inl fun _ => Iff.rfl

theorem sk_believes_necessary {φ : Claim skepticFrame} (h : ∀ v, φ v) (w : Bool) :
    Believes φ w := Or.inr (Or.inl h)

theorem sk_believes_impossible {φ : Claim skepticFrame} (h : ∀ v, ¬ φ v) (w : Bool) :
    Believes φ w := Or.inr (Or.inr h)

theorem sk_touched_det (w : Bool) : Touched det w := ⟨false, rfl, Bool.noConfusion⟩

theorem sk_open_det (w : Bool) : Open det w :=
  ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, Bool.noConfusion⟩⟩

theorem sk_knows_top {C : Standard skepticFrame} (hC : CountsNecessaryCertain C) (w : Bool) :
    Knows C (fun _ => True) w :=
  ⟨trivial, sk_believes_necessary (fun _ => trivial) w, hC _ (fun _ => trivial) w⟩

theorem sk_believes_cannotKnow {C : Standard skepticFrame} (hC : CountsNecessaryCertain C)
    (w : Bool) : Believes (CannotKnowAnything C) w :=
  sk_believes_impossible (fun v h => h v trivial _ (sk_knows_top hC v)) w

theorem sk_believes_knowsNothing (w : Bool) :
    Believes (KnowsNothing (F := skepticFrame) internalCert) w :=
  sk_believes_impossible (fun v h => h _ (sk_knows_top internalCert_countsNecessary v)) w

theorem sk_believes_hasBelief (w : Bool) : Believes (F := skepticFrame) HasBelief w :=
  sk_believes_necessary (fun v => ⟨det, sk_believes_det v⟩) w

/-! ## The master theorem and the headline -/

theorem master_hypotheses_consistent :
    SelfIncludingAt internalCert (CannotKnowAnything (F := skepticFrame) internalCert) true ∧
      SelfCertifyingAt internalCert (CannotKnowAnything (F := skepticFrame) internalCert) true ∧
      Believes (CannotKnowAnything (F := skepticFrame) internalCert) true :=
  ⟨cannotKnow_selfIncluding _ _ trivial,
    cannotKnow_selfCertifying internalCert_countsNecessary _ _,
    sk_believes_cannotKnow internalCert_countsNecessary true⟩

theorem classification_hypotheses_consistent :
    Believes (CannotKnowAnything (F := skepticFrame) internalCert) true :=
  sk_believes_cannotKnow internalCert_countsNecessary true

theorem headline_hypotheses_consistent_internal :
    CountsNecessaryCertain (F := skepticFrame) internalCert ∧
      Believes (CannotKnowAnything (F := skepticFrame) internalCert) true :=
  ⟨internalCert_countsNecessary, sk_believes_cannotKnow internalCert_countsNecessary true⟩

theorem headline_hypotheses_consistent_infallible :
    CountsNecessaryCertain (F := skepticFrame) infallibleCert ∧
      Believes (CannotKnowAnything (F := skepticFrame) infallibleCert) true :=
  ⟨infallibleCert_countsNecessary, sk_believes_cannotKnow infallibleCert_countsNecessary true⟩

/-- The skeptic's credences: counting over the two situations. -/
noncomputable def skCr : skepticFrame.Mind → Claim skepticFrame → Nat := fun _ φ => boolCount φ

theorem headline_hypotheses_consistent_prob :
    Normalized skCr 2 ∧ Believes (CannotKnowAnything (probCert skCr 2)) true :=
  ⟨fun _ => boolCount_top,
    sk_believes_cannotKnow (probCert_countsNecessary (fun _ => boolCount_top)) true⟩

theorem thesis_credence_hypotheses_consistent :
    Normalized countCr 2 ∧ BottomImpossible countCr 0 :=
  ⟨countCr_normalized, countCr_bottom⟩

/-- Each half of the retreat sentence is satisfiable on its own: the thesis can be true (for the
rustic Pyrrhonist, who does not believe it), and it can be believed (by the skeptic, falsely). -/
theorem retreat_sentence_halves_consistent :
    CannotKnowAnything (F := rusticFrame) internalCert true ∧
      Believes (CannotKnowAnything (F := skepticFrame) internalCert) true :=
  ⟨rustic_cannotKnow _ true, sk_believes_cannotKnow internalCert_countsNecessary true⟩

theorem knowsNothing_hypotheses_consistent :
    Believes (KnowsNothing (F := skepticFrame) internalCert) true :=
  sk_believes_knowsNothing true

theorem rustic_knowsNothing (C : Standard rusticFrame) (w : rusticFrame.Sit) :
    KnowsNothing C w :=
  fun _ hk => hk.2.1

/-- Each half of the first-person retreat sentence is satisfiable on its own. -/
theorem retreat_sentence_firstPerson_halves_consistent :
    KnowsNothing (F := rusticFrame) internalCert true ∧
      Believes (KnowsNothing (F := skepticFrame) internalCert) true :=
  ⟨rustic_knowsNothing _ true, sk_believes_knowsNothing true⟩

theorem headline_known_hypotheses_consistent :
    Believes (fun v => Believes (CannotKnowAnything (F := skepticFrame) internalCert) v →
      ¬ CannotKnowAnything internalCert v) true :=
  sk_believes_necessary (headline_necessary internalCert_countsNecessary) true

/-! ## The cogito and the retreat -/

theorem cogito_hypotheses_consistent : Believes (F := skepticFrame) HasBelief true :=
  sk_believes_hasBelief true

theorem retreat_hypotheses_consistent :
    Believes det true ∧ Believes (Believes det) true :=
  ⟨sk_believes_det true, sk_believes_necessary sk_believes_det true⟩

/-- "Determinism is false". -/
def notDet : Claim skepticFrame := fun v => ¬ v = true

theorem sk_not_believes_notDet (w : Bool) : ¬ Believes notDet w := by
  rintro (h | h | h)
  · exact (h false).mp Bool.noConfusion |> Bool.noConfusion
  · exact h true rfl
  · exact h false Bool.noConfusion

theorem second_retreat_hypotheses_consistent :
    Believes (Believes notDet) true ∧ ¬ Knows internalCert (Believes notDet) true :=
  ⟨sk_believes_impossible sk_not_believes_notDet true,
    fun hk => sk_not_believes_notDet true hk.1⟩

theorem accepting_hypotheses_consistent :
    let T : Claim unitFrame := CannotKnowAnything internalCert
    ClosedUnderMP (F := unitFrame) () ∧ Believes T () ∧ Believes (Believes T) () ∧
      Believes (fun v => Believes T v → ¬ T v) () :=
  ⟨fun _ _ _ _ => trivial, trivial, trivial, trivial⟩

/-! ## Scope, barrier, retreats -/

theorem barrier_hypotheses_consistent :
    Valid (fun γ => γ = Believes det) HasBelief ∧
      (∀ γ, (fun γ => γ = Believes det) γ → Internal γ) ∧
      (∀ γ, (fun γ => γ = Believes det) γ → γ true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w h
    exact ⟨det, h _ rfl⟩
  · intro γ hγ
    subst hγ
    exact believes_internal det
  · intro γ hγ
    subst hγ
    exact sk_believes_det true

theorem uncertainty_hypotheses_consistent :
    Valid (fun γ => γ = det) det ∧ Touched det true :=
  ⟨fun _ h => h det rfl, sk_touched_det true⟩

theorem report_hypotheses_consistent : Believes det true ∧ Touched det true :=
  ⟨sk_believes_det true, sk_touched_det true⟩

theorem attitude_hypotheses_consistent :
    let Γ : Claim skepticFrame → Prop :=
      fun γ => γ = det ∨ γ = CannotKnowAnything internalCert
    (¬ ∃ v, ∀ γ, Γ γ → γ v) ∧ (∀ γ, Γ γ → Believes γ true) := by
  intro Γ
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    exact hv _ (Or.inr rfl) v trivial _ (sk_knows_top internalCert_countsNecessary v)
  · rintro γ (h | h) <;> subst h
    · exact sk_believes_det true
    · exact sk_believes_cannotKnow internalCert_countsNecessary true

/-- **The surviving position is coherent.** The skeptic of the restricted thesis believes it,
it is true, he believes determinism, could be hallucinating about it, and believes that he has
beliefs. -/
theorem restricted_position_consistent :
    Believes (KnowsNothingTouched (F := skepticFrame) internalCert) true ∧
      KnowsNothingTouched (F := skepticFrame) internalCert true ∧
      Believes det true ∧ Touched det true ∧ Believes (F := skepticFrame) HasBelief true :=
  ⟨sk_believes_necessary (restricted_thesis_true_internal (F := skepticFrame)) true,
    restricted_thesis_true_internal (F := skepticFrame) true, sk_believes_det true,
    sk_touched_det true,
    sk_believes_hasBelief true⟩

/-- English: “On the fallibilist standard, every claim is certain enough: knowledge is simply
true belief.” Used only to show what "100%" adds. -/
def fallibleCert {F : Frame} : Standard F := fun _ _ => True

/-- **Certainty is not knowledge.** The restricted thesis can be true while the person knows, in
the fallibilist sense, the very claim about the world it denies certainty to. So "nothing can be
known 100%" implies "nothing can be known" only together with the premise that knowledge
requires certainty. -/
theorem restricted_compatible_with_fallible_knowledge :
    KnowsNothingTouched (F := skepticFrame) internalCert true ∧ Touched det true ∧
      ¬ Knows internalCert det true ∧ Knows fallibleCert det true :=
  ⟨restricted_thesis_true_internal (F := skepticFrame) true, sk_touched_det true,
    touched_not_known_internal (sk_touched_det true), ⟨rfl, sk_believes_det true, trivial⟩⟩

theorem countsNecessaryCertain_and_hypotheses_consistent :
    CountsNecessaryCertain (F := skepticFrame) internalCert ∧
      (∀ φ : Claim skepticFrame, Necessary φ → ∀ w, fallibleCert φ w) :=
  ⟨internalCert_countsNecessary, fun _ _ _ => trivial⟩

theorem retreat_gives_cogito_hypotheses_consistent :
    let T : Claim unitFrame := CannotKnowAnything internalCert
    ClosedUnderMP (F := unitFrame) () ∧
      Believes (fun v => Believes T v → HasBelief v) () ∧ Believes (Believes T) () :=
  ⟨fun _ _ _ _ => trivial, trivial, trivial⟩

/-- Each part of what `knowledge_norm_excludes_thesis` rules out is satisfiable on its own: the
rustic Pyrrhonist follows the certainty norm (he believes nothing), and the skeptic believes "I
know nothing for certain". -/
theorem knowledge_norm_parts_consistent :
    FollowsNorm (Knows (F := rusticFrame) internalCert) true ∧
      Believes (KnowsNothing (F := skepticFrame) internalCert) true :=
  ⟨fun _ h => h.elim, sk_believes_knowsNothing true⟩

/-! ## Luminosity -/

theorem equivalence_refutes_hypotheses_consistent :
    Equivalence (SameMind (F := skepticFrame)) ∧ BeliefPreserving (SameMind (F := skepticFrame)) ∧
      Believes (KnowsNothing (F := skepticFrame) (relCert SameMind)) true :=
  ⟨sameMind_equivalence, sameMind_beliefPreserving, sk_believes_knowsNothing true⟩

theorem cogito_relational_hypotheses_consistent :
    BeliefPreserving (SameMind (F := skepticFrame)) ∧ Believes (F := skepticFrame) HasBelief true :=
  ⟨sameMind_beliefPreserving, sk_believes_hasBelief true⟩

/-! ## Pyrrhonism -/

theorem pyrrhonist_no_open_belief_hypotheses_consistent :
    PyrrhonianAt (F := urbaneFrame) (true, true) ∧ Open worldIsSo (true, true) :=
  ⟨urbane_pyrrhonian _, (urbane_suspends_world _).1⟩

/-- Each part of the mixed stance is satisfiable on its own: the Pyrrhonian stance (urbane
Pyrrhonist), and believing a claim one's mind leaves open (the skeptic and determinism). -/
theorem mixed_stance_parts_consistent :
    PyrrhonianAt (F := urbaneFrame) (true, true) ∧ Believes det true ∧ Open det true :=
  ⟨urbane_pyrrhonian _, sk_believes_det true, sk_open_det true⟩

/-! ## Undermining -/

/-- A status that beliefs have only where determinism fails. -/
def groundedOnlyIfNotDet : Status skepticFrame := fun _ w => w = false

theorem undermining_hypotheses_consistent :
    Undermines det groundedOnlyIfNotDet ∧ groundedOnlyIfNotDet det false ∧
      FollowsNorm groundedOnlyIfNotDet false ∧ Believes det false := by
  refine ⟨?_, rfl, fun _ _ => rfl, sk_believes_det false⟩
  intro w hw φ hs
  have h1 : w = true := hw
  have h2 : w = false := hs
  exact Bool.noConfusion (h1.symm.trans h2)

/-! ## "I have no beliefs" -/

/-- The no-belief Pyrrhonist has no beliefs and does not believe that he has none. -/
theorem rustic_noBeliefs (w : rusticFrame.Sit) :
    NoBeliefs (F := rusticFrame) w ∧ ¬ Believes (F := rusticFrame) NoBeliefs w :=
  ⟨fun ⟨_, h⟩ => h, id⟩

theorem noBeliefs_hypotheses_consistent : Believes (F := unitFrame) NoBeliefs () := trivial

/-! ## "Nothing can be known for certain" and the mere possibility of believing it -/

theorem cannotKnow_false_if_believable_hypotheses_consistent :
    CountsNecessaryCertain (F := skepticFrame) internalCert ∧
      ∃ u, (fun _ => True) u ∧
        Believes (CannotKnow (F := skepticFrame) internalCert (fun _ => True)) u :=
  ⟨internalCert_countsNecessary, true, trivial,
    sk_believes_cannotKnow internalCert_countsNecessary true⟩

theorem cannotKnow_true_only_if_unbelievable_hypotheses_consistent :
    CannotKnow (F := rusticFrame) internalCert (fun _ => True) true :=
  rustic_cannotKnow _ true

/-! ## What it takes for "I know nothing for certain" to be true of a person -/

theorem knowsNothing_corollaries_hypotheses_consistent :
    KnowsNothing (F := rusticFrame) internalCert true ∧
      Internal (F := rusticFrame) (fun _ => True) ∧ Necessary (F := rusticFrame) (fun _ => True) :=
  ⟨rustic_knowsNothing _ true, fun _ _ _ => Iff.rfl, fun _ => trivial⟩

/-- Two situations, one mental state; the person believes exactly "the situation is `true`" (say,
"there is a chair here"). -/
def worldOnlyFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ φ => ∀ v, φ v ↔ v = true

/-- **A person can have beliefs and still be someone of whom "I know nothing for certain" is
true**: here the person believes a claim about the world, could be hallucinating about it, and
believes nothing else. -/
theorem worldOnly_knowsNothing :
    HasBelief (F := worldOnlyFrame) true ∧ KnowsNothing (F := worldOnlyFrame) internalCert true := by
  refine ⟨⟨fun v => v = true, fun _ => Iff.rfl⟩, ?_⟩
  apply knowsNothing_iff_all_touched.mpr
  intro φ hb
  exact ⟨false, rfl, fun h => Bool.noConfusion ((hb false).mp h)⟩

/-! ## The hyperbolic standard ignores the difference between right and wrong -/

/-- Two situations, one mental state; the person believes exactly the necessary claims. -/
def necFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ φ => ∀ v, φ v

/-- **On the hyperbolic standard, "knows nothing" is the verdict both for someone who cannot be
wrong and for someone who believes a contradiction.** In `necFrame` the person has beliefs, and
every one of them is known with certainty on the hallucination and infallibility readings; in
`skepticFrame` the person believes a claim that is false in every situation. On the hyperbolic
standard both know nothing. -/
theorem hyperbolic_ignores_error :
    Believes (F := necFrame) HasBelief true ∧
      (∀ φ, Believes (F := necFrame) φ true →
        Knows internalCert φ true ∧ Knows infallibleCert φ true) ∧
      KnowsNothing (F := necFrame) hyperbolicCert true ∧
      (∃ φ : Claim skepticFrame, Believes φ true ∧ ∀ v, ¬ φ v) ∧
      KnowsNothing (F := skepticFrame) hyperbolicCert true := by
  refine ⟨fun _ => ⟨fun _ => True, fun _ => trivial⟩, ?_, fun _ hk => hk.2.2, ?_,
    fun _ hk => hk.2.2⟩
  · intro φ hb
    exact ⟨⟨hb true, hb, fun v _ => hb v⟩, ⟨hb true, hb, fun v _ => hb v⟩⟩
  · exact ⟨fun _ => False, sk_believes_impossible (fun _ h => h) true, fun _ h => h⟩

/-! ## Building blocks -/

/-- **Every building-block claim can be believed**, so "false whenever believed" is never empty:
in `unitFrame`, where the person believes every claim, each one is believed. -/
theorem blocks_believable :
    Believes (F := unitFrame) NoBeliefs () ∧ Believes (F := unitFrame) SuspendsAll () ∧
      Believes (F := unitFrame) (MightBe NoBeliefs) () ∧
      Believes (F := unitFrame) (MightBe SuspendsAll) () ∧
      Believes (F := unitFrame) (CannotKnowAnything internalCert) () ∧
      Believes (F := unitFrame) (MightBe (CannotKnowAnything internalCert)) () ∧
      Believes (F := unitFrame) (KnowsNothing internalCert) () ∧
      Believes (F := unitFrame) (MightBe (KnowsNothing internalCert)) () :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem allOrNothing_selfFalsifying_hypotheses_consistent :
    CountsNecessaryCertain (F := skepticFrame) internalCert ∧
      AllOrNothing (CannotKnowAnything (F := skepticFrame) internalCert) ∧
      (∀ w, CannotKnowAnything (F := skepticFrame) internalCert w →
        ¬ Knows internalCert (CannotKnowAnything internalCert) w) :=
  ⟨internalCert_countsNecessary, cannotKnow_allOrNothing _ _, fun w h hk => h w trivial _ hk⟩

/-- Situations are pairs (mental state, how the world is). In mental state `true` the person
believes exactly the claims true at the situations with that mental state; in mental state
`false` the person believes exactly the claims true in every situation. -/
def nestedFrame : Frame.{0, 0} where
  Sit := Bool × Bool
  Mind := Bool
  mind := Prod.fst
  bel := fun m φ => (m = true ∧ ∀ s, φ s ↔ s.1 = true) ∨ (m = false ∧ ∀ s, φ s)

/-- A claim about the world. -/
def nX : Claim nestedFrame := fun s => s.2 = true

theorem nested_unsure (s : nestedFrame.Sit) : Suspends nX s := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact Bool.noConfusion ((h (true, false)).mpr rfl)
    · exact Bool.noConfusion (h (true, false))
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact ((h (true, true)).mpr rfl) rfl
    · exact h (true, true) rfl

theorem nested_not_believes_unsure (b : Bool) : ¬ Believes (Suspends nX) (true, b) := by
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact Bool.noConfusion ((h (false, false)).mp (nested_unsure _))
  · exact Bool.noConfusion h

theorem nested_not_believes_not_unsure (b : Bool) :
    ¬ Believes (fun s => ¬ Suspends nX s) (true, b) := by
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact ((h (true, false)).mpr rfl) (nested_unsure _)
  · exact Bool.noConfusion h

theorem nested_unsure_unsure_iff (s : nestedFrame.Sit) :
    Suspends (Suspends nX) s ↔ s.1 = true := by
  obtain ⟨a, b⟩ := s
  cases a
  · constructor
    · intro h
      exact absurd (Or.inr ⟨rfl, nested_unsure⟩) h.1
    · intro h
      exact Bool.noConfusion h
  · exact ⟨fun _ => rfl, fun _ => ⟨nested_not_believes_unsure b, nested_not_believes_not_unsure b⟩⟩

/-- **A person can be unsure whether they are unsure, and believe that they are.** In
`nestedFrame`, at the situation `(true, true)`, the person is unsure whether they are unsure
about a claim about the world, and believes this report: the hypotheses of `unsure_unsure_known`
hold together. -/
theorem unsure_unsure_hypotheses_consistent :
    Suspends (Suspends nX) (true, true) ∧ Believes (Suspends (Suspends nX)) (true, true) :=
  ⟨(nested_unsure_unsure_iff _).mpr rfl, Or.inl ⟨rfl, nested_unsure_unsure_iff⟩⟩

end Skepticism
