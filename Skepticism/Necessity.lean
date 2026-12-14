/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Luminosity

/-!
# Where the results stop: counterexamples

Each counterexample below shows that a hypothesis of a theorem in `Skepticism.Core` cannot be
dropped. Together with `Skepticism.Luminosity.nonEquivalence_escape` they mark every place where
some version of the skeptical thesis survives.

## Main results

* `infallible_escape`: on the infallibility reading, a person can believe "I know nothing for
  certain" truly. So `believing_knowsNothing_false` needs the hallucination reading. (The person
  in the example does not believe that they have a belief, so the cogito does not apply:
  `infallible_no_cogito`.)
* `nonPreserving_escape`: if "the same from the inside" is allowed to change what the person
  believes, the same happens.
* `hyperbolic_escape`: on a standard by which not even necessary truths are certain, a person can
  believe "nothing can be known for certain" truly. So `believing_cannotKnow_false` needs its
  hypothesis that necessary truths count as certain.
* `hyperbolic_thesis_true`, `hyperbolic_rules_out_nothing`: on such a standard the thesis is true
  in every situation of every frame and rules out no way things could be. (`Models` adds
  `hyperbolic_ignores_error`: it gives the same verdict to someone who cannot be wrong and to
  someone who believes a contradiction.)
* `infallible_report_not_known`: on the infallibility reading, believing p and believing "I
  believe p" does not give certainty that one believes p. So `retreat_known` needs the
  hallucination reading.
-/

namespace Skepticism

/-! ## A two-situation frame -/

/-- Two situations, each its own mental state. In mental state `false` the person believes
everything; in mental state `true` they believe exactly the claims that are not necessary. -/
def boolFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Bool
  mind := id
  bel := fun m φ => m = false ∨ ¬ ∀ v, φ v

theorem bool_cases_all {φ : Bool → Prop} (h₁ : φ true) (h₂ : φ false) : ∀ v, φ v := by
  intro v; cases v <;> assumption

/-- On the infallibility reading, at `false` something is known with certainty. -/
theorem bool_infallible_not_knowsNothing_false :
    ¬ KnowsNothing (F := boolFrame) infallibleCert false :=
  fun h => h (fun _ => True) ⟨trivial, Or.inl rfl, fun _ _ => trivial⟩

/-- On the infallibility reading, at `true` nothing is known with certainty. -/
theorem bool_infallible_knowsNothing_true :
    KnowsNothing (F := boolFrame) infallibleCert true := by
  rintro φ ⟨ht, hb, hc⟩
  have hf : φ false := hc false (Or.inl rfl)
  rcases hb with hb | hb
  · exact Bool.noConfusion hb
  · exact hb (bool_cases_all ht hf)

/-- **Escape on the infallibility reading.** At `true` the person believes "I know nothing for
certain", and it is true. -/
theorem infallible_escape :
    Believes (F := boolFrame) (KnowsNothing infallibleCert) true ∧
      KnowsNothing (F := boolFrame) infallibleCert true :=
  ⟨Or.inr (fun hall => bool_infallible_not_knowsNothing_false (hall false)),
    bool_infallible_knowsNothing_true⟩

/-- The person at `true` does not believe that they have a belief. -/
theorem infallible_no_cogito : ¬ Believes (F := boolFrame) HasBelief true := by
  rintro (h | h)
  · exact Bool.noConfusion h
  · apply h
    intro x
    exact ⟨fun _ => False, Or.inr (fun hall => hall x)⟩

/-- The relation that relates every two situations. It does not preserve beliefs in
`boolFrame`. -/
def totalRel : Bool → Bool → Prop := fun _ _ => True

theorem totalRel_not_beliefPreserving : ¬ BeliefPreserving (F := boolFrame) totalRel := by
  intro h
  have : Believes (F := boolFrame) (fun _ => True) false := Or.inl rfl
  have h' := (h false true (fun _ => True) trivial).mp this
  rcases h' with h' | h'
  · exact Bool.noConfusion h'
  · exact h' (fun _ => trivial)

/-- **Escape when "the same from the inside" may change beliefs.** -/
theorem nonPreserving_escape :
    Believes (F := boolFrame) (KnowsNothing (relCert totalRel)) true ∧
      KnowsNothing (F := boolFrame) (relCert totalRel) true := by
  have hfalse : ¬ KnowsNothing (F := boolFrame) (relCert totalRel) false :=
    fun h => h (fun _ => True) ⟨trivial, Or.inl rfl, fun _ _ => trivial⟩
  refine ⟨Or.inr (fun hall => hfalse (hall false)), ?_⟩
  rintro φ ⟨_, hb, hc⟩
  rcases hb with hb | hb
  · exact Bool.noConfusion hb
  · exact hb (fun v => hc v trivial)

/-! ## A standard on which nothing is certain -/

/-- English: “On a hyperbolic standard, no claim is certain, not even a necessary one.” -/
def hyperbolicCert {F : Frame} : Standard F := fun _ _ => False

/-- One situation, one mental state, and the person believes every claim. -/
def unitFrame : Frame.{0, 0} where
  Sit := Unit
  Mind := Unit
  mind := id
  bel := fun _ _ => True

theorem hyperbolic_not_countsNecessary :
    ¬ CountsNecessaryCertain (F := unitFrame) hyperbolicCert :=
  fun h => h (fun _ => True) (fun _ => trivial) ()

/-- **Escape on the hyperbolic standard.** The person believes "nothing can be known for
certain", and it is true. -/
theorem hyperbolic_escape :
    Believes (F := unitFrame) (CannotKnowAnything hyperbolicCert) () ∧
      CannotKnowAnything (F := unitFrame) hyperbolicCert () :=
  ⟨trivial, fun _ _ _ hk => hk.2.2⟩

/-- **On a hyperbolic standard, "nothing can be known for certain" is true in every situation of
every frame**, whatever the person believes and whatever the world is like. -/
theorem hyperbolic_thesis_true (F : Frame) (P : F.Sit → Prop) (w : F.Sit) :
    CannotKnow (F := F) hyperbolicCert P w :=
  fun _ _ _ hk => hk.2.2

/-- **On a hyperbolic standard, the thesis rules out no way things could be.** Every claim that is
true in some situation is true there together with the thesis. -/
theorem hyperbolic_rules_out_nothing {F : Frame} (P : F.Sit → Prop) (φ : Claim F)
    (h : ∃ w, φ w) : ∃ w, φ w ∧ CannotKnow (F := F) hyperbolicCert P w :=
  let ⟨w, hw⟩ := h
  ⟨w, hw, hyperbolic_thesis_true F P w⟩

/-! ## Reports of belief on the infallibility reading -/

/-- In mental state `true` the person believes every necessary claim and every claim true exactly
at `true`; in mental state `false` only the latter. -/
def reportFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Bool
  mind := id
  bel := fun m φ => (m = true ∧ ∀ v, φ v) ∨ (∀ v, φ v ↔ v = true)

theorem report_believes_top_iff (w : Bool) :
    Believes (F := reportFrame) (fun _ => True) w ↔ w = true := by
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact Bool.noConfusion ((h false).mp trivial)
  · intro h
    exact Or.inl ⟨h, fun _ => trivial⟩

/-- **On the infallibility reading, believing p and believing "I believe p" do not give
certainty that one believes p.** -/
theorem infallible_report_not_known :
    Believes (F := reportFrame) (fun _ => True) true ∧
      Believes (F := reportFrame) (Believes (fun _ => True)) true ∧
      ¬ Knows (F := reportFrame) infallibleCert (Believes (fun _ => True)) true := by
  have hrep : ∀ m : Bool, reportFrame.bel m (Believes (F := reportFrame) (fun _ => True)) :=
    fun _ => Or.inr report_believes_top_iff
  refine ⟨(report_believes_top_iff true).mpr rfl, hrep true, ?_⟩
  rintro ⟨_, _, hc⟩
  have := hc false (hrep false)
  exact Bool.noConfusion ((report_believes_top_iff false).mp this)

end Skepticism
