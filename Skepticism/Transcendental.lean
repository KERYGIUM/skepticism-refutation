/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Undermining

/-!
# Connection to transcendental arguments

A transcendental argument infers that something is the case from the fact that it is a
precondition of something the opponent cannot give up, here, of having beliefs at all. This file
states that form precisely, proves what it delivers when it succeeds, proves that granting the
hallucination premise for a claim is the same as denying it is such a precondition, and states
Barry Stroud's objection as a counterexample.

The project's own main results are arguments of this form, with the act of believing the
skeptical thesis as the starting point: `retorsion_cannotKnow`.

## Main results

* `precondition_iff_untouched`: a claim is a precondition of belief exactly when, wherever the
  person has a belief, they could not be hallucinating about it.
* `precondition_known_internal`, `precondition_known_infallible`: on both readings, whoever
  believes a precondition of belief knows it with certainty.
* `touched_not_precondition`: granting "we could be hallucinating about φ", where one has beliefs,
  is denying that φ is a precondition of belief.
* `stroud_gap`: that everyone with beliefs must *believe* φ does not make φ a precondition of
  belief; φ can still be something one could be hallucinating about.
* `retorsion_cannotKnow`: the falsity of "nothing can be known for certain" is a precondition of
  believing it.
* `thinker_precondition_known`: a claim about the world, not a necessary truth, can be a
  precondition of belief, and is then known with certainty (non-vacuity).
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-- English: “A claim is a precondition of belief if it is true in every situation in which the
person has a belief.” -/
def PreconditionOfBelief (φ : Claim F) : Prop := ∀ w, HasBelief w → φ w

/-- "I have a belief" is a precondition of belief. -/
theorem hasBelief_precondition : PreconditionOfBelief (HasBelief (F := F)) := fun _ h => h

/-- **A precondition of belief is exactly a claim one can never be hallucinating about while
having beliefs.** -/
theorem precondition_iff_untouched {φ : Claim F} :
    PreconditionOfBelief φ ↔ ∀ w, HasBelief w → ¬ Touched φ w := by
  constructor
  · rintro hp w hw ⟨v, hv, hn⟩
    exact hn (hp v ((hasBelief_internal w v hv).mp hw))
  · intro h w hw
    exact internalCert_true (internalCert_iff_not_touched.mpr (h w hw))

/-- **On the hallucination reading, whoever believes a precondition of belief knows it with
certainty.** -/
theorem precondition_known_internal {φ : Claim F} (hp : PreconditionOfBelief φ) {w : F.Sit}
    (hb : Believes φ w) : Knows internalCert φ w := by
  have hw : HasBelief w := ⟨φ, hb⟩
  exact ⟨hp w hw, hb, fun v hv => hp v ((hasBelief_internal w v hv).mp hw)⟩

/-- **On the infallibility reading, whoever believes a precondition of belief knows it with
certainty.** -/
theorem precondition_known_infallible {φ : Claim F} (hp : PreconditionOfBelief φ) {w : F.Sit}
    (hb : Believes φ w) : Knows infallibleCert φ w :=
  ⟨hp w ⟨φ, hb⟩, hb, fun v hv => hp v ⟨φ, hv⟩⟩

/-- **Granting the hallucination premise for a claim, where one has beliefs, is denying that the
claim is a precondition of belief.** -/
theorem touched_not_precondition {φ : Claim F} {w : F.Sit} (hw : HasBelief w)
    (ht : Touched φ w) : ¬ PreconditionOfBelief φ :=
  fun hp => let ⟨v, hv, hn⟩ := ht; hn (hp v ((hasBelief_internal w v hv).mp hw))

/-- English: “Belief in a claim is required if the person believes it in every situation in which
they have a belief.” -/
def BeliefRequired (φ : Claim F) : Prop := ∀ w, HasBelief w → Believes φ w

/-- One situation where the claim "the situation is `true`" holds and one where it fails, with
the same mental state; that mental state believes exactly that claim. -/
def stroudFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ φ => ∀ b, φ b ↔ b = true

/-- **Stroud's gap.** Belief in a claim can be required of everyone with beliefs, while the claim
is not a precondition of belief and the person could be hallucinating about it. -/
theorem stroud_gap :
    let φ : Claim stroudFrame := fun b => b = true
    BeliefRequired φ ∧ ¬ PreconditionOfBelief φ ∧ Touched φ true := by
  intro φ
  have hreq : BeliefRequired φ := fun _ _ _ => Iff.rfl
  have ht : Touched φ true := ⟨false, rfl, Bool.noConfusion⟩
  exact ⟨hreq, touched_not_precondition ⟨φ, fun _ => Iff.rfl⟩ ht, ht⟩

/-- English: “A claim is a precondition of believing a thesis if it is true in every situation in
which the person believes the thesis.” -/
def PreconditionOfBelieving (T ψ : Claim F) : Prop := ∀ w, Believes T w → ψ w

/-- **Retorsion.** On every standard that counts necessary truths as certain, the falsity of
"nothing can be known for certain" is a precondition of believing it. -/
theorem retorsion_cannotKnow {C : Standard F} (hC : CountsNecessaryCertain C) :
    PreconditionOfBelieving (CannotKnowAnything C) (fun w => ¬ CannotKnowAnything C w) :=
  cannotKnow_belief_implies_negation hC

/-- **Retorsion, general form.** The falsity of any thesis that includes and certifies itself is
a precondition of believing it. -/
theorem retorsion {C : Standard F} {T : Claim F} (hinc : ∀ w, SelfIncludingAt C T w)
    (hcert : ∀ w, SelfCertifyingAt C T w) : PreconditionOfBelieving T (fun w => ¬ T w) :=
  fun w hb => master (hinc w) (hcert w) hb

/-! ## A world claim that is a precondition of belief -/

/-- Two situations, each its own mental state. At `true` the person believes every claim true at
`true`; at `false` they have no beliefs. -/
def thinkerFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Bool
  mind := id
  bel := fun m φ => m = true ∧ φ true

/-- "The situation is `true`": a claim that is not necessary. -/
def thinkerClaim : Claim thinkerFrame := fun b => b = true

theorem thinkerClaim_not_necessary : ¬ Necessary thinkerClaim :=
  fun h => Bool.noConfusion (h false)

theorem thinkerClaim_precondition : PreconditionOfBelief thinkerClaim := by
  rintro w ⟨_, hm, _⟩
  exact hm

/-- **Non-vacuity of the transcendental form.** A claim that is not a necessary truth is a
precondition of belief, is believed, and is known with certainty. -/
theorem thinker_precondition_known :
    ¬ Necessary thinkerClaim ∧ PreconditionOfBelief thinkerClaim ∧
      Knows (F := thinkerFrame) internalCert thinkerClaim true :=
  ⟨thinkerClaim_not_necessary, thinkerClaim_precondition,
    precondition_known_internal thinkerClaim_precondition ⟨rfl, rfl⟩⟩

end Skepticism
