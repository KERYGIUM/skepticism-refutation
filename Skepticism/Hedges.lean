/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Pyrrhonism

/-!
# Hedges: softer ways of saying something

"I believe X", "I am unsure whether X", "it appears to me that X", "for all I can tell, X might be
true", "given my evidence, X is doubtful": each is a softer way of speaking about X. This file
proves three things about them.

1. **Whatever X is about**, each hedge on X is a claim about the speaker's own mind
   (`hedges_internal_for_every_claim`). Nothing is assumed about X: X may be about tigers,
   determinism, or anything else.
2. Held and true, each hedge is known with certainty on the hallucination reading
   (`unsure_known`, `appears_known`, `mightBe_known`, `doubtful_known`; for "I believe X",
   `retreat_known`).
3. The certainty comes from the form of the hedge, not from X: X itself can stay something one
   could be hallucinating about while every hedge on it is known with certainty
   (`tiger_contrast`).

A hedge is not a problem in itself. It is a problem only for the thesis that nothing can be known
for certain: held truly, a hedge is something known for certain, so that thesis is false
(`true_belief_about_self_refutes` and its instances `unsure_refutes`, `appears_refutes`,
`mightBe_refutes`, `doubtful_refutes`). So no retreat to a softer way of speaking gets below
certainty.

"I doubt X" is covered when it means "I am unsure whether X" (`Suspends`) or "given my evidence,
X is doubtful" (`DoubtfulGivenEvidence`). Read as "X is objectively unlikely", it is a claim about
the world, not about the speaker, and is not a hedge in this sense.
-/

namespace Skepticism

universe u v t

variable {F : Frame.{u, v}}

/-- Every claim whose truth depends only on the person's mental state is about their own mind. -/
theorem ofMind_internal (Q : F.Mind → Prop) : Internal (fun w => Q (F.mind w)) := by
  intro w v h
  show Q (F.mind w) ↔ Q (F.mind v)
  have h' : F.mind v = F.mind w := h
  rw [h']

/-! ## The hedges -/

/-- English: “'It appears to me that X': the mental state the person is in presents X as being
so.” The appearance relation `A` is a parameter: whatever appearing is, it is a feature of the
mental state. -/
def AppearsTo (A : F.Mind → Claim F → Prop) (X : Claim F) : Claim F := fun w => A (F.mind w) X

/-- English: “'For all I can tell, X might be true': some situation indistinguishable from the
inside makes X true.” -/
def MightBe (X : Claim F) : Claim F := fun w => ∃ v, SameMind w v ∧ X v

/-- English: “'Given my evidence, X is doubtful': the person's credence in X, which is fixed by
their mental state, is low.” The credence function `cr` and what counts as `low` are
parameters. -/
def DoubtfulGivenEvidence {α : Type t} (cr : F.Mind → Claim F → α) (low : α → Prop)
    (X : Claim F) : Claim F :=
  fun w => low (cr (F.mind w) X)

/-! ## Every hedge, on every claim, is about oneself -/

/-- "I am unsure whether X" is about one's own mind, whatever X is. -/
theorem suspends_internal (X : Claim F) : Internal (Suspends X) := by
  intro w v h
  have h₁ := believes_internal X w v h
  have h₂ := believes_internal (fun u => ¬ X u) w v h
  exact ⟨fun ⟨a, b⟩ => ⟨fun c => a (h₁.mpr c), fun c => b (h₂.mpr c)⟩,
    fun ⟨a, b⟩ => ⟨fun c => a (h₁.mp c), fun c => b (h₂.mp c)⟩⟩

/-- "It appears to me that X" is about one's own mind, whatever X is. -/
theorem appearsTo_internal (A : F.Mind → Claim F → Prop) (X : Claim F) :
    Internal (AppearsTo A X) :=
  ofMind_internal (fun m => A m X)

/-- "For all I can tell, X might be true" is about one's own mind, whatever X is. -/
theorem mightBe_internal (X : Claim F) : Internal (MightBe X) := by
  intro w v h
  constructor
  · rintro ⟨x, hx, hX⟩
    exact ⟨x, sameMind_trans (sameMind_symm h) hx, hX⟩
  · rintro ⟨x, hx, hX⟩
    exact ⟨x, sameMind_trans h hx, hX⟩

/-- "Given my evidence, X is doubtful" is about one's own mind, whatever X is. -/
theorem doubtful_internal {α : Type t} (cr : F.Mind → Claim F → α) (low : α → Prop)
    (X : Claim F) : Internal (DoubtfulGivenEvidence cr low X) :=
  ofMind_internal (fun m => low (cr m X))

/-- **Whatever X is about, every hedge on X is a claim about the speaker's own mind.** No
assumption is made about X. -/
theorem hedges_internal_for_every_claim (A : F.Mind → Claim F → Prop) {α : Type t}
    (cr : F.Mind → Claim F → α) (low : α → Prop) (X : Claim F) :
    Internal (Believes X) ∧ Internal (Suspends X) ∧ Internal (AppearsTo A X) ∧
      Internal (MightBe X) ∧ Internal (DoubtfulGivenEvidence cr low X) :=
  ⟨believes_internal X, suspends_internal X, appearsTo_internal A X, mightBe_internal X,
    doubtful_internal cr low X⟩

/-! ## Held and true, every hedge is known with certainty -/

/-- Whoever is unsure whether X, and believes that they are, knows it with certainty. -/
theorem unsure_known {X : Claim F} {w : F.Sit} (ht : Suspends X w)
    (hb : Believes (Suspends X) w) : Knows internalCert (Suspends X) w :=
  internal_true_believed_known (suspends_internal X) ht hb

/-- Whoever is appeared to that X, and believes that it so appears, knows it with certainty. -/
theorem appears_known {A : F.Mind → Claim F → Prop} {X : Claim F} {w : F.Sit}
    (ht : AppearsTo A X w) (hb : Believes (AppearsTo A X) w) :
    Knows internalCert (AppearsTo A X) w :=
  internal_true_believed_known (appearsTo_internal A X) ht hb

/-- Whoever holds truly that, for all they can tell, X might be true, knows it with certainty. -/
theorem mightBe_known {X : Claim F} {w : F.Sit} (ht : MightBe X w)
    (hb : Believes (MightBe X) w) : Knows internalCert (MightBe X) w :=
  internal_true_believed_known (mightBe_internal X) ht hb

/-- Whoever holds truly that, given their evidence, X is doubtful, knows it with certainty. -/
theorem doubtful_known {α : Type t} {cr : F.Mind → Claim F → α} {low : α → Prop} {X : Claim F}
    {w : F.Sit} (ht : DoubtfulGivenEvidence cr low X w)
    (hb : Believes (DoubtfulGivenEvidence cr low X) w) :
    Knows internalCert (DoubtfulGivenEvidence cr low X) w :=
  internal_true_believed_known (doubtful_internal cr low X) ht hb

/-! ## A hedge is a problem only for "nothing can be known for certain" -/

/-- **Whoever holds a true claim about their own mind knows something with certainty**, so "I know
nothing for certain" is false of them, and so is "nothing can be known for certain" (for any
range of possibility that includes their situation). -/
theorem true_belief_about_self_refutes {ψ : Claim F} (hψ : Internal ψ) {w : F.Sit}
    (ht : ψ w) (hb : Believes ψ w) :
    ¬ KnowsNothing (internalCert (F := F)) w ∧
      ∀ P : F.Sit → Prop, P w → ¬ CannotKnow (internalCert (F := F)) P w :=
  ⟨fun hn => hn ψ (internal_true_believed_known hψ ht hb),
    fun _ hw hc => hc w hw ψ (internal_true_believed_known hψ ht hb)⟩

theorem unsure_refutes {X : Claim F} {w : F.Sit} (ht : Suspends X w)
    (hb : Believes (Suspends X) w) : ¬ KnowsNothing (internalCert (F := F)) w :=
  (true_belief_about_self_refutes (suspends_internal X) ht hb).1

theorem appears_refutes {A : F.Mind → Claim F → Prop} {X : Claim F} {w : F.Sit}
    (ht : AppearsTo A X w) (hb : Believes (AppearsTo A X) w) :
    ¬ KnowsNothing (internalCert (F := F)) w :=
  (true_belief_about_self_refutes (appearsTo_internal A X) ht hb).1

theorem mightBe_refutes {X : Claim F} {w : F.Sit} (ht : MightBe X w)
    (hb : Believes (MightBe X) w) : ¬ KnowsNothing (internalCert (F := F)) w :=
  (true_belief_about_self_refutes (mightBe_internal X) ht hb).1

theorem doubtful_refutes {α : Type t} {cr : F.Mind → Claim F → α} {low : α → Prop}
    {X : Claim F} {w : F.Sit} (ht : DoubtfulGivenEvidence cr low X w)
    (hb : Believes (DoubtfulGivenEvidence cr low X) w) :
    ¬ KnowsNothing (internalCert (F := F)) w :=
  (true_belief_about_self_refutes (doubtful_internal cr low X) ht hb).1

/-! ## The certainty comes from the hedge, not from X: tigers -/

/-- Situations are pairs (how things appear, how tigers are). The mental state is how things
appear. In mental state `true` the person believes "it appears so" and every necessary claim. -/
def tigerFrame : Frame.{0, 0} where
  Sit := Bool × Bool
  Mind := Bool
  mind := Prod.fst
  bel := fun m φ => m = true ∧ ((∀ s, φ s ↔ s.1 = true) ∨ ∀ s, φ s)

/-- "Tigers are orange": a claim about the world. -/
def tigersOrange : Claim tigerFrame := fun s => s.2 = true

/-- In mental state `true`, it appears that tigers are orange. -/
def tigerAppears : tigerFrame.Mind → Claim tigerFrame → Prop :=
  fun m X => m = true ∧ X = tigersOrange

open Classical in
/-- Credence given one's evidence: the number of situations indistinguishable from the inside
(out of 2) in which the claim is true. -/
noncomputable def tigerCr (m : Bool) (X : Claim tigerFrame) : Nat :=
  (if X (m, true) then 1 else 0) + (if X (m, false) then 1 else 0)

theorem tiger_believes_necessary {φ : Claim tigerFrame} (h : ∀ s, φ s) (b : Bool) :
    Believes φ (true, b) :=
  ⟨rfl, Or.inr h⟩

/-- The person is unsure whether tigers are orange, in every situation. -/
theorem tiger_unsure (s : tigerFrame.Sit) : Suspends tigersOrange s := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact Bool.noConfusion ((h (true, false)).mpr rfl)
    · exact Bool.noConfusion (h (true, false))
  · rintro ⟨_, h | h⟩
    · exact ((h (true, true)).mpr rfl) rfl
    · exact h (true, true) rfl

/-- For all the person can tell, tigers might be orange, in every situation. -/
theorem tiger_mightBe (s : tigerFrame.Sit) : MightBe tigersOrange s :=
  ⟨(s.1, true), rfl, rfl⟩

/-- Given the person's evidence, "tigers are orange" has credence one half: not more likely than
not. -/
theorem tiger_doubtful (s : tigerFrame.Sit) :
    DoubtfulGivenEvidence tigerCr (· ≤ 1) tigersOrange s := by
  show tigerCr s.1 tigersOrange ≤ 1
  simp [tigerCr, tigersOrange]

/-- **The certainty comes from the hedge, not from X.** The person could be hallucinating about
whether tigers are orange; yet "it appears to me that tigers are orange", "I am unsure whether
tigers are orange", "for all I can tell, tigers might be orange" and "given my evidence, that
tigers are orange is doubtful" are each known with certainty. -/
theorem tiger_contrast :
    Touched tigersOrange (true, true) ∧
      Knows internalCert (AppearsTo tigerAppears tigersOrange) (true, true) ∧
      Knows internalCert (Suspends tigersOrange) (true, true) ∧
      Knows internalCert (MightBe tigersOrange) (true, true) ∧
      Knows internalCert (DoubtfulGivenEvidence tigerCr (· ≤ 1) tigersOrange) (true, true) := by
  refine ⟨⟨(true, false), rfl, Bool.noConfusion⟩, ?_, ?_, ?_, ?_⟩
  · exact appears_known ⟨rfl, rfl⟩ ⟨rfl, Or.inl fun _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩⟩
  · exact unsure_known (tiger_unsure _) (tiger_believes_necessary tiger_unsure _)
  · exact mightBe_known (tiger_mightBe _) (tiger_believes_necessary tiger_mightBe _)
  · exact doubtful_known (tiger_doubtful _) (tiger_believes_necessary tiger_doubtful _)

end Skepticism
