/-!
# The setting

The setting has only four ingredients: situations (ways things could be), sentences (anything that
can be said), which sentences are true in which situation, and what the speaker believes in each
situation.

Nothing in this file says what "know", "certain" or "good reasons" mean. Those words enter only
as premises, each a single plain sentence, and only in the files that use them.

Sentences are never merged. Two sentences that are true in exactly the same situations remain two
different sentences, so believing "nothing can be known" is never the same thing as believing
"2 + 2 = 4". The main project's model did merge such sentences; see
`../docs/assessment-and-next-steps.md`.
-/

namespace Debate

universe u v

/-- English: “A setting consists of the situations, the sentences, which sentences are true in
which situation, and what the speaker believes in each situation.” -/
structure Setting where
  /-- The situations: ways things could be. -/
  Sit : Type u
  /-- The sentences: anything that can be said. -/
  Sent : Type v
  /-- Which sentences are true in which situation. -/
  holds : Sit → Sent → Prop
  /-- What the speaker believes in each situation. -/
  bel : Sit → Sent → Prop

variable {D : Setting.{u, v}}

/-- English: “A property of sentences is anything a sentence can have or lack in a situation:
being known, being certain, being well supported, being true, being believed, or anything
else.” -/
abbrev Property (D : Setting.{u, v}) : Type (max u v) := D.Sit → D.Sent → Prop

/-- English: “A sentence denies a property to everything if, in every situation where the
sentence is true, no sentence has that property there.” -/
def DeniesToAll (n : D.Sent) (r : Property D) : Prop := ∀ w, D.holds w n → ∀ x, ¬ r w x

/-- English: “A sentence denies a property to everything except itself if, in every situation
where the sentence is true, no other sentence has that property there.” -/
def DeniesToAllExcept (n : D.Sent) (r : Property D) : Prop :=
  ∀ w, D.holds w n → ∀ x, x ≠ n → ¬ r w x

/-- English: “Two sentences cannot both be true if no situation makes both of them true.” -/
def CannotBothBeTrue (a b : D.Sent) : Prop := ∀ w, ¬ (D.holds w a ∧ D.holds w b)

/-- English: “A sentence says "I have at least one belief" if it is true in exactly the
situations in which the speaker believes some sentence.” -/
def SaysIHaveABelief (h : D.Sent) : Prop := ∀ w, D.holds w h ↔ ∃ x, D.bel w x

/-- English: “A sentence says "I have no beliefs" if it is true in exactly the situations in
which the speaker believes no sentence.” -/
def SaysIHaveNoBeliefs (z : D.Sent) : Prop := ∀ w, D.holds w z ↔ ∀ x, ¬ D.bel w x

/-- English: “A sentence cannot be believed wrongly if it is true in every situation in which
the speaker believes it.” -/
def CannotBeBelievedWrongly (x : D.Sent) : Prop := ∀ w, D.bel w x → D.holds w x

end Debate
