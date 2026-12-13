/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Transcendental

/-!
# Accepting the contradiction

One escape from any contradiction is to accept it: to say the thesis is both true and false.
The standard logic for doing so is Priest's Logic of Paradox (LP): three values, "true only",
"both", "false only"; a claim is accepted when it is true only or both. This file proves the
price of that move: in LP, accepting the negation of a claim does not rule the claim out, so
"you are wrong" no longer excludes "you are right".

All other files of the project use classical logic; this file is the only place LP is used, and
it does not touch the other results.
-/

namespace Skepticism

/-- The three values of LP. -/
inductive LP
  | trueOnly | both | falseOnly
  deriving DecidableEq

/-- LP negation swaps "true only" and "false only" and leaves "both" fixed. -/
def LP.neg : LP → LP
  | .trueOnly => .falseOnly
  | .both => .both
  | .falseOnly => .trueOnly

/-- English: “In LP, a claim is accepted if its value is true only or both.” -/
def LP.Accepted : LP → Prop
  | .trueOnly => True
  | .both => True
  | .falseOnly => False

/-- **In LP, a denial does not exclude what it denies.** Some value makes both a claim and its
negation accepted. -/
theorem lp_denial_compatible : ∃ x : LP, x.Accepted ∧ x.neg.Accepted :=
  ⟨.both, trivial, trivial⟩

/-- Classically, accepting a claim's negation excludes the claim. -/
theorem classical_denial_excludes (p : Prop) : ¬ (p ∧ ¬ p) :=
  fun ⟨h, hn⟩ => hn h

/-- In LP, accepting a claim's negation excludes the claim exactly when the claim's value is not
"both": the only exclusion LP offers is the classical one. -/
theorem lp_exclusion_iff (x : LP) : (x.neg.Accepted → ¬ x.Accepted) ↔ x ≠ .both := by
  cases x <;> simp [LP.neg, LP.Accepted]

end Skepticism
