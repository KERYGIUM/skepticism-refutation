import Debate.Survivors

/-!
# Talking is not the same as believing

A skeptic who says "I have no beliefs" can obviously talk, and nothing here says otherwise. The
results are about what the speaker *believes*, that is, what they mean. They are not about what
the speaker can say. The example `talking_skeptic_consistent` shows a speaker who says everything
(including "I have no beliefs" and "you're wrong") while believing nothing, and that example is
consistent.

The debate point is therefore not "you can't debate". It is this: **if you mean what you say, you
have beliefs; if you don't mean it, you have not disagreed with me.**
-/

namespace Debate

universe u v

variable {D : Setting.{u, v}} {p z : D.Sent} {w : D.Sit}

/-- English: “The speaker disagrees with a sentence if they believe some sentence that is true
exactly when the first sentence is false.” -/
def DisagreesWith (w : D.Sit) (p : D.Sent) : Prop :=
  ∃ q, (∀ v, D.holds v q ↔ ¬ D.holds v p) ∧ D.bel w q

/-- **Whoever says "I have no beliefs" either says something false, or says something they do
not believe.** -/
theorem false_or_not_meant (hz : SaysIHaveNoBeliefs z) (w : D.Sit) :
    ¬ D.holds w z ∨ ¬ D.bel w z := by
  by_cases hb : D.bel w z
  · exact Or.inl (no_beliefs_false hz hb)
  · exact Or.inr hb

/-- **"Do you think I'm wrong?" — "Yes."** Whoever disagrees with anything has a belief, so
"I have no beliefs" is false of them. -/
theorem disagreeing_refutes_no_beliefs (hz : SaysIHaveNoBeliefs z) (hd : DisagreesWith w p) :
    ¬ D.holds w z :=
  fun h => match hd with
    | ⟨q, _, hb⟩ => (hz w).mp h q hb

/-- **"Do you think I'm wrong?" — "No."** Whoever has no beliefs disagrees with nothing. -/
theorem no_beliefs_no_disagreement (hnb : ∀ x, ¬ D.bel w x) : ¬ DisagreesWith w p :=
  fun ⟨q, _, hb⟩ => hnb q hb

end Debate

namespace Debate.Examples

open Debate

/-- Three sentences: my claim, "you're wrong", and "I have no beliefs". -/
inductive T
  | myClaim
  | youAreWrong
  | iHaveNoBeliefs

/-- Two situations: in `true` my claim is true, in `false` it is false. The skeptic believes
nothing in either. -/
def talker : Setting.{0, 0} where
  Sit := Bool
  Sent := T
  holds := fun w s => match s with
    | .myClaim => w = true
    | .youAreWrong => w = false
    | .iHaveNoBeliefs => True
  bel := fun _ _ => False

/-- In the example, the skeptic says every sentence. -/
def talkerSays : talker.Sit → talker.Sent → Prop := fun _ _ => True

/-- The sentence "you're wrong" really does say that my claim is false. -/
theorem youAreWrong_says_false (v : talker.Sit) :
    talker.holds v T.youAreWrong ↔ ¬ talker.holds v T.myClaim := by
  cases v <;> simp [talker]

/-- **The talking skeptic is consistent.** They say everything, including "I have no beliefs" and
"you're wrong"; they believe nothing; "I have no beliefs" is true of them; and they disagree with
nothing, so not with my claim either. -/
theorem talking_skeptic_consistent :
    (∀ w x, talkerSays w x) ∧ (∀ w x, ¬ talker.bel w x) ∧
      SaysIHaveNoBeliefs (D := talker) T.iHaveNoBeliefs ∧
      (∀ w, talker.holds w T.iHaveNoBeliefs) ∧
      (∀ w, ¬ DisagreesWith (D := talker) w T.myClaim) :=
  ⟨fun _ _ => trivial, fun _ _ h => h, fun _ => ⟨fun _ _ h => h, fun _ => trivial⟩,
    fun _ => trivial, fun _ => no_beliefs_no_disagreement (fun _ h => h)⟩

end Debate.Examples
