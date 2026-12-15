import Debate.Rule

/-!
# "We can't know anything"

This file adds one premise: the everyday view of knowledge. Whatever is true, believed, and
believed for good reasons is known. "Good reasons" is left open: the speaker may mean by it
whatever they like.
-/

namespace Debate

universe u v

variable {D : Setting.{u, v}} {n : D.Sent} {know good : Property D} {w : D.Sit}

/-- **Premise.** English: “On the everyday view of knowledge, whatever is true, believed, and
believed for good reasons is known.” -/
def EverydayKnowledge (know good : Property D) : Prop :=
  ∀ w x, D.holds w x → D.bel w x → good w x → know w x

/-- **"We can't know anything", believed for good reasons, is false.** -/
theorem good_reasons_make_it_false (hE : EverydayKnowledge know good) (hn : DeniesToAll n know)
    (hb : D.bel w n) (hg : good w n) : ¬ D.holds w n :=
  fun h => self_rule hn (hE w n h hb hg) h

/-- **The dilemma.** Whoever believes "we can't know anything" either believes something false,
or has no good reason for believing it. -/
theorem false_or_groundless (hE : EverydayKnowledge know good) (hn : DeniesToAll n know)
    (hb : D.bel w n) : ¬ D.holds w n ∨ ¬ good w n := by
  by_cases hg : good w n
  · exact Or.inl (good_reasons_make_it_false hE hn hb hg)
  · exact Or.inr hg

end Debate
