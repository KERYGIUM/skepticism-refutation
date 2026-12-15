import Debate.Knowing

/-!
# "We can't know anything for certain", and the question "Do you have at least one belief?"

This file adds two premises.

1. Whatever is true, believed and certain is known for certain. This is the skeptic's own
   meaning of "known for certain".
2. If the speaker cannot believe "I have at least one belief" wrongly, then believing it makes it
   certain for them. This premise is deliberately narrow. It speaks about one sentence only. A
   broad version ("anything that cannot be believed wrongly is certain") would also certify a
   lucky guess at a mathematical truth (`broad_premise_certifies_lucky_guess` in
   `Debate/Survivors.lean`), which is the flaw of the main project's second result.

The fact that "I have at least one belief" cannot be believed wrongly is proved, not assumed
(`i_have_a_belief_cannot_be_wrong`).
-/

namespace Debate

universe u v

variable {D : Setting.{u, v}} {n h z x : D.Sent} {knowC cert : Property D} {w : D.Sit}

/-- **Premise.** English: “Whatever is true, believed and certain is known for certain.” -/
def CertainKnowledge (knowC cert : Property D) : Prop :=
  ∀ w x, D.holds w x → D.bel w x → cert w x → knowC w x

/-- **Premise.** English: “If the speaker cannot believe "I have at least one belief" wrongly,
then believing it makes it certain for them.” -/
def NoErrorNoDoubt (cert : Property D) (h : D.Sent) : Prop :=
  CannotBeBelievedWrongly h → ∀ w, D.bel w h → cert w h

/-- **Proved, not assumed: "I have at least one belief" cannot be believed wrongly.** Believing it
is itself a belief. -/
theorem i_have_a_belief_cannot_be_wrong (hh : SaysIHaveABelief h) : CannotBeBelievedWrongly h :=
  fun w hb => (hh w).mpr ⟨h, hb⟩

/-- **Whoever believes anything at all, "I have at least one belief" is true of them.** This
includes whoever believes "nothing can be known for certain". -/
theorem believer_has_a_belief (hh : SaysIHaveABelief h) (hb : D.bel w x) : D.holds w h :=
  (hh w).mpr ⟨x, hb⟩

/-- **Whoever believes that they have at least one belief knows it for certain.** -/
theorem i_have_a_belief_known (hK : CertainKnowledge knowC cert) (hN : NoErrorNoDoubt cert h)
    (hh : SaysIHaveABelief h) (hb : D.bel w h) : knowC w h :=
  hK w h ((hh w).mpr ⟨h, hb⟩) hb (hN (i_have_a_belief_cannot_be_wrong hh) w hb)

/-- **Answer "yes".** Whoever believes that they have at least one belief makes "nothing can be
known for certain" false. -/
theorem answer_yes (hK : CertainKnowledge knowC cert) (hN : NoErrorNoDoubt cert h)
    (hh : SaysIHaveABelief h) (hn : DeniesToAll n knowC) (hb : D.bel w h) : ¬ D.holds w n :=
  the_rule hn (i_have_a_belief_known hK hN hh hb)

/-- **Answer "no".** Whoever believes "nothing can be known for certain" and says they have no
beliefs says something false. -/
theorem answer_no (hz : SaysIHaveNoBeliefs z) (hbn : D.bel w n) : ¬ D.holds w z :=
  no_beliefs_false hz hbn

/-- **The question, both answers at once.** Ask someone who believes "nothing can be known for
certain" whether they have at least one belief. If they believe that they do, the thesis is
false; and the answer "I have no beliefs" is false. -/
theorem the_question (hK : CertainKnowledge knowC cert) (hN : NoErrorNoDoubt cert h)
    (hh : SaysIHaveABelief h) (hz : SaysIHaveNoBeliefs z) (hn : DeniesToAll n knowC)
    (hbn : D.bel w n) : (D.bel w h → ¬ D.holds w n) ∧ ¬ D.holds w z :=
  ⟨answer_yes hK hN hh hn, answer_no hz hbn⟩

end Debate
