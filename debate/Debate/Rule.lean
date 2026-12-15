import Debate.Setting

/-!
# The one rule

Every result in this folder is an instance of one rule: **a sentence that denies a property to
everything is false as soon as anything has that property.** The debate moves differ only in what
is shown to have the property. Sometimes it is the skeptic's own sentence; sometimes it is the
sentence "I have at least one belief".

No premise is used in this file. Only logic is used.
-/

namespace Debate

universe u v

variable {D : Setting.{u, v}} {n m x z : D.Sent} {r : Property D} {w : D.Sit}

/-- **The one rule.** A sentence that denies a property to everything is false in any situation
where something has that property. -/
theorem the_rule (hn : DeniesToAll n r) (hx : r w x) : ¬ D.holds w n :=
  fun h => hn w h x hx

/-- **The rule turned on itself.** A sentence that denies a property to everything, and has that
property itself, is false. -/
theorem self_rule (hn : DeniesToAll n r) (h : r w n) : ¬ D.holds w n :=
  the_rule hn h

/-- **Offering a claim as having the property it denies.** If one sentence denies a property to
everything, and a second sentence says that the first has that property, the two sentences cannot
both be true. -/
theorem offering_rule (hn : DeniesToAll n r) (hm : ∀ w, D.holds w m → r w n) :
    CannotBothBeTrue n m :=
  fun w ⟨h1, h2⟩ => self_rule hn (hm w h2) h1

/-- **"Nothing is true" is false, in every situation.** -/
theorem nothing_is_true_false (hn : DeniesToAll n (fun w x => D.holds w x)) (w : D.Sit) :
    ¬ D.holds w n :=
  fun h => self_rule hn h h

/-- **"I believe nothing" is false whenever it is believed.** -/
theorem i_believe_nothing_false (hn : DeniesToAll n (fun w x => D.bel w x)) (hb : D.bel w n) :
    ¬ D.holds w n :=
  self_rule hn hb

/-- **"I have no beliefs" is false for anyone who believes anything at all.** -/
theorem no_beliefs_false (hz : SaysIHaveNoBeliefs z) (hb : D.bel w x) : ¬ D.holds w z :=
  fun h => (hz w).mp h x hb

/-- **Making an exception gives up the point.** If a sentence denies a property to everything
except itself, is true, and has that property, then something has the property, and the only
thing that has it is that sentence. -/
theorem exception_concedes (hn : DeniesToAllExcept n r) (ht : D.holds w n) (h : r w n) :
    (∃ x, r w x) ∧ ∀ x, r w x → x = n :=
  ⟨⟨n, h⟩, fun x hx => Classical.byContradiction fun hne => hn w ht x hne hx⟩

end Debate
