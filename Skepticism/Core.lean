/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Frame

/-!
# The core: "nothing can be known for certain", held as a belief

The root position is: *I believe that nothing can be known for certain* (knowledge being, by
the holder's own definition, true belief that is 100% certain). This file proves one theorem
about every thesis of that shape at once, and then applies it.

## Main results

* `master`: a thesis that (a) *includes itself* (if true, it rules out that it is itself known
  with certainty) and (b) *certifies itself* (if true, it is certain) is false wherever it is
  believed.
* `classification`, `no_fourth_bin`: every believed thesis exempts itself, or fails to certify
  itself, or is false. No thesis is self-including, self-certifying, believed and true.
* `believing_cannotKnow_false`: on **every** standard of certainty that counts necessary truths
  as certain, believing "nothing can be known for certain" makes it false.
  `retreat_sentence_inconsistent`: "Nothing can be known for certain, and that is my belief"
  is a contradiction.
* `knows_and`, `countsNecessaryCertain_and`: further conditions on knowledge (justification,
  basing) fold into the standard; the headline holds whenever necessary truths meet them.
* `believing_knowsNothing_false`: on the hallucination reading, believing "I know nothing for
  certain" makes it false.
* `not_knows_cannotKnow`, `not_knows_knowsNothing`: on every standard, nobody knows with
  certainty that nothing can be known with certainty.
* `cannotKnow_false_if_believable`, `cannotKnow_true_only_if_unbelievable`: "nothing can be known
  for certain" is false in every situation as soon as believing it is possible in one; it can be
  true of a person only if that person could not possibly believe it.
* `believing_noBeliefs_false`, `noBeliefs_not_believed`: "I have no beliefs" cannot be believed
  truly.
* `cogito_internal`, `cogito_infallible`: on both readings, whoever believes they have a belief
  knows it with certainty; so `cogito_refutes_internal`, `cogito_refutes_infallible`.
* `retreat_known`, `second_retreat_collapses`: on the hallucination reading, the retreat "it's
  just my belief" lands in the one place the skeptic's own standard certifies.
* `retreat_gives_cogito`, `retreat_refutes_infallible`: a sincere "that is my belief" plus one
  modus ponens yields "I have a belief", which on the infallibility reading is certain.
* `accepting_the_theorem`: accepting this result while keeping the thesis means believing both
  the thesis and its negation.
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-! ## The master theorem -/

/-- English: “A thesis includes itself if, when true, it rules out that it is itself known with
certainty.” -/
def SelfIncludingAt (C : Standard F) (T : Claim F) (w : F.Sit) : Prop :=
  T w → ¬ Knows C T w

/-- English: “A thesis certifies itself if, when true, it is certain.” -/
def SelfCertifyingAt (C : Standard F) (T : Claim F) (w : F.Sit) : Prop :=
  T w → C T w

/-- **Master theorem.** A thesis that includes itself and certifies itself is false wherever it
is believed. Holding it is incompatible with its being true. -/
theorem master {C : Standard F} {T : Claim F} {w : F.Sit}
    (hinc : SelfIncludingAt C T w) (hcert : SelfCertifyingAt C T w) (hb : Believes T w) :
    ¬ T w :=
  fun ht => hinc ht ⟨ht, hb, hcert ht⟩

/-- **Classification.** Every believed thesis is in at least one of three bins: it exempts
itself (bin 1), it does not certify itself (bin 2), or it is false (bin 3). -/
theorem classification (C : Standard F) (T : Claim F) (w : F.Sit) (hb : Believes T w) :
    ¬ SelfIncludingAt C T w ∨ ¬ SelfCertifyingAt C T w ∨ ¬ T w := by
  by_cases hinc : SelfIncludingAt C T w
  · by_cases hcert : SelfCertifyingAt C T w
    · exact Or.inr (Or.inr (master hinc hcert hb))
    · exact Or.inr (Or.inl hcert)
  · exact Or.inl hinc

/-- **No fourth bin.** No thesis includes itself, certifies itself, is believed, and is true. -/
theorem no_fourth_bin (C : Standard F) (T : Claim F) (w : F.Sit) :
    ¬ (SelfIncludingAt C T w ∧ SelfCertifyingAt C T w ∧ Believes T w ∧ T w) :=
  fun ⟨hinc, hcert, hb, ht⟩ => master hinc hcert hb ht

/-! ## "Nothing can be known for certain" -/

/-- "Nothing can be known for certain" includes itself, provided the situation one is in is
among those counted as possible. -/
theorem cannotKnow_selfIncluding (C : Standard F) (P : F.Sit → Prop) {w : F.Sit} (hw : P w) :
    SelfIncludingAt C (CannotKnow C P) w :=
  fun h hk => h w hw _ hk

/-- "Nothing can be known for certain" does not vary from situation to situation, so when it is
true it is necessary. -/
theorem cannotKnow_necessary_of_true {C : Standard F} {P : F.Sit → Prop} {w : F.Sit}
    (h : CannotKnow C P w) : Necessary (CannotKnow C P) :=
  fun _ => h

/-- On every standard that counts necessary truths as certain, "nothing can be known for
certain" certifies itself. -/
theorem cannotKnow_selfCertifying {C : Standard F} (hC : CountsNecessaryCertain C)
    (P : F.Sit → Prop) (w : F.Sit) : SelfCertifyingAt C (CannotKnow C P) w :=
  fun h => hC _ (cannotKnow_necessary_of_true h) w

/-- **Headline theorem.** On every standard of certainty that counts necessary truths as
certain, whoever believes "nothing can be known for certain" believes something false. -/
theorem believing_cannotKnow_false {C : Standard F} (hC : CountsNecessaryCertain C)
    {P : F.Sit → Prop} {w : F.Sit} (hw : P w) (hb : Believes (CannotKnow C P) w) :
    ¬ CannotKnow C P w :=
  master (cannotKnow_selfIncluding C P hw) (cannotKnow_selfCertifying hC P w) hb

/-- **The retreat sentence is a contradiction.** On every standard that counts necessary truths
as certain, "nothing can be known for certain, and that is my belief" cannot be true. -/
theorem retreat_sentence_inconsistent {C : Standard F} (hC : CountsNecessaryCertain C)
    {P : F.Sit → Prop} {w : F.Sit} (hw : P w) :
    ¬ (CannotKnow C P w ∧ Believes (CannotKnow C P) w) :=
  fun ⟨ht, hb⟩ => believing_cannotKnow_false hC hw hb ht

/-- The unrestricted form: all situations count as possible. -/
theorem believing_cannotKnowAnything_false {C : Standard F} (hC : CountsNecessaryCertain C)
    {w : F.Sit} (hb : Believes (CannotKnowAnything C) w) : ¬ CannotKnowAnything C w :=
  believing_cannotKnow_false hC trivial hb

/-- The headline theorem on the hallucination reading. -/
theorem believing_cannotKnow_false_internal {w : F.Sit}
    (hb : Believes (CannotKnowAnything (internalCert (F := F))) w) :
    ¬ CannotKnowAnything internalCert w :=
  believing_cannotKnowAnything_false internalCert_countsNecessary hb

/-- The headline theorem on the infallibility reading. -/
theorem believing_cannotKnow_false_infallible {w : F.Sit}
    (hb : Believes (CannotKnowAnything (infallibleCert (F := F))) w) :
    ¬ CannotKnowAnything infallibleCert w :=
  believing_cannotKnowAnything_false infallibleCert_countsNecessary hb

/-- In every situation where "nothing can be known for certain" is believed, it is false. -/
theorem cannotKnow_belief_implies_negation {C : Standard F} (hC : CountsNecessaryCertain C) :
    ∀ w, Believes (CannotKnowAnything C) w → ¬ CannotKnowAnything C w :=
  fun _ hb => believing_cannotKnowAnything_false hC hb

/-- **"Nothing can be known for certain" is false wherever believing it is merely possible.** If
in some situation counted as possible the person believes it, it is false in *every* situation,
including situations in which the person does not believe it. -/
theorem cannotKnow_false_if_believable {C : Standard F} (hC : CountsNecessaryCertain C)
    {P : F.Sit → Prop} (h : ∃ u, P u ∧ Believes (CannotKnow C P) u) (w : F.Sit) :
    ¬ CannotKnow C P w := by
  obtain ⟨u, hu, hb⟩ := h
  exact fun hw => believing_cannotKnow_false hC hu hb hw

/-- **"Nothing can be known for certain" can be true of a person only if that person could not
possibly believe it.** If it is true, there is no situation counted as possible in which the
person believes it. -/
theorem cannotKnow_true_only_if_unbelievable {C : Standard F} (hC : CountsNecessaryCertain C)
    {P : F.Sit → Prop} {w : F.Sit} (ht : CannotKnow C P w) :
    ∀ u, P u → ¬ Believes (CannotKnow C P) u :=
  fun u hu hb => cannotKnow_false_if_believable hC ⟨u, hu, hb⟩ w ht

/-! ## Knowledge with further conditions

The definition `Knows` makes certain true belief *sufficient* for knowledge, as the skeptic's
"knowing = being 100% certain" does. A defender who adds a further condition (justification,
proper basing, reliability) can fold it into the standard: knowing with standard `C` and further
condition `X` is knowing with the standard "certain and `X`" (`knows_and`). The headline theorem
then holds whenever necessary truths meet `X` (`countsNecessaryCertain_and`). -/

/-- Knowing with a standard and a further condition is knowing with the combined standard. -/
theorem knows_and (C X : Standard F) (φ : Claim F) (w : F.Sit) :
    Knows (fun ψ v => C ψ v ∧ X ψ v) φ w ↔ Knows C φ w ∧ X φ w :=
  ⟨fun ⟨ht, hb, hc, hx⟩ => ⟨⟨ht, hb, hc⟩, hx⟩, fun ⟨⟨ht, hb, hc⟩, hx⟩ => ⟨ht, hb, hc, hx⟩⟩

/-- If necessary truths are certain and meet the further condition, the combined standard counts
necessary truths as certain, so the headline theorem applies to it. -/
theorem countsNecessaryCertain_and {C X : Standard F} (hC : CountsNecessaryCertain C)
    (hX : ∀ φ, Necessary φ → ∀ w, X φ w) :
    CountsNecessaryCertain (fun ψ v => C ψ v ∧ X ψ v) :=
  fun φ hφ w => ⟨hC φ hφ w, hX φ hφ w⟩

/-! ## "I know nothing for certain" (first person, here and now) -/

/-- "I know nothing for certain" includes itself, on every standard. -/
theorem knowsNothing_selfIncluding (C : Standard F) (w : F.Sit) :
    SelfIncludingAt C (KnowsNothing C) w :=
  fun h hk => h _ hk

/-- On the hallucination reading, "I know nothing for certain" is a claim about one's own
mind. -/
theorem knowsNothing_internal : Internal (KnowsNothing (internalCert (F := F))) := by
  intro w v h
  constructor
  · intro hn φ hk
    exact hn φ ((knows_internalCert_internal φ w v h).mpr hk)
  · intro hn φ hk
    exact hn φ ((knows_internalCert_internal φ w v h).mp hk)

/-- On the hallucination reading, every claim about one's own mind certifies itself. -/
theorem internal_selfCertifying {ψ : Claim F} (hψ : Internal ψ) (w : F.Sit) :
    SelfCertifyingAt internalCert ψ w :=
  fun ht => internal_certain hψ ht

/-- **On the hallucination reading, whoever believes "I know nothing for certain" believes
something false.** -/
theorem believing_knowsNothing_false {w : F.Sit}
    (hb : Believes (KnowsNothing (internalCert (F := F))) w) :
    ¬ KnowsNothing internalCert w :=
  master (knowsNothing_selfIncluding _ w) (internal_selfCertifying knowsNothing_internal w) hb

/-- On the hallucination reading, "I know nothing for certain, and that is my belief" cannot be
true. -/
theorem retreat_sentence_inconsistent_firstPerson {w : F.Sit} :
    ¬ (KnowsNothing (internalCert (F := F)) w ∧ Believes (KnowsNothing internalCert) w) :=
  fun ⟨ht, hb⟩ => believing_knowsNothing_false hb ht

/-! ## Negative dogmatism: claiming to know that nothing can be known -/

/-- On every standard, nobody knows with certainty that they know nothing with certainty. -/
theorem not_knows_knowsNothing (C : Standard F) (w : F.Sit) :
    ¬ Knows C (KnowsNothing C) w :=
  fun hk => hk.1 _ hk

/-- On every standard, nobody knows with certainty that nothing can be known with certainty. -/
theorem not_knows_cannotKnow (C : Standard F) (P : F.Sit → Prop) {w : F.Sit} (hw : P w) :
    ¬ Knows C (CannotKnow C P) w :=
  fun hk => hk.1 w hw _ hk

/-! ## The cogito: believing that one has a belief -/

/-- Believing that one has a belief makes it true: the belief itself is one. -/
theorem hasBelief_of_believes {w : F.Sit} (h : Believes HasBelief w) : HasBelief w :=
  ⟨_, h⟩

/-- On the infallibility reading, "I have a belief" is certain: no one can believe it falsely. -/
theorem hasBelief_infallible (w : F.Sit) : infallibleCert (HasBelief (F := F)) w :=
  fun _ h => hasBelief_of_believes h

/-- **Cogito, hallucination reading.** Whoever believes they have a belief knows it with
certainty. -/
theorem cogito_internal {w : F.Sit} (h : Believes HasBelief w) :
    Knows internalCert (HasBelief (F := F)) w :=
  ⟨hasBelief_of_believes h, h, internal_certain hasBelief_internal (hasBelief_of_believes h)⟩

/-- **Cogito, infallibility reading.** Whoever believes they have a belief knows it with
certainty. -/
theorem cogito_infallible {w : F.Sit} (h : Believes HasBelief w) :
    Knows infallibleCert (HasBelief (F := F)) w :=
  ⟨hasBelief_of_believes h, h, hasBelief_infallible w⟩

/-- On the hallucination reading, whoever believes they have a belief does not know nothing. -/
theorem cogito_refutes_internal {w : F.Sit} (h : Believes HasBelief w) :
    ¬ KnowsNothing (internalCert (F := F)) w :=
  fun hn => hn _ (cogito_internal h)

/-- On the infallibility reading, whoever believes they have a belief does not know nothing. -/
theorem cogito_refutes_infallible {w : F.Sit} (h : Believes HasBelief w) :
    ¬ KnowsNothing (infallibleCert (F := F)) w :=
  fun hn => hn _ (cogito_infallible h)

/-- "Nothing can be known" implies "I know nothing", for a situation in range. -/
theorem knowsNothing_of_cannotKnow {C : Standard F} {P : F.Sit → Prop} {w : F.Sit} (hw : P w)
    (h : CannotKnow C P w) : KnowsNothing C w :=
  fun φ => h w hw φ

/-- On the infallibility reading, whoever believes they have a belief refutes "nothing can be
known for certain", whatever else they believe. -/
theorem cogito_refutes_cannotKnow_infallible {P : F.Sit → Prop} {w : F.Sit} (hw : P w)
    (h : Believes HasBelief w) : ¬ CannotKnow (infallibleCert (F := F)) P w :=
  fun hn => cogito_refutes_infallible h (knowsNothing_of_cannotKnow hw hn)

/-- English: “A person's beliefs are closed under modus ponens if, whenever they believe 'if p
then q' and believe p, they believe q.” -/
def ClosedUnderMP (w : F.Sit) : Prop :=
  ∀ φ ψ : Claim F, Believes (fun v => φ v → ψ v) w → Believes φ w → Believes ψ w

/-- **From "that is my belief" to "I have a belief".** The step is one modus ponens, from the
necessary truth "if I believe T, I have a belief". -/
theorem retreat_gives_cogito {T : Claim F} {w : F.Sit} (hmp : ClosedUnderMP w)
    (hcond : Believes (fun v => Believes T v → HasBelief v) w)
    (hBT : Believes (Believes T) w) : Believes HasBelief w :=
  hmp _ _ hcond hBT

/-- The conditional used in `retreat_gives_cogito` is a necessary truth. -/
theorem retreat_conditional_necessary (T : Claim F) :
    Necessary (fun v => Believes T v → HasBelief (F := F) v) :=
  fun _ h => ⟨T, h⟩

/-- **The sincere retreat refutes the thesis on the infallibility reading too.** Whoever says
"T is my belief" and believes it, and draws the one inference above, knows something with
certainty, whatever T says. -/
theorem retreat_refutes_infallible {T : Claim F} {w : F.Sit} (hmp : ClosedUnderMP w)
    (hcond : Believes (fun v => Believes T v → HasBelief v) w)
    (hBT : Believes (Believes T) w) : ¬ KnowsNothing (infallibleCert (F := F)) w :=
  cogito_refutes_infallible (retreat_gives_cogito hmp hcond hBT)

/-! ## "I have no beliefs" -/

/-- English: “The person has no beliefs: there is no claim the person believes.” -/
def NoBeliefs : Claim F := fun w => ¬ HasBelief w

/-- **Believing "I have no beliefs" makes it false.** Whoever believes it has a belief, namely
that one. -/
theorem believing_noBeliefs_false {w : F.Sit} (h : Believes NoBeliefs w) : ¬ NoBeliefs w :=
  fun hn => hn ⟨_, h⟩

/-- So whoever truly has no beliefs does not believe that they have none. -/
theorem noBeliefs_not_believed {w : F.Sit} (h : NoBeliefs w) : ¬ Believes NoBeliefs w :=
  fun hb => believing_noBeliefs_false hb h

/-! ## Where the retreat lands -/

/-- **The retreat lands in certainty.** On the hallucination reading, a true claim about one's
own mind that one believes is known with certainty. -/
theorem internal_true_believed_known {ψ : Claim F} (hψ : Internal ψ) {w : F.Sit}
    (ht : ψ w) (hb : Believes ψ w) : Knows internalCert ψ w :=
  ⟨ht, hb, internal_certain hψ ht⟩

/-- On the hallucination reading, whoever believes p and believes that they believe p knows
with certainty that they believe p. -/
theorem retreat_known {φ : Claim F} {w : F.Sit} (h₁ : Believes φ w)
    (h₂ : Believes (Believes φ) w) : Knows internalCert (Believes φ) w :=
  internal_true_believed_known (believes_internal φ) h₁ h₂

/-- On the hallucination reading, whoever believes a thesis and believes that it is their belief
knows something with certainty, whatever the thesis says. -/
theorem retreat_refutes {T : Claim F} {w : F.Sit} (h₁ : Believes T w)
    (h₂ : Believes (Believes T) w) : ¬ KnowsNothing (internalCert (F := F)) w :=
  fun hn => hn _ (retreat_known h₁ h₂)

/-- **The second retreat collapses.** On the hallucination reading, whoever believes that they
believe p but is not certain that they believe p does not believe p. -/
theorem second_retreat_collapses {φ : Claim F} {w : F.Sit}
    (h₂ : Believes (Believes φ) w) (hnk : ¬ Knows internalCert (Believes φ) w) :
    ¬ Believes φ w :=
  fun h₁ => hnk (retreat_known h₁ h₂)

/-! ## Accepting the conclusion -/

/-- The content of the headline theorem is a necessary truth. -/
theorem headline_necessary {C : Standard F} (hC : CountsNecessaryCertain C) :
    Necessary (fun v => Believes (CannotKnowAnything C) v → ¬ CannotKnowAnything C v) :=
  cannotKnow_belief_implies_negation hC

/-- On every standard that counts necessary truths as certain, whoever believes the content of
the headline theorem knows it with certainty. -/
theorem headline_known {C : Standard F} (hC : CountsNecessaryCertain C) {w : F.Sit}
    (hb : Believes (fun v => Believes (CannotKnowAnything C) v → ¬ CannotKnowAnything C v) w) :
    Knows C (fun v => Believes (CannotKnowAnything C) v → ¬ CannotKnowAnything C v) w :=
  ⟨headline_necessary hC w, hb, hC _ (headline_necessary hC) w⟩

/-- **Accepting the theorem while keeping the thesis.** Whoever believes a thesis, believes that
they believe it, believes that believing it makes it false, and draws inferences by modus
ponens, believes the thesis's negation as well as the thesis. -/
theorem accepting_the_theorem {T : Claim F} {w : F.Sit} (hmp : ClosedUnderMP w)
    (hT : Believes T w) (hBT : Believes (Believes T) w)
    (hthm : Believes (fun v => Believes T v → ¬ T v) w) :
    Believes T w ∧ Believes (fun v => ¬ T v) w :=
  ⟨hT, hmp _ _ hthm hBT⟩

/-- Such a person holds at least one false belief: they believe both "T" and "not T", and one of
the two is false. -/
theorem accepting_the_theorem_false_belief {T : Claim F} {w : F.Sit} (hmp : ClosedUnderMP w)
    (hT : Believes T w) (hBT : Believes (Believes T) w)
    (hthm : Believes (fun v => Believes T v → ¬ T v) w) :
    ∃ φ : Claim F, Believes φ w ∧ ¬ φ w := by
  by_cases ht : T w
  · exact ⟨fun v => ¬ T v, (accepting_the_theorem hmp hT hBT hthm).2, fun h => h ht⟩
  · exact ⟨T, hT, ht⟩

end Skepticism
