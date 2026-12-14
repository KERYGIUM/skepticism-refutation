# "Nothing can be known for certain, and that's just my belief": a plain-language summary

*A summary of the machine-checked results in `Skepticism/`. The name of the theorem behind each
claim is given in brackets. Every English sentence that the Lean files attach to a definition
appears here word for word; `scripts/check-english.sh` verifies this. Nothing in this summary is
claimed beyond what the named theorem states.*

The short version, as numbered headlines, is at the top of the [README](../README.md#headlines-in-plain-english).
The results arranged as a ladder, from no conditions upward, with a test for new sentences, are in
[`building-blocks.md`](building-blocks.md).

## 1. The position examined

The position: a person believes, without claiming to know, that nothing can be known for certain.
By their own definition, to know something is to be 100% certain of something true. They grant
that we could be hallucinating, without believing that we are. They keep believing things about
the world, such as "determinism is true" or "you are wrong". And they say the situation is the
same for everyone. (`docs/research.md` explains why this is the right description and where it
comes from.)

## 2. The words, defined

Each line is the definition the theorems use, in plain words. The Lean name is in brackets.

**The setting.**

- A frame consists of the possible situations, the mental states a person can be in, the mental state the person is in at each situation, and what each mental state believes. [`Frame`]
- A claim is identified with the situations in which it is true. [`Claim`]
- The person believes a claim in a situation if the mental state the person is in there includes believing it. [`Believes`]
- The person has a belief: there is at least one claim the person believes. [`HasBelief`]
- The person has no beliefs: there is no claim the person believes. [`NoBeliefs`]
- The person suspends judgement on everything: for every claim, the person believes neither the claim nor its negation. [`SuspendsAll`]
- A claim is self-falsifying if the claim is false in every situation in which the person believes the claim. [`SelfFalsifying`]
- A claim is all-or-nothing if the claim has the same truth value in every situation. [`AllOrNothing`]
- A claim is necessary if it is true in every possible situation. [`Necessary`]
- An argument is valid if no possible situation makes all of its premises true and its conclusion false. [`Valid`]

**Certainty and knowledge.**

- A standard of certainty says, for each claim and situation, whether the claim is certain for the person in that situation. [`Standard`]
- A person knows a claim with certainty if the claim is true, the person believes it, and it is certain for them. [`Knows`]
- A standard of certainty counts necessary truths as certain if every necessary claim is certain in every situation. [`CountsNecessaryCertain`]

**Readings of "certain".** The results are proved for every standard at once wherever possible.
These are the readings a person might mean:

- Two situations are indistinguishable from the inside if the person is in exactly the same mental state in both. [`SameMind`]
- On the hallucination reading, a claim is certain for a person if no situation indistinguishable from the inside makes it false. [`internalCert`]
- On the infallibility reading, a claim is certain for a person if there is no possible situation in which they believe it and it is false. [`infallibleCert`]
- On the probability reading, a claim is certain for a person if their credence in it is the top value. [`probCert`]
- A credence function is normalized if in every mental state the claim that is true in every situation gets the top value. [`Normalized`]
- A credence function gives the impossible claim the bottom value if in every mental state the claim that is false in every situation gets that value. [`BottomImpossible`]
- Relative to an indistinguishability relation, a claim is certain if every situation indistinguishable from the actual one makes it true. [`relCert`]
- A relation preserves beliefs if any two situations it relates agree on what the person believes. [`BeliefPreserving`]
- On a hyperbolic standard, no claim is certain, not even a necessary one. [`hyperbolicCert`]
- On the fallibilist standard, every claim is certain enough: knowledge is simply true belief. [`fallibleCert`]

**Hallucination and one's own mind.**

- A person could be hallucinating about a claim if some situation indistinguishable from the inside makes the claim false. [`Touched`]
- A claim is about the person's own mind if every two situations indistinguishable from the inside agree on it. [`Internal`]

**The theses.**

- Nothing can be known for certain: in no possible situation does the person know any claim with certainty. [`CannotKnow`, `CannotKnowAnything`]
- I know nothing for certain: here and now the person knows no claim with certainty. [`KnowsNothing`]
- Nothing one could be hallucinating about is known: the person knows with certainty no claim they could be hallucinating about. [`KnowsNothingTouched`]

**Softer ways of speaking (hedges) about a claim X.** "I believe X" is [`Believes`] and "I am
unsure whether X" is [`Suspends`]; the others are:

- 'It appears to me that X': the mental state the person is in presents X as being so. [`AppearsTo`]
- 'For all I can tell, X might be true': some situation indistinguishable from the inside makes X true. [`MightBe`]
- 'Given my evidence, X is doubtful': the person's credence in X, which is fixed by their mental state, is low. [`DoubtfulGivenEvidence`]

**Two properties a thesis can have.**

- A thesis includes itself if, when true, it rules out that it is itself known with certainty. [`SelfIncludingAt`]
- A thesis certifies itself if, when true, it is certain. [`SelfCertifyingAt`]

**Other terms used below.**

- A person's beliefs are closed under modus ponens if, whenever they believe 'if p then q' and believe p, they believe q. [`ClosedUnderMP`]
- A person suspends judgement on a claim if they believe neither the claim nor its negation. [`Suspends`]
- A claim is left open by the person's mind if some situation indistinguishable from the inside makes it true and some makes it false. [`Open`]
- A person takes the Pyrrhonian stance if they suspend judgement on every claim their mind leaves open. [`PyrrhonianAt`]
- A thesis undermines a status if, wherever it is true, no belief has that status. [`Undermines`]
- A person follows the norm of a status if every belief they hold has that status. [`FollowsNorm`]
- In LP, a claim is accepted if its value is true only or both. [`LP.Accepted`]

## 3. The main result

**One rule covers every thesis of this kind.** A thesis that includes itself and certifies itself
is false wherever it is believed [`master`]. Every believed thesis therefore exempts itself, or
fails to certify itself, or is false [`classification`]. No thesis includes itself, certifies
itself, is believed and is true [`no_fourth_bin`].

**Applied to "nothing can be known for certain".**

1. The thesis includes itself [`cannotKnow_selfIncluding`].
2. It is the same in every situation, so if it is true, it is necessary [`cannotKnow_necessary_of_true`].
3. So, on every standard that counts necessary truths as certain, it certifies itself [`cannotKnow_selfCertifying`].
4. **Therefore: on every standard of certainty that counts necessary truths as certain, whoever
   believes "nothing can be known for certain" believes something false**
   [`believing_cannotKnow_false`].
5. **The retreat sentence "Nothing can be known for certain, and that is my belief" can never be
   true** [`retreat_sentence_inconsistent`].
6. **It is enough that believing it is possible.** If the person could believe the thesis in even
   one situation, the thesis is false in every situation, including those where they do not
   believe it [`cannotKnow_false_if_believable`]. So the thesis can be true of a person only if
   that person could not possibly believe it [`cannotKnow_true_only_if_unbelievable`].

The theorem holds on the hallucination reading [`believing_cannotKnow_false_internal`], on the
infallibility reading [`believing_cannotKnow_false_infallible`], on the probability reading with
normalized credences [`believing_cannotKnow_false_prob`], and on every indistinguishability
relation [`believing_cannotKnow_false_rel`]. Put the other way round: wherever someone believes
the thesis, the thesis is false [`cannotKnow_belief_implies_negation`].

**If knowledge needs more than certain true belief.** The results above take "knowing" to be
being 100% certain of something true, as the position itself does. If someone adds a further
condition, such as justification, the condition can be folded into the standard
[`knows_and`]. The main result still holds whenever necessary truths meet that condition
[`countsNecessaryCertain_and`].

**Claiming to know it.** On every standard, nobody knows with certainty that nothing can be known
with certainty [`not_knows_cannotKnow`], or that they themselves know nothing with certainty
[`not_knows_knowsNothing`]. This is why the position retreats to "belief". The main result shows
that the retreat does not help.

**The first-person form, "I know nothing for certain".** On the hallucination reading, whoever
believes it believes something false [`believing_knowsNothing_false`], and "I know nothing for
certain, and that is my belief" can never be true [`retreat_sentence_inconsistent_firstPerson`].
Here the reason is different: on that reading, whether one knows something is a fact about one's
own mind [`knowsNothing_internal`], and a true claim about one's own mind is certain
[`internal_certain`].

## 4. The retreat itself

**Softer ways of speaking.** Whatever a claim X is about, each of "I believe X", "I am unsure
whether X", "it appears to me that X", "for all I can tell, X might be true" and "given my evidence,
X is doubtful" is a claim about the speaker's own mind; nothing is assumed about X
[`hedges_internal_for_every_claim`]. On the hallucination reading, each, held and true, is known
for certain [`unsure_known`, `appears_known`, `mightBe_known`, `doubtful_known`, `retreat_known`].
The certainty comes from the hedge, not from X: someone who could be hallucinating about whether
tigers are orange still knows for certain that it appears to him that they are, that he is unsure
whether they are, that for all he can tell they might be, and that given his evidence it is
doubtful [`tiger_contrast`]. A hedge is harmless on its own; it is a problem only for "nothing can
be known for certain", which it makes false when held truly [`true_belief_about_self_refutes`,
`unsure_refutes`, `appears_refutes`, `mightBe_refutes`, `doubtful_refutes`]. "I doubt X" is
covered when it means "I am unsure whether X" or "given my evidence, X is doubtful"; read as "X is
objectively unlikely", it is a claim about the world [`Suspends`, `DoubtfulGivenEvidence`].

**What it takes for "I know nothing for certain" to be true of a person.** On the hallucination
reading, it is true of a person exactly when every single thing they believe is something they
could be hallucinating about [`knowsNothing_iff_all_touched`]; for "nothing can be known for
certain", the same must hold in every situation counted as possible [`cannotKnow_iff_all_touched`].
So such a person holds no true belief about their own mind and no necessary truth
[`knowsNothing_no_true_inner_belief`, `knowsNothing_no_necessary_belief`]. They can still believe
things about the world: someone who believes "there is a chair here" and nothing else is such a
person [`worldOnly_knowsNothing`].

**"It's just my belief" is a claim about one's own mind, and those are the claims the person's own
standard certifies.** On the hallucination reading, whoever believes a true claim about their
own mind knows it with certainty [`internal_true_believed_known`]. So whoever believes p and
believes that they believe p knows with certainty that they believe p [`retreat_known`], and
therefore does not know nothing [`retreat_refutes`].

**Retreating a second time collapses.** On the hallucination reading, whoever believes that they
believe p, but is not certain that they believe p, does not believe p
[`second_retreat_collapses`]. So the statements "I believe it", "I believe that I believe it" and
"I am not certain that I believe it" cannot all be true together.

**"I have a belief".** On both readings, whoever believes that they have a belief knows it with
certainty [`cogito_internal`, `cogito_infallible`], so "I know nothing for certain" is false of
them [`cogito_refutes_internal`, `cogito_refutes_infallible`]. On the infallibility reading this
also refutes "nothing can be known for certain" [`cogito_refutes_cannotKnow_infallible`]. Going from
"that is my belief" to "I have a belief" takes one modus ponens from a necessary truth
[`retreat_gives_cogito`, `retreat_conditional_necessary`]. So a sincere retreat, with that one
inference, refutes "I know nothing for certain" on the infallibility reading too
[`retreat_refutes_infallible`].

**Two ways to read the retreat, and what each costs.**

- *Changing what is claimed:* "I'm not claiming the world is so; I'm reporting my belief." If one
  could be hallucinating about p, then "I believe p" is compatible with "not p"
  [`report_excludes_nothing`] and does not imply p [`report_does_not_entail`]. A report "I
  believe you are wrong" then does not conflict with "you are right".
- *Changing only the attitude:* "I still claim it, I just don't claim to know it." If no possible
  situation makes a set of claims all true, then whoever believes all of them believes something
  false, whatever attitude they call it [`attitude_independent`]. Weakening "know" to "believe"
  removes only the contradiction in claiming to know, and the main result shows that for
  "nothing can be known for certain" the belief is false anyway [`believing_cannotKnow_false`].

**Accepting the result and keeping the thesis.** The content of the main theorem is a necessary
truth [`headline_necessary`], so whoever believes it knows it with certainty
[`headline_known`]. Whoever believes the thesis, believes that it is their belief, believes the
theorem's conclusion, and reasons by modus ponens, believes both the thesis and its negation
[`accepting_the_theorem`], so they hold at least one false belief
[`accepting_the_theorem_false_belief`].

## 5. Where the result stops (proved)

Every version of the position that survives is listed here, with the counterexample that shows it
survives and the theorem that states what it costs.

**A standard on which not even necessary truths are certain.** Then a person can believe
"nothing can be known for certain" and be right [`hyperbolic_escape`, `hyperbolic_not_countsNecessary`].
The costs. First, the hallucination premise cannot be the reason for such doubt: it never reaches
a necessary truth [`not_touched_of_necessary`], a true claim about one's own mind
[`not_touched_of_internal`], or the thesis itself if it is true
[`cannotKnow_not_touched_of_true`]. Second, the thesis becomes true of every person in every
situation, whatever they believe and whatever the world is like [`hyperbolic_thesis_true`], so it
rules out no way things could be [`hyperbolic_rules_out_nothing`]. Third, it gives the same verdict,
"knows nothing", to a person who believes only what cannot possibly be false and to a person who
believes something that cannot possibly be true [`hyperbolic_ignores_error`]. On that standard,
the thesis no longer tells apart someone who is right from someone who is wrong.

**"I know nothing for certain" on the infallibility reading.** A person can believe it and be
right [`infallible_escape`]. In the example the person does not believe they have a belief
[`infallible_no_cogito`]; whoever does believe it refutes the thesis
[`cogito_refutes_infallible`].

**"I know nothing for certain" when "indistinguishable" is not "exactly the same mental state".**
With equivalence relations that preserve beliefs the thesis is false when believed
[`equivalence_refutes`]. With a relation that is not transitive, a person can believe it and be
right [`nonEquivalence_escape`, `threeRel_not_transitive`]; if the relation may change beliefs,
likewise [`nonPreserving_escape`, `totalRel_not_beliefPreserving`]. In every case, whoever
believes they have a belief refutes it [`cogito_refutes_relational`], and the example's person does
not [`three_no_cogito`].

**Retreating a second time on the infallibility reading.** Believing p and believing "I believe
p" does not make one certain that one believes p [`infallible_report_not_known`].

**The restricted thesis: "Nothing one could be hallucinating about is known".** On both readings
it is true in every situation, by definition [`restricted_thesis_true_internal`,
`restricted_thesis_true_infallible`]. It exempts itself, and whoever believes it knows it with
certainty [`restricted_thesis_known`]. A person can hold it consistently while believing that
determinism is true, granting that they could be hallucinating about determinism, and believing
they have beliefs [`restricted_position_consistent`]. Nothing from the person's own premises
refutes it. What it costs:

- Nothing one could be hallucinating about is known with certainty, on either reading
  [`touched_not_known_internal`, `touched_not_known_infallible`].
- From true premises about one's own mind, no valid argument reaches a claim one could be
  hallucinating about [`barrier`]. Every valid argument for such a claim has a premise one could
  be hallucinating about [`uncertainty_inherits`]. Every argument has such a premise, or is
  invalid, or has a conclusion one could not be hallucinating about [`classification_arguments`].
- These hold for every person in every frame, the skeptic's opponent included: "it is the same
  for everyone" is true of the restricted thesis, and it gives neither side an advantage
  [`restricted_thesis_true_internal`, `uncertainty_inherits`].
- Without the premise that knowledge requires certainty, the restricted thesis is compatible with
  knowing the very claim it calls uncertain [`restricted_compatible_with_fallible_knowledge`].

**Probability without certainty.** With normalized credences something is always certain
[`lewis_weak`]. But a credence function can give the top value only to necessary claims
[`count_certain_iff`, `lewis_strong_fails`], with "the actual situation is this one" at one half
[`count_half`]. So the restricted thesis survives in probabilistic form. The unrestricted thesis
does not: a coherent credence in "nothing can be known for certain" is the top or the bottom
value, never in between [`thesis_credence_extreme`, `constant_credence_extreme`].

## 6. The Pyrrhonian route (proved)

A Pyrrhonist suspends judgement on everything his mind leaves open, including the thesis.

- Claims about one's own mind are never left open [`internal_not_open`], so a Pyrrhonist may
  believe reports of how things appear. A true claim one could be hallucinating about is left open
  [`open_of_touched`].
- A Pyrrhonist who believes how things appear is consistent [`urbane_pyrrhonian`], knows with
  certainty how things appear [`urbane_knows_appearance`], so does not know nothing
  [`urbane_not_knowsNothing`], suspends on how the world is [`urbane_suspends_world`], and
  suspends on the thesis [`urbane_suspends_thesis`].
- A Pyrrhonist with no beliefs at all is consistent [`rustic_pyrrhonian`]; for him the thesis is
  true [`rustic_cannotKnow`] and he does not believe it [`rustic_suspends_thesis`]. He cannot
  even believe that he has no beliefs: believing "I have no beliefs" makes it false
  [`believing_noBeliefs_false`, `noBeliefs_not_believed`, `rustic_noBeliefs`].
- **The cost:** the Pyrrhonian stance forbids believing any claim one's mind leaves open
  [`pyrrhonist_no_open_belief`].
- **The mixed stance is a contradiction:** suspending on everything one's mind leaves open while
  believing a claim it leaves open is impossible [`mixed_stance_inconsistent`,
  `mixed_stance_inconsistent'`].

## 7. "Determinism undermines reasoning" and similar arguments (proved)

If a thesis undermines a status (for example "held because of good reasons"), then a belief in
it that has the status is a belief in a falsehood [`undermining_self_defeat`]. Whoever believes
only what has the status, and believes such a thesis, believes something false
[`norm_self_defeat`]. "I know nothing for certain" undermines knowledge
[`knowsNothing_undermines_knowledge`], so claiming to know it is impossible
[`not_knows_knowsNothing'`], and whoever believes only what they know with certainty cannot
believe it at all [`knowledge_norm_excludes_thesis`]. **The limit:** without the premise that the
thesis undermines the status, nothing follows [`undermining_needs_bridge`]. For determinism,
that premise is exactly what compatibilists deny.

## 8. Accepting the contradiction (proved)

In the Logic of Paradox (LP), a claim and its negation can both be accepted
[`lp_denial_compatible`]. Classically they cannot [`classical_denial_excludes`]. In LP, accepting
a claim's negation rules the claim out exactly when the claim's value is not "both"
[`lp_exclusion_iff`]. So whoever escapes by accepting contradictions can no longer use "you are
wrong" to rule out "you are right".

## 9. Checks

- No hypothesis set is contradictory: `Skepticism/Models.lean` gives, for each main theorem, a
  concrete case in which all of its hypotheses hold together; for theorems that state a
  contradiction, it shows each part is possible on its own [for example
  `master_hypotheses_consistent`, `headline_hypotheses_consistent_internal`,
  `retreat_sentence_halves_consistent`, `mixed_stance_parts_consistent`].
- No `sorry` and no axiom of the project's own: the build checks every theorem against Lean's
  three standard axioms (`Skepticism/Axioms.lean`), and `docs/axiom-audit.txt` lists what each
  one uses. The central theorems use none of them: `master`, `believing_cannotKnow_false`,
  `retreat_sentence_inconsistent`, `cannotKnow_false_if_believable`,
  `believing_knowsNothing_false`, `retreat_known`, `second_retreat_collapses`, `cogito_internal`,
  `cogito_infallible`, `believing_noBeliefs_false`, `true_belief_about_self_refutes` and the
  hedge theorems `unsure_known`, `appears_known`, `mightBe_known`, `doubtful_known`. Others use
  classical logic, or the principle that claims true in the same situations are the same claim;
  the audit lists exactly which [`docs/axiom-audit.txt`].
