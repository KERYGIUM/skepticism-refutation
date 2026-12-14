# "Nothing can be known for certain — that's just my belief": a machine-checked analysis

## Abstract

The position studied: a person believes, without claiming to know it, that nothing can be known
for certain, where knowing is being 100% certain of something true. They grant that we could be
hallucinating. They keep believing claims about the world, and they say the situation is the same
for everyone. Section 1 of [`docs/research.md`](docs/research.md) identifies this as mitigated
Academic skepticism (Metrodorus, Philo), plus Unger's premise that knowledge requires certainty
and Descartes' possibility of hallucination as its ground.

The main theorem is about *every* thesis at once. A thesis that rules out its own being known
with certainty, and that is certain whenever it is true, is false wherever it is believed
(`master`). "Nothing can be known for certain" is such a thesis on every standard of certainty
that counts necessary truths as certain (`cannotKnow_selfIncluding`, `cannotKnow_selfCertifying`).
That includes the hallucination reading, the infallibility reading, and credence 1 with coherent
credences. Hence:

> **Whoever believes "nothing can be known for certain" believes something false**
> (`believing_cannotKnow_false`), and **"Nothing can be known for certain, and that is my belief"
> can never be true** (`retreat_sentence_inconsistent`).

The retreat to belief is exactly what the theorem is about, so it does not escape it. Every
version examined here that does survive is located by a counterexample, and what it costs is
proved. All proofs are machine-checked in Lean 4, with no `sorry` and no axioms beyond Lean's
standard three. The master theorem and the headline results use none of them
(`docs/axiom-audit.txt`).

One premise deserves stating up front: the results take the skeptic's definition that being 100%
certain of a truth *is* knowing it (`Knows`). Adding further conditions to knowledge is a branch,
and it is mapped below (`knows_and`, `countsNecessaryCertain_and`).

Plain-language summary: [`docs/summary.md`](docs/summary.md). Every definition next to its English
sentence, and every main theorem next to its English statement:
[`docs/translation-table.md`](docs/translation-table.md). Literature and sources:
[`docs/research.md`](docs/research.md).

**Start here:** [`docs/building-blocks.md`](docs/building-blocks.md) sets out the results as a
ladder. The bottom rung needs no conditions; each higher rung adds one condition and proves more;
and a three-question test decides most new sentences of this kind.

## Headlines in plain English

Two labels are used below. **N** is the claim "Nothing can be known for certain." **M** is the
claim "I believe N": the retreat "it's just my belief". "Knowing for certain" means what people
who hold N mean by it: believing something true with no possibility of being wrong. The
theorem behind each headline is named in brackets; open questions not yet proved are listed in
[`docs/open-items.md`](docs/open-items.md).

### N and the retreat to belief

1. **Whoever believes N believes something false.** N says that in *no possible* situation is
   anything known for certain, so it does not change from one situation to another
   [`cannotKnow_necessary_of_true`]. If it were true, it would be true no matter what, so its
   holder could not be wrong about it. Then whoever believes it would know it for certain, which
   is exactly what N says cannot happen [`believing_cannotKnow_false`].
2. **N can be true of a person only if that person could not possibly believe it.** If believing
   N is possible for the person in even one situation, N is false in every situation, including
   those in which they do not believe it [`cannotKnow_false_if_believable`,
   `cannotKnow_true_only_if_unbelievable`].
3. **"N, and that's just my belief" can never be true.** Calling N a belief instead of knowledge
   changes nothing: the trouble is not a claim to know, but that a true belief in N would
   automatically be certain knowledge. This holds whether "certain" means "no hallucination could
   make it false", "I could not be wrong about it" or "100% probability"
   [`retreat_sentence_inconsistent`, `believing_cannotKnow_false_internal`,
   `believing_cannotKnow_false_infallible`, `believing_cannotKnow_false_prob`].
4. **Nobody can know N for certain** [`not_knows_cannotKnow`].
5. **Said sincerely, M is itself something known for certain**, when "certain" means "no
   hallucination could make it false". Hallucination opens a gap between the mind and the world,
   and M is about the mind. So whoever believes N, and believes M, knows M for certain, and N is
   false [`retreat_known`, `retreat_refutes`, `knowsNothing_of_cannotKnow`].
6. **Retreating a second time collapses.** On the same reading, "I believe that I believe it, but
   I'm not certain that I believe it" implies "I don't believe it" [`second_retreat_collapses`].
7. **Someone whose confidence follows the rules of probability cannot be "85% sure" of N.**
   Because N is all-or-nothing, that confidence must be 100% or 0% [`thesis_credence_extreme`].

### Softer ways of speaking

The hedges are: "I believe X", "I am unsure whether X", "It appears to me that X", "For all I can
tell, X might be true", and "Given my evidence, X is doubtful". "I doubt X" is covered when it
means "I am unsure whether X" or "given my evidence, X is doubtful"; read as "X is objectively
unlikely", it is a claim about the world, not a hedge [`Suspends`, `DoubtfulGivenEvidence`].

8. **Whatever X is about, every hedge on X is a claim about the speaker's own mind.** X may be
   about tigers, determinism or anything else: the theorem assumes nothing about X
   [`hedges_internal_for_every_claim`].
9. **Held and true, every hedge is known for certain** (when "certain" means "no hallucination
   could make it false") [`unsure_known`, `appears_known`, `mightBe_known`, `doubtful_known`,
   `retreat_known`].
10. **The certainty comes from the hedge, not from X.** In the tigers example, the person could be
    hallucinating about whether tigers are orange; yet he knows for certain that it appears to him
    that they are, that he is unsure whether they are, that for all he can tell they might be,
    and that given his evidence it is doubtful [`tiger_contrast`].
11. **A hedge is a problem only for N.** "It appears to me that tigers are orange" is harmless on
    its own. But held truly, it is something known for certain, so N is false
    [`true_belief_about_self_refutes`, `appears_refutes`, `unsure_refutes`, `mightBe_refutes`,
    `doubtful_refutes`]. No retreat to a softer way of speaking gets below certainty.

### What it takes for N to be true of someone

12. **"I know nothing for certain" is true of a person exactly when every single thing they
    believe is something they could be hallucinating about** [`knowsNothing_iff_all_touched`]. For
    N, the same must hold in every situation counted as possible [`cannotKnow_iff_all_touched`].
13. **So such a person holds no true belief about their own mind, no true hedge, and no logical
    truth** [`knowsNothing_no_true_inner_belief`, `knowsNothing_no_necessary_belief`]. Not even "I
    have a belief" [`cogito_refutes_internal`]. They can still believe things about the world: a
    person who believes "there is a chair here" and nothing else is such a person
    [`worldOnly_knowsNothing`].

### "I could be hallucinating"

14. **"I could be hallucinating" can only make claims about the outside world uncertain.** It never
    reaches logic or arithmetic, claims about one's own mind, or N itself
    [`not_touched_of_necessary`, `not_touched_of_internal`, `cannotKnow_not_touched_of_true`].
15. **The narrower claim "nothing about the outside world can be known for certain" survives.** It
    is true by its holder's own definitions, it does not apply to itself, and it allows beliefs
    about the world, only not certain knowledge of them [`restricted_thesis_true_internal`,
    `restricted_thesis_known`, `restricted_position_consistent`].
16. **It holds for everyone alike.** Every valid argument anyone gives for a claim they could be
    hallucinating about has a premise they could be hallucinating about [`uncertainty_inherits`].
    Put the other way round: nothing one could be hallucinating about follows from premises one
    could not be hallucinating about [`barrier`].

### Pyrrhonism: suspending judgement

17. **A Pyrrhonist stays consistent only by believing nothing that his own inner state leaves
    open: nothing about the outside world** [`pyrrhonist_no_open_belief`].
    - He may not believe, for example, "Determinism is true", "You are wrong about X", "There is a
      chair here" or "AI could predict anything", as long as these are things he cannot settle
      from the inside, which is what the hallucination premise says [`pyrrhonist_no_open_belief`].
    - He may believe claims about his own mind, for example "It appears to me that there is a
      chair" or "I am not taking a position on determinism": such claims are never left open by
      his inner state [`internal_not_open`, `believes_internal`]. Each such claim, held truly, is
      known for certain (headlines 8 to 11).
    - If he believes N, headline 1 applies to him like anyone else [`believing_cannotKnow_false`].
    - If he has no beliefs at all, he cannot even believe that he has none: believing "I have no
      beliefs" makes it false [`believing_noBeliefs_false`, `noBeliefs_not_believed`,
      `rustic_noBeliefs`].
18. **Holding back from a claim when challenged, while believing it at the same moment, is a
    contradiction** [`mixed_stance_inconsistent`].
19. **A Pyrrhonist with no beliefs at all is consistent, and so is one who believes only how
    things appear to him** [`rustic_pyrrhonian`, `urbane_pyrrhonian`].

### Appearing versus believing

20. **"It appears to me that X" is a different claim from "X".** The first is about one's own
    mind; the second is about the world. A person can know for certain how things appear while
    holding no view on how they are [`urbane_knows_appearance`, `urbane_suspends_world`].
21. **Only believing X makes a person answerable for X.** Someone who says "it appears to me that
    N" without believing N is not caught by headline 1, because he does not believe N
    [`urbane_suspends_thesis`].
22. **The appearance report does not rescue N either.** It is a hedge, so if it is true and
    believed, it is known for certain, and N is false of that person
    [`appears_refutes`, `urbane_not_knowsNothing`, `urbane_cannotKnow_false`]. A Pyrrhonist does
    not mind, because he never asserted N.
23. **That "it appears" can differ from "I believe" is assumed for the Pyrrhonist, not proved.**
    The project shows the assumption is consistent [`urbane_pyrrhonian`]. If someone's "it
    appears" is belief under another name, headlines 1 and 3 apply to him in full
    [`believing_cannotKnow_false`].

### What all of this depends on

24. **The holder's own definition: believing something true, with certainty, is knowing it.**
    Adding further conditions to knowing changes the results only if the added condition can fail
    even for logic and arithmetic [`knows_and`, `countsNecessaryCertain_and`].
25. **If "certain" is set so high that not even logic meets it, N survives, at a price.** N is then
    true of every person in every situation, whatever they believe and whatever the world is like
    [`hyperbolic_thesis_true`]. It rules out no way things could be [`hyperbolic_rules_out_nothing`].
    And it gives the same verdict, "knows nothing", to a person who believes only what cannot
    possibly be false and to a person who believes something that cannot possibly be true
    [`hyperbolic_ignores_error`]. On that standard, N no longer tells apart someone who is right
    from someone who is wrong.

## 1. The ladder of strength used

1. **Contradiction:** the position's own commitments cannot all be true.
2. **Self-defeat:** holding the position makes it false, or holding it breaks a principle the
   holder accepts.
3. **Forfeiture:** holding the position takes away something the holder actually uses.
4. **Cost list:** what the position gives up.

## 2. Results by variant

"Readings" refers to the readings of "certain" in `Skepticism/Frame.lean`, `Probability.lean` and
`Luminosity.lean`.

| Variant | Strongest result | Rung | Theorems |
|---|---|---|---|
| **Negative dogmatism**: "I *know* nothing can be known for certain" | Impossible, on every standard whatever. | 1 | `not_knows_cannotKnow`, `not_knows_knowsNothing` |
| **The root, stated with the retreat**: "Nothing can be known for certain, and that is my belief" | The sentence can never be true, on every standard that counts necessary truths as certain. | 1 | `retreat_sentence_inconsistent` |
| **The root, held as a belief** | The belief is false whenever it is held. | 2 | `believing_cannotKnow_false` (+ `_internal`, `_infallible`, `_prob`, `_rel`), `cannotKnow_belief_implies_negation` |
| **Knowledge needs more than certain true belief** (justification, proper basing) | The headline holds whenever necessary truths meet the extra condition. If they do not, the thesis can survive, as on the hyperbolic standard below; if the reason is that *no* belief meets the condition, it is an undermining thesis (below). | 2 (when the condition holds of necessary truths) | `knows_and`, `countsNecessaryCertain_and`; `hyperbolic_escape` |
| **"Probably nothing can be known"** (coherent credences) | Credence in the thesis must be the top value or the bottom value. With the top value plus belief, the headline theorem applies. | 1 | `thesis_credence_extreme`, `believing_cannotKnow_false_prob` |
| **First person, "I know nothing for certain"**, hallucination reading | False whenever believed; "…and that is my belief" can never be true. | 1 | `believing_knowsNothing_false`, `retreat_sentence_inconsistent_firstPerson`, `equivalence_refutes` |
| Same, infallibility reading | Survives being believed. Falls for anyone who believes they have a belief, which a sincere "that is my belief" gives with one modus ponens. | 2 (given that inference) | `infallible_escape`; `cogito_refutes_infallible`, `retreat_refutes_infallible` |
| Same, with a non-transitive "indistinguishable" (anti-luminosity) | Survives being believed. Falls for anyone who believes they have a belief. | 2 (given that belief) | `nonEquivalence_escape`; `cogito_refutes_relational` |
| **Iterated retreat**: "I'm not certain even that I believe it" | Hallucination reading: "I believe that I believe it" and "I'm not certain I believe it" together imply "I don't believe it". Infallibility reading: survives. | 1 / survives | `second_retreat_collapses`, `retreat_known`; `infallible_report_not_known` |
| **Hyperbolic standard**: not even necessary truths are certain | Survives. Costs: the hallucination premise cannot be its ground; N then holds of everyone always, rules out nothing, and gives the same verdict to someone who cannot be wrong as to someone who believes an impossibility. | 4 | `hyperbolic_escape`; `not_touched_of_necessary`, `hyperbolic_thesis_true`, `hyperbolic_rules_out_nothing`, `hyperbolic_ignores_error` |
| **Restricted thesis**: "nothing I could be hallucinating about can be known for certain" | Survives; it is true by definition. Costs are proved (§3). | 4 | `restricted_thesis_true_internal`, `restricted_thesis_true_infallible`, `restricted_position_consistent` |
| **Pyrrhonism**: suspend judgement on everything one's mind leaves open | Survives; it does not hold the thesis. Cost: it may not believe any claim about the world that its mind leaves open. | 3 | `urbane_pyrrhonian`, `rustic_pyrrhonian`, `pyrrhonist_no_open_belief` |
| **The mixed stance**: Pyrrhonist when challenged, believer otherwise | Contradiction. | 1 | `mixed_stance_inconsistent` |
| **Undermining thesis**: "determinism (or evolution) strips every belief of good grounds" | Given the bridge premise: a belief in it with good grounds is false, and whoever believes only on good grounds believes it falsely. Without the bridge premise: nothing. | 2 (conditional) | `undermining_self_defeat`, `norm_self_defeat`; `undermining_needs_bridge` |
| **Accept the conclusion, classically** | Whoever also reasons by modus ponens believes both the thesis and its negation. | 1 | `accepting_the_theorem`, `accepting_the_theorem_false_belief` |
| **Accept the contradiction (LP logic)** | Consistent in LP; cost: "you are wrong" no longer rules out "you are right". | 3 | `lp_denial_compatible`, `lp_exclusion_iff` |

## 3. Escape routes and their proved costs

| Route | What it costs |
|---|---|
| **"It's just my belief"**, read as changing *what* is claimed ("I'm only reporting my belief") | The report is compatible with the opposite of what it reports, whenever one could be hallucinating about it (`report_excludes_nothing`, `report_does_not_entail`). So "I believe you are wrong" does not conflict with "you are right". On the hallucination reading a true report that one believes is known with certainty (`retreat_known`), which refutes "I know nothing for certain" (`retreat_refutes`). And for the root thesis, the report's being true makes the thesis false (`believing_cannotKnow_false`). |
| **"It's just my belief"**, read as changing only the *attitude* ("I still say it, I just don't claim to know it") | Every contradiction among the contents stays: whoever believes claims that cannot all be true believes something false, whatever the attitude is called (`attitude_independent`). For the root thesis the retreated sentence is itself a contradiction (`retreat_sentence_inconsistent`). |
| **"I don't know that either; it's also a belief"** (the retreat applied to itself) | Hallucination reading: collapses after one step (`second_retreat_collapses`). Infallibility reading: survives (`infallible_report_not_known`). |
| **"Not 100%"** (narrowing to certainty) | If knowledge requires certainty, this is the root thesis (§2). If not, "nothing is 100% certain" is compatible with knowing the very claims it calls uncertain (`restricted_compatible_with_fallible_knowledge`). |
| **"We could be hallucinating"** | It never reaches a necessary truth, a true claim about one's own mind, or the thesis itself (`not_touched_of_necessary`, `not_touched_of_internal`, `cannotKnow_not_touched_of_true`). It supports exactly the restricted thesis (`restricted_thesis_true_internal`), and on its own terms a claim one could be hallucinating about follows validly only from premises one could be hallucinating about (`uncertainty_inherits`, `barrier`). |
| **Restrict the thesis to the world outside one's mind** | Survives (`restricted_position_consistent`). Costs: nothing about the world is known with certainty, including "you are wrong" and "determinism is true" (`touched_not_known_internal`, `touched_not_known_infallible`). Every valid argument for such a claim rests on a premise one could be hallucinating about (`uncertainty_inherits`, `classification_arguments`). |
| **"It's the same for everyone"** | True of the restricted thesis for every person, by definition (`restricted_thesis_true_internal`, stated for an arbitrary frame and person). It gives the skeptic no advantage: the same theorems apply to the opponent. The root thesis is false whenever believed, by anyone (`believing_cannotKnow_false`). |
| **Probabilistic reasoning instead of deduction** | Root thesis: falls (`believing_cannotKnow_false_prob`, `thesis_credence_extreme`). Restricted thesis: survives, since probability needs no contingent certainty (`lewis_strong_fails`, `count_half`). |
| **Suspend judgement instead of believing (Pyrrhonism)** | Survives (`urbane_pyrrhonian`, `rustic_pyrrhonian`). It forfeits belief in every claim one's mind leaves open (`pyrrhonist_no_open_belief`), so it cannot be combined with believing determinism (`mixed_stance_inconsistent'`). |
| **Raise the standard so that even logic is uncertain** | Survives (`hyperbolic_escape`). It cannot then appeal to hallucination as its ground (`not_touched_of_necessary`). N becomes true of everyone in every situation (`hyperbolic_thesis_true`), rules out nothing (`hyperbolic_rules_out_nothing`), and no longer tells apart someone who cannot be wrong from someone who believes an impossibility (`hyperbolic_ignores_error`). |
| **Retreat to a softer way of speaking** ("I'm unsure whether X", "it appears to me that X", "for all I can tell, X might be") | Whatever X is about, each hedge is a claim about oneself (`hedges_internal_for_every_claim`). Held truly, it is known for certain (`unsure_known`, `appears_known`, `mightBe_known`, `doubtful_known`), even when X is not (`tiger_contrast`), so N is false (`true_belief_about_self_refutes`). |
| **Indistinguishability is not transitive (anti-luminosity)** | Saves only the first-person form, and only for someone who does not believe they have a belief (`nonEquivalence_escape`, `three_no_cogito`, `cogito_refutes_relational`). The root thesis still falls (`believing_cannotKnow_false_rel`). |
| **Simply accept the conclusion** | Classically: contradictory beliefs (`accepting_the_theorem`). In LP: denial stops excluding (`lp_denial_compatible`). |
| **Hold oneself to believing only what is certain** | Then one cannot believe "I know nothing for certain" at all (`knowledge_norm_excludes_thesis`). |

## 4. What failed or turned out false

Each item is a proved counterexample or limit.

- **"I believe nothing can be known" is not a contradiction by itself.** It is satisfiable
  (`classification_hypotheses_consistent`). What is contradictory is the believed thesis together
  with its truth (`retreat_sentence_inconsistent`). Each half is satisfiable on its own
  (`retreat_sentence_halves_consistent`).
- **The first-person thesis survives on the infallibility reading** (`infallible_escape`) and with
  a non-transitive or belief-changing indistinguishability relation (`nonEquivalence_escape`,
  `nonPreserving_escape`).
- **The second retreat survives on the infallibility reading** (`infallible_report_not_known`).
- **A standard on which nothing is certain makes the root thesis true and believable**
  (`hyperbolic_escape`). The hypothesis "necessary truths count as certain" cannot be dropped
  (`hyperbolic_not_countsNecessary`).
- **The restricted thesis cannot be refuted from its holder's premises.** It is true by definition
  (`restricted_thesis_true_internal`, `restricted_thesis_true_infallible`).
- **The hallucination barrier transfers from the Hume project, but on the skeptic's side.** It
  proves that nothing one could be hallucinating about follows from premises about one's own mind
  (`barrier`). This holds for every person.
- **Determinism-style undermining needs its bridge premise** (`undermining_needs_bridge`).
- **C. I. Lewis's "if anything is probable, something must be certain" is true only in its weak
  form** (`lewis_weak`, `lewis_strong_fails`).
- **Pyrrhonism survives** (`urbane_pyrrhonian`, `rustic_pyrrhonian`).
- **A first draft of the knowledge-norm theorem was vacuous.** Its hypotheses could not hold
  together. It was replaced by the honest statement `knowledge_norm_excludes_thesis`, with each
  part shown satisfiable (`knowledge_norm_parts_consistent`).

## 5. Connection to transcendental arguments

The project does not test transcendental arguments. The one connection is one of form: the main
result argues from something the opponent concedes ("I believe N") to what must then be true
("N is false"), which is the shape philosophers call a retorsion argument
(`cannotKnow_belief_implies_negation`). A general module on the form of transcendental arguments
was written and then removed as out of scope; it is preserved in commit `4a28742`.

## 6. Files

| File | Contents |
|---|---|
| `Skepticism/Frame.lean` | The setting: situations, mental states, belief, standards of certainty, knowledge, the theses. |
| `Skepticism/Core.lean` | Master theorem, classification, the headline, first-person form, cogito, retreat, accepting the result. |
| `Skepticism/Scope.lean` | Reach of the hallucination premise, restricted thesis, barrier, the two readings of the retreat. |
| `Skepticism/Luminosity.lean` | Arbitrary indistinguishability relations; the anti-luminosity counterexample. |
| `Skepticism/Necessity.lean` | Counterexamples: infallibility, belief-changing relation, hyperbolic standard, reports. |
| `Skepticism/Probability.lean` | Credence readings, Lewis's dictum, extreme credence in the thesis. |
| `Skepticism/Pyrrhonism.lean` | Suspension, the urbane and rustic Pyrrhonist, the mixed stance. |
| `Skepticism/Blocks.lean` | The building blocks: the one rule, and the ladder of claims that are false whenever believed. |
| `Skepticism/Hedges.lean` | Softer ways of speaking: every hedge, on every claim, is about oneself; the tigers example. |
| `Skepticism/Undermining.lean` | Undermining theses (determinism, evolution) and their bridge premise. |
| `Skepticism/Paraconsistent.lean` | The LP escape. |
| `Skepticism/Models.lean` | Non-vacuity: a model for the hypotheses of every main theorem. |
| `Skepticism/Axioms.lean`, `AxiomCheck.lean` | Axiom audit; the build fails on any non-standard axiom or `sorry`. |

## 7. Building and checking

The toolchain is pinned (`lean-toolchain`: Lean 4.36.0); no Mathlib is used. With
[elan](https://github.com/leanprover/elan) installed:

```bash
lake build
```

`warningAsError` is on, so any warning (including an unfinished proof) fails the build.
`Skepticism/Axioms.lean` fails the build if any theorem uses an axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

```bash
scripts/axiom-audit.sh --check
```

```bash
scripts/check-english.sh
```

```bash
scripts/check-names.sh
```

The first checks that `docs/axiom-audit.txt` is current. The second checks that every English
definition sentence in the Lean files appears word for word in the summary and the translation
table. The third checks that every Lean name cited in the documentation exists.
`scripts/gen-axioms.sh` regenerates `Skepticism/Axioms.lean` after theorems are added.
