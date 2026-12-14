# Building blocks

This page sets out what the project proves as a ladder. The bottom rung uses no conditions at
all. Each higher rung adds a condition and proves more. The name of the theorem behind each
statement is in brackets; all of the theorems are in `Skepticism/Blocks.lean` unless noted.

## The one rule

**A claim is false whenever believed if believing the claim supplies exactly what the claim
denies** [`selfFalsifying_of_denies`].

Example: believing any claim supplies a belief. The sentence "I believe nothing" denies having a
belief. So the sentence "I believe nothing" is false whenever believed.

Whoever believes a claim that is false whenever believed holds a false belief
[`believes_selfFalsifying_false_belief`].

## The conditions, as sentences you can accept or reject

- **Condition 1.** Knowing something for certain means believing something true that is certain
  for you.
- **Condition 2.** Anything that cannot possibly be false, such as 2 + 2 = 4, is certain.
- **Condition 3.** Any true fact about your own mind, such as how a colour looks to you, is
  certain for you.
- **Condition 4.** When you describe your own state of mind, you believe the description, and the
  description is accurate.

One phrase also gets a fixed meaning. "For all I can tell, X might be true" means that some
situation which looks exactly the same from the inside makes X true [`MightBe`].

## Rung 0: no conditions

Rung 0 uses only the meaning of "believe".

- Every claim that implies "I believe nothing" is false whenever believed
  [`selfFalsifying_of_implies_noBeliefs`].
- "I believe nothing" is false whenever believed [`noBeliefs_selfFalsifying`].
- "I suspend judgement on everything" implies "I believe nothing"
  [`suspendsAll_implies_noBeliefs`], so "I suspend judgement on everything" is false whenever
  believed [`suspendsAll_selfFalsifying`].

## Rung 0, with the meaning of "for all I can tell"

- For a claim about your own mind, "for all I can tell, the claim might be true" is true exactly
  when the claim is true [`mightBe_iff_of_internal`]. So adding "might" does not soften a claim
  about your own mind.
- "For all I can tell, I might believe nothing" is false whenever believed
  [`mightBe_noBeliefs_selfFalsifying`].
- "For all I can tell, I might be suspending judgement on everything" is false whenever believed
  [`mightBe_suspendsAll_selfFalsifying`].

## Rung 1: Conditions 1 and 2

- A claim is all-or-nothing if the claim has the same truth value in every situation. "Nothing can be known for certain" is all-or-nothing [`AllOrNothing`, `cannotKnow_allOrNothing`].
- Every all-or-nothing claim that rules out its own being known for certain is false whenever
  believed [`allOrNothing_selfFalsifying`].
- Every all-or-nothing claim that implies "nothing can be known for certain" is false whenever
  believed [`selfFalsifying_of_implies_cannotKnow`].
- For an all-or-nothing claim, "for all I can tell, the claim might be true" is true exactly when
  the claim is true [`mightBe_iff_of_allOrNothing`]. So adding "might" does not soften an
  all-or-nothing claim either.
- "Nothing can be known for certain" is false whenever believed [`cannotKnow_selfFalsifying`].
- "For all I can tell, nothing might be knowable for certain" is false whenever believed
  [`mightBe_cannotKnow_selfFalsifying`].
- With the rules of probability added: confidence in an all-or-nothing claim must be 0% or 100%,
  so "I'm 70% sure that nothing can be known for certain" is not available to someone whose
  confidence follows those rules [`constant_credence_extreme`, `thesis_credence_extreme`, in
  `Skepticism/Probability.lean`].

## Rung 2: Conditions 1 and 3 (and Condition 4 for spoken reports)

- A true belief about your own mind is certain knowledge [`internal_true_believed_known`, in
  `Skepticism/Core.lean`].
- "I know nothing for certain" is false whenever believed [`knowsNothing_selfFalsifying`].
- "For all I can tell, I might know nothing for certain" is false whenever believed
  [`mightBe_knowsNothing_selfFalsifying`].
- "I'm unsure whether X", "It appears to me that X" and "For all I can tell, X might be true" are
  claims about your own mind, whatever X is about [`hedges_internal_for_every_claim`, in
  `Skepticism/Hedges.lean`]. Each of these reports, when held truly, is certain knowledge, and
  then "nothing can be known for certain" is false [`true_belief_about_self_refutes`].
- "I'm unsure whether I'm unsure" is itself a claim about your own mind. When held truly, the
  report is certain knowledge [`unsure_unsure_known`]. The same holds at every level of nesting,
  because the result for "I'm unsure whether X" holds for every X [`unsure_known`]. A person who is
  unsure whether they are unsure, and believes that report, is possible
  [`unsure_unsure_hypotheses_consistent`, in `Skepticism/Models.lean`].

## How to test a new sentence

Three questions cover most sentences of this kind.

1. Does the sentence imply "I believe nothing"? If so, the sentence is false whenever believed
   [`selfFalsifying_of_implies_noBeliefs`].
2. Does the sentence say the same thing in every situation, and imply "nothing can be known for
   certain"? If so, the sentence is false whenever believed, given Conditions 1 and 2
   [`selfFalsifying_of_implies_cannotKnow`].
3. Is the sentence a "for all I can tell, … might be true" version of a sentence about one's own
   mind, or of an all-or-nothing sentence? If so, the sentence is true exactly when the sentence
   without "might" is true, so the answer for the sentence without "might" carries over
   [`mightBe_iff_of_internal`, `mightBe_iff_of_allOrNothing`].

## The sentences from the discussion

| Sentence | What follows | Rung | Theorem |
|---|---|---|---|
| "I believe nothing." | False whenever believed. | 0 | `noBeliefs_selfFalsifying` |
| "It appears to me I believe nothing." | The report can be true. But holding the report is having a belief, so what appears to the speaker is false. | 0 | `believing_gives_belief` |
| "I am a Pyrrhonist," meaning "I suspend judgement on everything." | False whenever believed. | 0 | `suspendsAll_selfFalsifying` |
| "I think Pyrrhonism might be true," meaning "for all I can tell, I might be suspending judgement on everything." | False whenever believed. | 0 | `mightBe_suspendsAll_selfFalsifying` |
| "I am a Pyrrhonist," meaning "I suspend judgement on whatever I cannot tell from the inside." | A report about oneself, which when held truly is certain knowledge. Together with "nothing can be known for certain" or "I know nothing for certain", the report is a contradiction. Together with any belief about the outside world, the stance is a contradiction. | 2 | `true_belief_about_self_refutes`, `mixed_stance_inconsistent` |
| "I believe Pyrrhonism is the case," meaning "I believe nothing can be known for certain." | When the report is true, the speaker holds a false belief. | 1 | `believes_selfFalsifying_false_belief`, `cannotKnow_selfFalsifying` |
| "I believe no one can know anything for certain." | When the report is true, the speaker holds a false belief. | 1 | `believes_selfFalsifying_false_belief`, `cannotKnow_selfFalsifying` |
| "I think nothing might be knowable for certain." | False whenever believed. | 1 | `mightBe_cannotKnow_selfFalsifying` |
| "I doubt anything can be known for certain," meaning "I'm unsure whether anything can be known for certain." | Not false. But when held truly, the report is certain knowledge, which shows that something can be known: the doubt answers itself. | 2 | `unsure_refutes`, `true_belief_about_self_refutes` |
| "I'm not sure if anything can be known for certain." | Same as the previous row. | 2 | `unsure_refutes`, `true_belief_about_self_refutes` |
| "I'm unsure whether I'm unsure." | When held truly, the report is certain knowledge. | 2 | `unsure_unsure_known` |
| "I know nothing for certain." | False whenever believed. | 2 | `knowsNothing_selfFalsifying` |

## Checks

Every building-block claim can be believed, so "false whenever believed" is never empty
[`blocks_believable`, in `Skepticism/Models.lean`].

Rung 2 needs Condition 3. Without Condition 3, a person can believe "I know nothing for certain"
and be right [`infallible_escape`, in `Skepticism/Necessity.lean`]. Rungs 0 and 1 do not use
Condition 3.
