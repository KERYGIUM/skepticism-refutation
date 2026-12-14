# Open items

Points raised in discussion that are **not yet proved** in Lean. Nothing below may be cited as a
result until it has a named theorem. Each item says what the theorem would state and why it is
expected to be short.

1. **Believing "I have no beliefs" makes it false.** Whoever believes "I have no beliefs" has a
   belief, so the claim is false. Same one-line proof as `hasBelief_of_believes`. Would let the
   headline on the no-belief Pyrrhonist say that he cannot even *believe* he has no beliefs.
2. **On a hyperbolic standard, "nothing can be known for certain" is true in every frame.** If no
   claim meets the standard, nothing is known, whatever the world is like and whatever anyone
   believes. Would make precise that this escape leaves the thesis empty of content.
3. **Transcendental results for any inner starting point.** `precondition_iff_untouched` and
   `precondition_known_internal` use "having a belief" as the starting point. The same proofs
   should work for any starting point that is a fact about one's own mind (having experiences,
   reasoning, using words with meaning).
4. **TAG as an explicit, labelled hypothesis.** A module stating "God's existence is true in every
   possible situation in which anyone has beliefs" as a named assumption, and proving what
   follows from it. Conditional by design: the assumption carries all the weight.
5. **Every hedge is a claim about oneself.** "I am unsure whether X", "it appears to me that X"
   and "for all I can tell, X might be true" each depend only on the speaker's mental state. So,
   by `internal_true_believed_known`, each is known for certain when it is true and held (on the
   hallucination reading), and so each, held truly, makes N false. One-line lemmas per hedge.
   Would support a headline: no retreat to a weaker way of speaking gets below certainty.
6. **What it takes for N to be true of a person.** On the hallucination reading, a person of whom
   "I know nothing for certain" is true holds no true claim about their own mind and no necessary
   truth. Composition of `internal_true_believed_known` and `internalCert_countsNecessary`. This
   is the precise version of "only someone with no beliefs about himself could have N be true of
   him": it concerns N being *true of* a person, not the person being consistent. Also decide
   whether to model "I doubt X" read as "X is probably false".
7. **N is false wherever believing it is merely possible.** Since N is the same in every
   situation, if the person believes N in any situation counted as possible, N is false in every
   situation, including ones where nobody believes it. Follows from `believing_cannotKnow_false`
   and `cannotKnow_necessary_of_true`.
