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
5. **"Determinism might be true" is a claim about one's own position.** "For all I can tell from
   the inside, X" depends only on the mental state, so it is certain when true and believed, and it
   is consistent with the restricted thesis. Same proof shape as `not_touched_of_internal`.
6. **"I doubt X".** Decide what "doubt" means: a report of one's own state ("I am unsure whether
   X"), which the Pyrrhonian stance permits by `internal_not_open`; or "X is probably false",
   which needs a model of probability for the Pyrrhonist. Then prove which readings the
   Pyrrhonian stance permits.
7. **N is false wherever believing it is merely possible.** Since N is the same in every
   situation, if the person believes N in any situation counted as possible, N is false in every
   situation, including ones where nobody believes it. Follows from `believing_cannotKnow_false`
   and `cannotKnow_necessary_of_true`.
