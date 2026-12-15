# The debate playbook (an experiment)

**What this folder is.** This folder is an experiment, kept separate from the main project. It
changes no file outside this folder. If it turns out to be the wrong direction, delete the folder
and nothing else is affected.

**What it is for.** In a debate, someone says "we can't really know anything", or "we can't know
anything *for certain*". This folder gives you the questions to ask. It also proves, with a
computer checking every step, that each answer they can give either refutes their claim or is
false. The only person it does not catch is someone who believes nothing at all. Such a person
can still talk as much as they like, but they cannot disagree with you (Move 7).

## The one trick behind every move

Every move uses the same trick:

> If someone says that *nothing* has some quality, find *one thing* that has it. Then what they
> said is false.

Sometimes the one thing is their own sentence. Sometimes it is the sentence "I have at least one
belief". [`the_rule`]

Example: "Nothing is true." If that sentence were true, then one thing would be true, namely that
sentence. So it cannot be true. [`nothing_is_true_false`]

## What you have to accept

You need basic logic, and at most one or two of these three sentences, depending on the move.

- **A. Everyday knowledge.** If something is true, you believe it, and you have good reasons for
  it, then you know it. *(Used only in Move 3.)*
- **B. What "knowing for certain" means.** If something is true, you believe it, and you are
  certain of it, then you know it for certain. This is the skeptic's own meaning of the phrase.
  *(Used only in Move 4.)*
- **C. No possible error, no doubt.** If you cannot possibly be wrong in believing "I have at
  least one belief", then believing it makes you certain of it. *(Used only in Move 4.)*

Nothing else is assumed. In particular, these files never say what "know", "certain" or "good
reasons" mean. Your opponent may mean whatever they like by those words. The moves work as long as
A, B and C hold for what they mean.

## The moves

### Move 1. "Nothing is true."

**Answer:** then your sentence is not true either. It refutes itself, and no premise is needed.
[`nothing_is_true_false`]

### Move 2. "I believe in nothing." or "I have no beliefs."

**Answer:** that is itself a belief. The moment you believe it, it is false.
[`i_believe_nothing_false`, `no_beliefs_false`]

### Move 3. "We can't know anything."

**Ask: "Do you have good reasons to think that?"**

- **Yes.** Then, if it is true, you believe it and have good reasons for it, so (by A) you know
  it. But it says nothing can be known. So it is false. [`good_reasons_make_it_false`]
- **No.** Then you have given me no reason to accept it.

Either way, the claim is false, or the person has no good reason for it.
[`false_or_groundless`]

If they reply "truth plus good reasons still isn't knowledge; knowledge needs *certainty*", go to
Move 4.

### Move 4. "We can't know anything *for certain*."

Here "I have good reasons, but no certainty" is not yet a contradiction. So ask a different
question.

**Ask: "Do you have at least one belief?"**

- **Yes.** They cannot be wrong about that, because believing it is itself a belief. This is
  proved, not assumed. [`i_have_a_belief_cannot_be_wrong`] So (by C) they are certain of it, and
  (by B) they know it for certain. Then something is known for certain, and their claim is false.
  [`answer_yes`]
- **No.** That answer is false. They have just told you something they believe, namely that
  nothing can be known for certain. [`answer_no`]

Both answers together: [`the_question`]. If they refuse to answer, see "Who is left standing".

### Move 5. "That's just my belief. I'm not claiming to know it."

**Answer:** then you have just told me that you have a belief. That is a "yes" to the question in
Move 4.

### Move 6. "Nothing can be known, except that."

**Answer:** then something can be known, and you have given up "nothing". You are also now
claiming that your sentence is the only thing in the world that can be known; not even "I have at
least one belief" could be. [`exception_concedes`]

### Move 7. "I'm a skeptic. I have no beliefs."

**Do not say "then you can't debate".** They can obviously talk, and the proofs never say
otherwise: the examples include a skeptic who says "I have no beliefs" and "you're wrong" while
believing nothing, and that is consistent. [`talking_skeptic_consistent`] The point is not about
talking. It is about meaning what you say.

**Ask: "Do you believe what you just said?"**

- **Yes.** Then you have at least one belief, namely that one. So what you said is false.
- **No.** Then you have told me something you don't believe. Why should I treat it as your view?

Either way, "I have no beliefs" is false, or it is not meant. [`false_or_not_meant`]

**Then ask the question that matters: "Do you think I'm wrong?"**

- **Yes.** That is a belief. So you do have beliefs, and "I have no beliefs" is false.
  [`disagreeing_refutes_no_beliefs`]
- **No.** Then we don't disagree, and there is nothing for us to debate. They can keep talking,
  but nothing they say counts against your view. [`no_beliefs_no_disagreement`]

**The careful skeptic's answer.** The ancient Pyrrhonists said: "I'm not telling you what I
believe. I'm only reporting how things seem to me." Ask: **"Do you believe things seem that way
to you?"** If yes, they have at least one belief, and the question in Move 4 applies: they know
something for certain. [`believer_has_a_belief`, `answer_yes`] If no, they are back to saying
things they don't mean.

### The general form. "Nothing is X", offered to you as X.

Whatever the quality X is (known, certain, well supported, reasonable, probable), suppose someone
says that nothing is X, and then offers you their claim as being X. The two things they have said
cannot both be true. [`offering_rule`] If they offer it as something lower ("nothing is certain,
but my view is reasonable"), they have admitted that something is reasonable. [`the_rule`]

## Who is left standing (proved)

1. **The silent skeptic.** This person believes nothing at all: not the skeptical claim, not "I
   am a skeptic", and not even "I have no beliefs". That last sentence is true of them, but they
   cannot believe it without making it false. This person is consistent.
   [`silent_skeptic_consistent`] They can still talk, even say "you're wrong", without
   contradiction. [`talking_skeptic_consistent`] What they cannot do is disagree with you,
   because disagreeing is believing that you are wrong. [`no_beliefs_no_disagreement`] As soon
   as they mean anything they say, they are in one of the moves above.
2. **The quiet believer.** This person believes "nothing can be known for certain" but has never
   formed the belief "I have at least one belief". They are consistent until you ask the question
   in Move 4. [`quiet_believer_consistent`]
3. **Someone who rejects A or C.**
   - Rejecting A means saying "even a true belief held for good reasons is not knowledge". Then
     they owe you an account of what more knowledge needs. If the answer is certainty, go to
     Move 4. [`premise_everyday_needed`]
   - Rejecting C means saying "even a belief I cannot possibly be wrong about is not certain".
     Then their doubt cannot come from the possibility of being wrong, because here there is no
     such possibility. "You could be wrong" is the usual reason skeptics give.
     [`premise_no_error_needed`]

## Fine print (the honest limits)

- **Premise A is the everyday view, not every philosopher's.** Since Edmund Gettier (1963),
  philosophers have discussed odd cases where someone has a true belief with good reasons but
  got lucky, and many say that is not knowledge. A skeptic could appeal to those cases. But then
  they would be saying that their own claim, if true, is true only by luck.
- **Premise C is narrow on purpose.** A broad version ("anything you cannot be wrong about is
  certain") proves too much. It would make a lucky coin-flip guess at a mathematical truth count
  as certain. [`broad_premise_certifies_lucky_guess`] That flaw is the problem with the main
  project's second result.
- **The last escape is "maybe I don't even understand my own words, such as 'belief'".** Then
  they cannot trust that they understand "nothing can be known" either. This is not yet proved
  here.
- **What this does not show.** It does not show that we can know things about the world outside
  our minds, and it proves nothing about God. It shows that global skepticism, "nothing can be
  known (for certain)", cannot be coherently argued for in a debate.
- **The proofs are short.** That is expected, because a claim that undercuts itself does so in a
  few steps. What the computer guarantees is that no step is skipped, and the examples prove that
  each premise is needed and that each survivor really survives.

## Where everything is

| File | What it contains |
|---|---|
| `Debate/Setting.lean` | The setting: situations, sentences, truth, belief. No meaning is given to "know" or "certain". |
| `Debate/Rule.lean` | The one trick, and Moves 1, 2 and 6. No premises. |
| `Debate/Knowing.lean` | Move 3, with premise A. |
| `Debate/Certainty.lean` | Move 4 and the question, with premises B and C. |
| `Debate/Survivors.lean` | Who is left standing, and why each premise is needed: small checked examples. |
| `Debate/Speaking.lean` | Move 7: talking is not believing; "Do you think I'm wrong?" |
| `Debate/Audit.lean` | Which basic logical axioms each main theorem uses. Most use none. |

To check everything, run `lake build` in this folder (Lean 4.36.0, no other libraries).
