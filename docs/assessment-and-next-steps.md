# Assessment: what this project proves, what it cannot prove, and where to go next

*Written for the project owner. Every technical claim below that is marked "(checked)" is
proved in Lean in `Probe/Collapse.lean` or `Probe/Status.lean` (Lean 4.36.0, no Mathlib). Those
two files are research probes and are not part of the `Skepticism` library. To check them:
`lake build`, then `LEAN_PATH=.lake/build/lib/lean lean Probe/Collapse.lean` and
`lean Probe/Status.lean`. The names `fine_selfRefutation_fails` and `BeliefMeaningEverywhere` are
in `Skepticism/FineGrained.lean` of the public repository `nothing-can-be-known`, which this
repository does not yet have.*

## 1. Short answers

**Is there a modal collapse?** Not in the classic sense: the model does not make every truth
necessary. There are contingent claims (`Probe.contingent_exists`, checked). But there is a
narrower collapse, and the second headline result depends on it entirely:

1. "Nothing can be known for certain" (N) has the same truth value in every situation, by its
   definition. In the main model a claim *is* the set of situations where it is true. So if N is
   true, N is literally the same object as "2 + 2 = 4" (`Probe.N_eq_Top`, checked).
2. So, when N is true, "believing N" and "believing 2 + 2 = 4" are one and the same fact
   (`Probe.believes_N_iff_believes_Top`, checked).
3. On any standard that counts necessary truths as certain, *merely believing* a necessary truth
   is knowing it for certain (`Probe.knows_necessary_iff_believes`, checked). A person who
   believed a true Goldbach conjecture because a coin came up heads would count as knowing it
   for certain.
4. Put together, the headline theorem says no more than this: *if nothing is known, nobody
   believes the tautology* (`Probe.headline_is_about_Top` and `Probe.headline_from_Top`,
   checked; each follows from the other). The content of N plays no part beyond being
   all-or-nothing.
5. The model also cannot represent being *unsure* about N: "for all I can tell, N might be
   true" is provably the same as "N is true" (`mightBe_iff_of_allOrNothing`, already in the
   project). In the model, "possible for all I know" has collapsed into "possible".

This is very likely what the other reviewer meant by "N is by definition just another way of
saying…". The project already contains the proof that the criticism is right: in the
finer-grained model, where a person can be unsure about necessary matters, the self-refutation
fails (`fine_selfRefutation_fails`). Result 2 is only as strong as the premise
`CountsNecessaryCertain`. That premise is a well-known weak point of possible-situations
epistemology, and mainstream epistemologists reject it for reasons that have nothing to do with
skepticism (the lucky-guess problem in point 3).

**Is it just a syllogism in formal dress?** For every main theorem, yes, in the following
precise sense. Each proof is one to three lines, and the axiom audit shows that the central
theorems use no axioms at all. Lean is confirming that the conclusions follow from the
definitions. A careful reader could check that by hand in a minute. This does not mean the
work was done badly. Self-refutation arguments are short by nature, because a thesis that
undercuts itself does so through a short logical loop. A formal treatment cannot make the loop
longer. It can only do three things:

- make sure the loop has no gap or equivocation (bookkeeping);
- show which premises the loop needs, with a countermodel for each one (sharpness);
- show the loop works for *every* reasonable definition at once (generality).

The current project is strong on the first two and weak on the third.

## 2. Why mathematics does not have this problem, and what to copy from it

The Navier–Stokes Millennium Problem is a question about a set of *equations*. Nobody can
object "those are the wrong equations", because the problem is about those equations by
stipulation. Whether the equations correctly describe real water is a separate question, and
physicists *do* argue about it. A Lean theorem about `Knows` is in the same position as a theorem
about the Navier–Stokes equations. As mathematics it is unconditional. The open question is
whether `Knows` captures what people mean by "know". No proof can close that gap, because a
proof only connects definitions to conclusions. It cannot connect a definition to the world.

What mathematics *can* do is shrink the gap. The model to copy is **Arrow's impossibility
theorem**, the most successful mathematical result in philosophy-adjacent territory. Arrow does
not define "a fair voting system". He states a few very weak conditions that any fair system
should meet, proves that *no* system meets all of them, and shows that each condition is needed.
His critics cannot say "you defined fairness wrongly", because no definition was given. They have
to say which weak condition they give up, and each one has a visible price. Arrow's proof is
also short. Being short is not the problem. A short proof is a landmark result when its premises
are hard to deny and its conclusion is a surprise (Fitch's knowability proof is another
example).

## 3. What no proof can do: refute Pyrrhonism

The project already contains models in which a Pyrrhonist is consistent (`rustic_pyrrhonian`,
`urbane_pyrrhonian`). A consistent position has a model, and a position with a model cannot be
refuted from the premises that model satisfies. This is soundness, the most basic fact of logic,
and it does not depend on how much work goes in. Any claimed refutation of Pyrrhonism must
therefore add a premise that the Pyrrhonist rejects. For example, "appearing is really
believing" would do, and the Pyrrhonist rejects it. The same holds for a person who holds
"nothing is certain" as a mere belief and claims no special standing for it
(`Probe.Status.mere_belief_consistent`, checked).

So the realistic target is a **complete map**. It shows which forms of skepticism refute
themselves outright, which survive, and the exact price each survivor pays. This is what Arrow
supplies for voting systems. It is also more convincing than a claimed knockout, because nothing
in it overreaches.

## 4. What is solid

**(a) The cogito route (result 1) is the strongest thing in the project.** "I have a belief" is
*contingent*: it is false in situations where the person believes nothing. Yet it cannot be
believed falsely, because believing it makes it true (`Probe.hasBelief_contingent_but_selfVerifying`,
checked). Its certainty therefore comes from the act, not from necessity. That makes it immune
to the lucky-guess objection that sinks result 2: a belief that "I have a belief" is never true by
luck. The premise it needs is this: *a belief that cannot be false, because holding it makes it
true, counts as certain*. Almost every theory of knowledge accepts that premise, including
safety theories and Williamson's knowledge-first view. The route is old (Augustine's *si fallor,
sum*, then Descartes). Its age counts in its favour: the argument has survived for sixteen
centuries.

**(b) A definition-free core removes the list of caveats.** The repeated problem ("nothing can
be known" versus "nothing can be known *for certain*" versus "*probably*" versus
"*justifiably*") comes from building one particular reading of "know" and "certain" into the
model. `Probe/Status.lean` drops all of that. Claims are arbitrary sentences, so nothing is
identified with anything else and there is no collapse. A *status* is **any** property a
sentence can have: certain, known, justified, probable, reasonable, warranted. Then (all checked):

- For every status S, if "nothing has S" itself has S, it is false
  (`noneHas_false_if_has`). This uses no assumption about S at all.
- Whoever believes "nothing has S", believes that this very thesis has S, and makes one inference
  (from "this has S" to "something has S") believes two contradictory claims
  (`holder_contradicts`). That one inference is far weaker than logical omniscience.
- "Nothing is true" is false for every truth predicate on every set of sentences
  (`nothing_is_true_false`). More generally, a thesis that has S whenever it is true is false
  (`noneHas_false_of_selfCertifying`). This one rule ranks the crude theses. "Nothing is true"
  refutes itself outright, because truth trivially gives the thesis its own status. "Nothing is
  certain" refutes itself only if being true makes it certain, which is exactly the premise that
  failed in section 1.
- The three exits are each consistent: the fallibilist tier (`fallibilist_tier_consistent`),
  Pyrrhonism (`pyrrhonian_consistent`) and the mere-belief holder (`mere_belief_consistent`).
  Taking the first exit has a price: whoever holds "nothing is certain" as *reasonable* has
  thereby made "nothing is reasonable" false by their own standards
  (`fallibilist_concedes_lower_tier`).

The resulting dilemma does not depend on any definition of "know". **Anyone who holds a
global skeptical thesis either gives it some positive standing, and is thereby committed to
something having that standing, or gives it none, and is then a Pyrrhonist who has no reason to
prefer the thesis to its negation.** "For certain", "probably" and "justifiably" are no longer
separate cases. Each is just a value of S. This is the ancient *peritropē*, Plato against
Protagoras, made fully general. The proof is short. What is new is the generality and the
machine-checked map of exits.

## 5. Recommended restructure

1. **Tier 1, the status theorem (pure logic, any S).** Lead with section 4(b). It answers the
   "wrong definition" objection in advance, because no definition is given.
2. **Tier 2, self-verification (one premise).** Generalise the cogito. A claim is
   *self-verifying for an attitude* if taking that attitude toward it makes it true. Examples
   are "I have a belief", "I am doubting something", "something appears to me" and "I exist", if
   one grants that whatever has an attitude exists. Then prove, from the single premise "what
   cannot be believed falsely because believing it makes it true is certain", that every
   reflective skeptic possesses certainties. The finer-grained model's `BeliefMeaningEverywhere`
   shows that the only remaining escape is doubt about what one's own words mean. That doubt
   would equally undermine the skeptic's ability to state the thesis, which may be worth
   formalising next.
3. **Tier 3, survivors and prices.** Keep the existing countermodels and cost theorems. They are
   already good.
4. **Demote result 2.** Restate it honestly as *conditional on logical omniscience*, cite the
   collapse in section 1, and point to `fine_selfRefutation_fails`. Stated as a headline, it
   invites exactly the criticism you received.

The honest headline then reads: *every global skeptical thesis that is held with any standing
refutes itself, whatever "standing" means; the only coherent global skeptic holds the thesis with
no standing (Pyrrhonism) or retreats to fallibilism; and any skeptic who reflects on their own
belief possesses a certainty.* Every part of that sentence can be proved, and no part depends on
a disputed definition of "know".

## 6. If you want real mathematical depth: provability logic

The one nearby area where self-reference produces deep theorems is the theory of formal
systems that reason about their own proofs. Gödel's second incompleteness theorem and Löb's
theorem belong here. They are formalised in Lean 4 in the
[FormalizedFormalLogic/Foundation](https://reservoir.lean-lang.org/@FormalizedFormalLogic/Foundation)
library ([book chapter on Gödel II](https://formalizedformallogic.github.io/Book/first_order/goedel2.html);
[Saitou and Noguchi, arXiv 2609.13780](https://arxiv.org/pdf/2609.13780)). The current status of
the library was not checked in this session.

Be aware that these results cut both ways.

- A consistent system strong enough to reason about its own proofs **cannot prove its own
  consistency** (Gödel II). This partly *supports* a modest skepticism: reasoning cannot fully
  certify itself from the inside.
- Such a system **can** consistently assert its own inconsistency. If T is consistent, so is T
  together with "T is inconsistent". But that addition is then *false*. Self-condemnation is
  consistent but untrue, while self-certification is impossible.

A precise and correct two-sided result of this kind would be real mathematics and would read as
serious work. It would not refute skepticism. Its bridge premise, "the reasoner is a formal
system that contains arithmetic", is the contested premise of the Lucas–Penrose debate. It
connects to your transcendental interests only at the level of form: it shows that reason
cannot ground itself from within, and it says nothing about what does ground it.

## 7. Expectations

A Riemann-style breakthrough is not available for self-refutation. The reason is the logical
fact in section 1: the loop is short by nature. What is available is an Arrow-style result. It
has a short proof, it covers every definition at once, it proves the boundaries are sharp, and
it states the survivors and their prices openly. That is a respectable and honest
contribution. Its content (the *peritropē* and the cogito) is ancient. What is new is the
generality, the completeness of the map, and the guarantee that nothing has been smuggled in.
