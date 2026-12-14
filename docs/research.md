# Research report: which position, what its defenders say, and where the formal results meet it

This document is background, not results. Sentences here point to sources; whenever a sentence
states what the formalization proves, it names the theorem. The results themselves are in
`docs/summary.md` and the translation table.

**A note on sources.** The literature search for this report used web search engines; the
secondary sources below were read in summaries and abstracts, not always in full. Ancient primary
texts are cited by their standard section numbers. Their exact wording could not be checked
online in this session (the hosts carrying them were not reachable), so no ancient passage is
quoted here.

## 1. Identifying the position

### 1.1 The behaviour to be explained

The pattern: a person makes claims about the world ("determinism is true", "you are wrong"). Asked
whether they *know* any of it, they say nothing can be known for certain and that this is "just
my belief". Told that "nothing can be known" refutes itself, they say they do not know that
either; it too is a belief. They grant that we "could be hallucinating", without believing that we
are; they say the predicament "is the same for everyone"; they treat knowledge as 100% certainty;
and they carry on making the same claims.

### 1.2 The family it belongs to

Five components are present, and each has a precise historical source.

1. **The thesis "nothing can be known".** Ancient name: *akatalēpsia*, inapprehensibility. Sextus
   Empiricus distinguishes three philosophical attitudes: those who think they have found the
   truth, those who assert that it cannot be found, and those who go on inquiring (*Outlines of
   Pyrrhonism* I 1–4). He puts the Academics Clitomachus and Carneades in the second group and his
   own Pyrrhonists in the third (*Outlines* I 3, I 226). Asserting that nothing can be known, as a
   piece of knowledge, is now usually called **negative dogmatism**. No careful defender holds it
   ([SEP, Ancient Skepticism](https://plato.stanford.edu/archives/sum2022/entries/skepticism-ancient/);
   [IEP, Ancient Greek Skepticism](https://iep.utm.edu/skepanci)).

2. **The refusal to claim to know it.** Arcesilaus, founder of the skeptical Academy, reportedly
   denied that anything can be known, "not even that very thing" (Cicero, *Academica* I 45). This
   is the first move of the retreat: the thesis is not claimed as knowledge
   ([IEP](https://iep.utm.edu/skepanci)).

3. **Holding it as opinion.** The later Academy split. One side (Clitomachus) kept suspension of
   judgement. The other (Metrodorus, Philo of Larissa, and Catulus in Cicero's dialogue) allowed
   the wise person to hold *opinions*, provisional beliefs that claim no certainty, while knowing
   that they are only opinions (Cicero, *Academica* II 78, II 148;
   [SEP, Philo of Larissa](https://plato.stanford.edu/entries/philo-larissa/)). This is exactly the
   "it's just my belief" retreat: **mitigated** (doxastic) Academic skepticism. Carneades'
   practical guide, the *pithanon* ("persuasive", Latin *probabile*), is the ancestor of the
   "probably" version ([IEP](https://iep.utm.edu/skepanci)).

4. **Knowledge requires certainty.** The modern defender of exactly this premise is Peter Unger.
   *Ignorance: A Case for Scepticism* (Oxford, 1975) argues that "know" is defined partly by the
   "absolute" term "certain": if someone knows that p, they are certain that p. Hardly anything is
   absolutely certain, so hardly anything is known. Commentators note that Unger's "certain" is a
   psychological state
   ([OUP record](https://academic.oup.com/book/12462);
   [Stoutenburg, PhilArchive](https://philarchive.org/archive/STOUAF);
   [Kentucky lecture notes](https://uky.edu/~cebatt2/teaching/PHI_351_Sept2008/PHI_351_Unger.pdf)).

5. **The ground: we could be hallucinating.** This is the Cartesian possibility of dreaming or of a
   deceiver: a situation that is the same from the inside, in which one's beliefs about the world
   are false.

Two further features complete the picture. "It is the same for everyone" is a parity or
*tu quoque* claim: no one, the critic included, escapes the predicament. And continuing to hold
ordinary beliefs after the skeptical conclusion is what Hume called **mitigated scepticism**
(*Enquiry* XII): nature makes us believe whatever philosophy concludes. In the debate among
Burnyeat, Barnes and Frede, an "urbane" skeptic keeps his skepticism insulated from his ordinary
beliefs, while a "rustic" one lives by it
([Hauptli on Burnyeat](https://faculty.fiu.edu/~hauptli/LivingOne'sPyrrhonisticSkepticism(ContraBurnyeat).htm)).

### 1.3 The position, stated so that its defenders would accept it

> *I believe, but do not claim to know, that no claim can be known with certainty, knowledge
> being true belief that is 100% certain. My ground is that for any claim, a situation that is the
> same from the inside could make it false, so I cannot rule out error. I hold my other beliefs
> about the world in the same way, as beliefs. Everyone is in the same position.*

The formal counterparts: "knowledge being true belief that is 100% certain" is `Knows`; "100%
certain" is a parameter, `Standard`, with the readings `internalCert` (hallucination),
`infallibleCert` (could not be wrong), `probCert` (credence 1) and `hyperbolicCert`; the thesis
is `CannotKnow` (any range of possibility) or, in first-person form, `KnowsNothing`; "the same
from the inside" is `SameMind` or, generally, `relCert`; "could be hallucinating" is `Touched`;
holding it as a belief is `Believes`.

### 1.4 What it is not

- **Not Pyrrhonism.** The Pyrrhonist does not hold "nothing can be known". He suspends judgement
  on it as on everything non-evident, and his phrases ("I determine nothing", "no more this than
  that") are reports of how things appear to him, applying to themselves as well (*Outlines*
  I 13–15, I 187–208). The person described above believes claims about the world; a Pyrrhonist
  would not. The formal Pyrrhonist is `PyrrhonianAt`.
- **Not ordinary fallibilism.** Most contemporary epistemologists hold that knowledge does *not*
  require certainty. For them "nothing is 100% certain" is compatible with knowing a great deal,
  and the debate about "concessive knowledge attributions" ("I know it, but I might be wrong")
  concerns how to say so (Lewis 1996; Stanley 2005; Dougherty and Rysiew 2009;
  [Littlejohn on CKAs](https://dc2.philarchive.org/rec/LITCKA);
  [Dougherty and Rysiew, "Clarity about Concessive Knowledge Attributions"](https://web.uvic.ca/~rysiew/Publications/Clarity.pdf)).
  The person described above differs from a fallibilist by one premise: knowledge requires
  certainty. `restricted_compatible_with_fallible_knowledge` isolates exactly that premise.
- **Not only external-world skepticism.** "Nothing can be known for certain" covers every claim:
  logic, arithmetic, one's own beliefs. The restricted thesis "nothing *about the world outside my
  mind* can be known for certain" is a different and much stronger position
  (`KnowsNothingTouched`).

### 1.5 The root, and the branches

The user asked for the most basic form: "I believe we cannot know anything for certain." That is
the root here. The branches the formalization maps are the ways a defender can move away from
the root when pressed:

| Branch | What changes | Where in the formalization |
|---|---|---|
| Negative dogmatism | "I know that nothing can be known" | `not_knows_cannotKnow` |
| First person, here and now | "I know nothing for certain" | `KnowsNothing`, `believing_knowsNothing_false` |
| Iterated retreat | "I'm not certain even that I believe it" | `second_retreat_collapses` |
| Reading of "certain" | hallucination, infallibility, credence 1, hyperbolic | `Standard` and its instances |
| Reading of "indistinguishable" | not an equivalence (anti-luminosity) | `relCert`, `nonEquivalence_escape` |
| Scope | only claims one could be hallucinating about | `KnowsNothingTouched` |
| Attitude | no belief at all (Pyrrhonian) | `PyrrhonianAt` |
| Probability | "probably", "credence 1 for nothing" | `probCert`, `thesis_credence_extreme` |
| Undermining premise | "determinism undermines reasoning" | `Undermines` |
| Logic | accept the contradiction | `LP` |

The point of the master theorem (`master`, `classification`) is that it addresses the root
directly and says in advance what any branch must change: a thesis of this kind survives being
believed only if it exempts itself, or fails to certify itself. Every branch in the table either
does one of these or is refuted by the same theorem.

## 2. The literature consulted

### 2.1 Self-refutation and its forms

- **J. L. Mackie, "Self-Refutation: A Formal Analysis"**, *Philosophical Quarterly* 14 (1964),
  193–203. Mackie distinguishes *absolute* self-refutation (a proposition that cannot be true,
  such as "John knows that John knows nothing"), *pragmatic* self-refutation (the way it is
  presented conflicts with what it says), and *operational* self-refutation (it cannot be
  coherently asserted or believed, because the act falsifies it). Later studies call his analysis
  still the best available
  ([JSL review record](https://resolve-he.cambridge.org/core/journals/journal-of-symbolic-logic/article/j-l-mackie-selfrefutation-a-formal-analysis-the-philosophical-quarterly-st-andrews-vol-14-1964-pp-193203/3E3A4D0F31DC22E2C3DDC985E8A4B09A);
  [Durham study of "nothing is true"](https://durham-repository.worktribe.com/OutputFile/1535396)).
  In these terms: `not_knows_cannotKnow` is an absolute self-refutation of negative dogmatism;
  `believing_cannotKnow_false` is an operational self-refutation of the belief version: the
  belief cannot be true when held.
- **Luca Castagnoli, *Ancient Self-Refutation*** (Cambridge, 2010) is the standard book on the
  ancient argument (*peritropē*) from Democritus to Augustine. Its central claim is that the
  ancient self-refutation arguments aim dialectically: to show that the opponent cannot
  consistently hold the thesis, not that it is false. Castagnoli argues that Sextus does not
  accept the self-refutation of his phrases but brackets them (*perigraphē*); a review by Politis
  replies that Sextus escapes absolute but not pragmatic self-refutation
  ([BMCR 2011.08.21](https://bmcr.brynmawr.edu/2011/2011.08.21);
  [Classical Review](https://www.cambridge.org/core/journals/classical-review/article/selfrefutation-castagnoli-lancient-selfrefutation-the-logic-and-history-of-the-selfrefutation-argument-from-democritus-to-augustine-pp-xx-394-ills-cambridge-cambridge-university-press-2010-cased-60-isbn-9780521896313/89A960BE6F943F35CBF24046A304B4D3)).
  The main result here is stronger than dialectical: `believing_cannotKnow_false` proves the
  believed thesis false, on premises the believer accepts. The premises are that certain true
  belief is knowledge, and that necessary truths count as certain. Their limits are mapped by
  `countsNecessaryCertain_and` and `hyperbolic_escape`.
- **Performative contradiction** (Habermas, Apel, Kuhlmann). Apel's "transcendental pragmatics"
  argues that a skeptic who argues at all presupposes what he denies. Rähme replies, from a
  fallibilist standpoint, that recognising a performative inconsistency does not by itself make a
  claim fail ([Rähme, PhilArchive](https://philarchive.org/archive/RHMPIF);
  [Lovelli](https://zenodo.org/records/4625940/files/2020Lovelli.pdf)). The present results avoid
  that reply because they are not about performance: `retreat_sentence_inconsistent` is a
  contradiction in the *content* of what is said, not a clash between content and act.

### 2.2 Pyrrhonism and the best defenses against self-refutation

- **Sextus' own defense.** The skeptical phrases are not asserted but reported as how things
  appear (*Outlines* I 15, I 197–203); they apply to themselves and expel themselves with
  everything else, as purgatives do (*Outlines* I 206); the argument can be thrown away once
  climbed, like a ladder (*Against the Logicians* II 480–481).
- **Burnyeat, Frede, Barnes** on whether the Pyrrhonist has beliefs at all: Burnyeat ("Can the
  sceptic live his scepticism?", 1980) holds that the Pyrrhonist is committed to a life without
  belief; Frede ("The sceptic's two kinds of assent", 1984) that he has beliefs of a non-committal
  kind; Barnes ("The beliefs of a Pyrrhonist", 1982) maps the dispute
  ([Hauptli, summary](https://faculty.fiu.edu/~hauptli/SkepticismPresentationtoPhiSigmaTauPanelPartII.html);
  [Barnes, Cambridge Classical Journal](https://doi.org/10.1017/S0068673500004375)). The formal
  `rusticFrame` (no beliefs) and `urbaneFrame` (beliefs about appearances only) model the two
  readings; both are consistent (`rustic_pyrrhonian`, `urbane_pyrrhonian`).
- **Diego Machuca** argues that Pyrrhonist arguments are dialectical (the Pyrrhonist vouches for
  neither premises, conclusion nor form), that the Pyrrhonist is not committed even to the law of
  non-contradiction, and he answers the charge that suspension about disagreement is self-refuting
  ([Machuca, *Apeiron* 2020](https://ri.conicet.gov.ar/handle/11336/118025);
  [Pyrrhonism and the law of non-contradiction](https://philarchive.org/archive/MACPAT-9);
  [neo-Pyrrhonian response, *Synthese* 2017](https://ri.conicet.gov.ar/handle/11336/53085)).
  The formal answer: the Pyrrhonist survives (`urbane_pyrrhonian`), at the price of believing no
  claim his mind leaves open (`pyrrhonist_no_open_belief`); non-commitment to non-contradiction is
  the LP route (`lp_denial_compatible`).
- **Self-exemption.** Elga argues that a view which would undermine itself can, and must, exempt
  itself, since any method must be dogmatic about its own correctness; critics call the exemption
  arbitrary ([Elga, "How to disagree about how to disagree"](https://philsci-archive.pitt.edu/3702/);
  [on the self-undermining objection to conciliationism](https://link.springer.com/10.1007/s11229-020-02695-z)).
  Here self-exemption is bin 1 of `classification`, and it is *principled* for the restricted
  thesis: that thesis is about one's own mind, which the hallucination premise never reaches
  (`not_touched_of_internal`, `restricted_thesis_known`).
- **Anti-luminosity.** Williamson (*Knowledge and its Limits*, 2000, ch. 4) argues that no
  non-trivial condition is "luminous": one can be in a mental state without being in a position
  to know it. Critics dispute the margin-for-error premise
  ([Srinivasan, "Are We Luminous?"](https://users.ox.ac.uk/~corp1468/Research_files/Are%20We%20Luminous_PPR.pdf);
  [Berker, "Luminosity Regained"](https://sberker.scholars.harvard.edu/resource/pdf-0)). This is
  the best resource for denying that the retreat "lands in certainty". The formal counterpart:
  with a non-transitive indistinguishability relation, the first-person thesis can be believed
  truly (`nonEquivalence_escape`), but the headline theorem (`believing_cannotKnow_false_rel`)
  and the cogito (`cogito_refutes_relational`) still hold.

### 2.3 Moore, assertion, Fitch

- **Moore's paradox** ("p, but I don't believe p") and the **knowledge norm of assertion**
  (Williamson: assert only what you know) explain why "p, but I don't know p" sounds absurd
  ([IEP, Knowledge Norms](https://iep.utm.edu/kn-norms/)). The skeptic rejects the knowledge
  norm, so it cannot be used as a premise against him. Its analogue for belief yields only
  `knowledge_norm_excludes_thesis`. The retreat sentence is not Moore-paradoxical but worse: it is
  not merely absurd to assert, it cannot be true (`retreat_sentence_inconsistent`).
- **Fitch's paradox** shows that "p, and nobody knows p" is unknowable, so that if all truths are
  knowable all are known ([SEP, Fitch's paradox](https://plato.stanford.edu/Entries/fitch-paradox/)).
  The same two principles (knowledge is factive and distributes over conjunction) give
  `not_knows_cannotKnow`; Fitch's further step needs a knowability principle the skeptic denies,
  so it is not used.

### 2.4 Probability without certainty

C. I. Lewis held that "if anything is to be probable, then something must be certain" (*An
Analysis of Knowledge and Valuation*, 1946); Reichenbach denied it; Jeffrey's conditioning on
uncertain evidence ("probabilities all the way down") is the standard reply
([Atkinson and Peijnenburg](https://philsci-archive.pitt.edu/2611);
[Erkenntnis paper](https://link.springer.com/content/pdf/10.1007%2Fs10670-007-9089-3.pdf);
Van Cleve, "Probability and Certainty", 1977). The formalization separates the two readings:
the weak form is true (`lewis_weak`: the necessary claim gets the top value), the strong form is
false (`lewis_strong_fails`: no contingent claim need get it). So the probabilistic route saves
the restricted thesis and not the root (`thesis_credence_extreme`,
`believing_cannotKnow_false_prob`).

### 2.5 Undermining arguments: determinism, evolution, reason

- **The argument from reason** (Epicurus, Lewis, Lucas) and **Robert Lockie**, *Free Will and
  Epistemology: A Defence of the Transcendental Argument for Freedom* (Bloomsbury, 2018): if
  determinism is true, it is false that we ought to believe it; believing determinism is
  self-defeating by the determinist's own standards. Critics (Zanetti, Koszkało, Elzein and Pernu)
  reject the bridge from determinism to the absence of epistemic obligation
  ([NDPR review](https://ndpr.nd.edu/news/free-will-and-epistemology-a-defence-of-the-transcendental-argument-for-freedom/);
  [EuJAP symposium](https://eujap.uniri.hr/wp-content/uploads/2020/07/EuJAP-Vol.-15-No.2-2019.pdf)).
- **Plantinga's evolutionary argument against naturalism** (*Warrant and Proper Function*, 1993,
  ch. 12): P(R | N & E) is low or inscrutable; whoever sees this has a defeater for R, hence for
  every belief, including N & E. The disputed steps are the probability claim and the defeat
  principle ([NDPR, *Naturalism Defeated?*](https://ndpr.nd.edu/news/naturalism-defeated-essays-on-plantinga-s-evolutionary-argument-against-naturalism/);
  [Fitelson and Sober](https://home.csulb.edu/~cwallis/382/readings/690/fittleson.sober.plantingas%20argument.marked.pdf)).

Both have the shape formalized in `Undermines`: a thesis that, if true, strips every belief of
some status. `undermining_self_defeat` and `norm_self_defeat` prove what that shape delivers;
`undermining_needs_bridge` proves that without the bridge premise (the very premise critics
reject) nothing follows. A person who answers "determinism undermines knowledge" with "I already
believe nothing can be known" has *granted* the bridge; a compatibilist determinist would not.

### 2.6 Transcendental arguments and Stroud

- **Barry Stroud, "Transcendental Arguments"**, *Journal of Philosophy* 65 (1968), 241–256: a
  transcendental argument can at most show how we must *believe* things to be, not how they
  *are*, unless it relies on verificationism. Robert Stern distinguishes "modest" transcendental
  arguments (about belief or appearance) from "ambitious" ones (about the world)
  ([Stern, "A Plea for Modesty"](https://eprints.whiterose.ac.uk/id/eprint/81346/2/Erfurtpaperfinal.pdf);
  [Schüz, *Ergo*](https://journals.publishing.umich.edu/ergo/article/id/4652);
  [Pereboom, "Transcendental Arguments"](https://derkpereboom.philosophy.cornell.edu/files/2021/04/Transcendental-Arguments.pdf)).
- **Wittgenstein, *On Certainty***: doubt itself depends on some propositions being exempt from
  doubt; "a doubt that doubted everything would not be a doubt" (§§ 115, 341, 450)
  ([Springer, *Topoi*](https://link.springer.com/article/10.1007/s11245-022-09830-0)).
- **Augustine, *Contra Academicos*** III, the first systematic Christian reply to the Academics:
  some things are certain even for the skeptic, namely logical disjunctions ("there is one world
  or there is not") and how things appear ("this seems white to me"); later, *si fallor, sum*
  (*City of God* XI 26). Scholars treat these as precursors of the cogito
  ([Diggs, *Traditio* 1951](https://www.cambridge.org/core/journals/traditio/article/st-augustine-against-the-academicians/54E960D23444DD29A585321D9A3976E1);
  [Heil, *HTR* 1972](https://www.cambridge.org/core/journals/harvard-theological-review/article/augustines-attack-on-skepticism-the-contra-academicos/70CC9C8656197E6A04113969FDF835A8)).
  Augustine's two classes of certainties are exactly the two classes the formalization finds the
  hallucination premise cannot reach: necessary truths (`not_touched_of_necessary`) and true
  claims about one's own mind (`not_touched_of_internal`, `cogito_internal`).

### 2.7 The earlier Hume's-law project

`KERYGIUM/is-ought-theorem` proves, for any logic with a semantics of situations, that no valid
argument from premises settled by the non-moral facts makes a moral "ought" do work. The user
observed that "we could be hallucinating" has the same shape: same beliefs, different world. That
observation is correct, and the barrier carries over exactly, with "same non-moral facts" replaced
by "same mental state": `barrier` is the analogue of `HumesLaw.Barrier.master`,
`uncertainty_inherits` of `repair_needs_bridge`, `classification_arguments` of `classification`.
Two other methods were reused: readings of contested terms as explicit parameters (here the
standard of certainty and the indistinguishability relation), with a counterexample for each
hypothesis; and the axiom guard and English-sentence check scripts.

The transfer has a direction the user may not have expected: the barrier *supports* the skeptic's
restricted thesis. From premises about one's own mind, nothing one could be hallucinating about
follows (`barrier`), for every person, theist included. The barrier is not the source of the
results against the root position; those come from `master`. What the barrier does do for the
transcendental arguer is state exactly what must be shown (section 2.6 and
`precondition_iff_untouched`).

## 3. Sources (links as consulted)

- SEP, Ancient Skepticism: https://plato.stanford.edu/archives/sum2022/entries/skepticism-ancient/
- SEP, Sextus Empiricus: https://plato.stanford.edu/archives/spr2023/entries/sextus-empiricus/
- SEP, Philo of Larissa: https://plato.stanford.edu/entries/philo-larissa/
- SEP, Fitch's Paradox of Knowability: https://plato.stanford.edu/Entries/fitch-paradox/
- IEP, Ancient Greek Skepticism: https://iep.utm.edu/skepanci
- IEP, Knowledge Norms: https://iep.utm.edu/kn-norms/
- Mackie (1964), JSL review record: https://resolve-he.cambridge.org/core/journals/journal-of-symbolic-logic/article/j-l-mackie-selfrefutation-a-formal-analysis-the-philosophical-quarterly-st-andrews-vol-14-1964-pp-193203/3E3A4D0F31DC22E2C3DDC985E8A4B09A
- Castagnoli (2010), BMCR review: https://bmcr.brynmawr.edu/2011/2011.08.21
- Unger (1975): https://academic.oup.com/book/12462 ; https://philarchive.org/archive/STOUAF
- Burnyeat/Frede/Barnes: https://faculty.fiu.edu/~hauptli/SkepticismPresentationtoPhiSigmaTauPanelPartII.html ; https://doi.org/10.1017/S0068673500004375
- Machuca: https://ri.conicet.gov.ar/handle/11336/118025 ; https://philarchive.org/archive/MACPAT-9 ; https://ri.conicet.gov.ar/handle/11336/53085
- Elga: https://philsci-archive.pitt.edu/3702/
- Williamson on luminosity, replies: https://users.ox.ac.uk/~corp1468/Research_files/Are%20We%20Luminous_PPR.pdf ; https://sberker.scholars.harvard.edu/resource/pdf-0
- Concessive knowledge attributions: https://web.uvic.ca/~rysiew/Publications/Clarity.pdf ; https://dc2.philarchive.org/rec/LITCKA
- Lewis–Reichenbach: https://philsci-archive.pitt.edu/2611 ; https://link.springer.com/content/pdf/10.1007%2Fs10670-007-9089-3.pdf
- Lockie (2018), NDPR: https://ndpr.nd.edu/news/free-will-and-epistemology-a-defence-of-the-transcendental-argument-for-freedom/
- Plantinga, *Naturalism Defeated?*, NDPR: https://ndpr.nd.edu/news/naturalism-defeated-essays-on-plantinga-s-evolutionary-argument-against-naturalism/
- Stroud, Stern: https://eprints.whiterose.ac.uk/id/eprint/81346/2/Erfurtpaperfinal.pdf ; https://journals.publishing.umich.edu/ergo/article/id/4652
- Apel, Rähme: https://philarchive.org/archive/RHMPIF
- Augustine, *Contra Academicos*: https://www.cambridge.org/core/journals/traditio/article/st-augustine-against-the-academicians/54E960D23444DD29A585321D9A3976E1
- Wittgenstein, *On Certainty*: https://link.springer.com/article/10.1007/s11245-022-09830-0
