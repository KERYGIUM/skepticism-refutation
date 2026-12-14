# Translation table

Every definition the results depend on, next to its English sentence, followed by every main
theorem next to its English statement. The aim is that a reader who does not know Lean can check,
line by line, that the mathematics says what the English says. Lean checks the proofs. It cannot
check this table: that part is for a human.

Notation in the Lean column: `w`, `v`, `u` are situations; a claim `φ` is a function from
situations to true/false, so `φ w` means "φ is true in situation `w`"; `F.mind w` is the mental
state the person is in at `w`; `F.bel m φ` means "mental state `m` includes believing `φ`";
`∀ γ, Γ γ → γ w` means "every premise is true in `w`".

The English sentences in the first three tables appear word for word in the Lean doc comments
and in `docs/summary.md`; `scripts/check-english.sh` checks this.

## The setting (`Skepticism/Frame.lean`)

| Lean name | Lean (definition) | English |
|---|---|---|
| `Frame` | a type `Sit`, a type `Mind`, `mind : Sit → Mind`, `bel : Mind → (Sit → Prop) → Prop` | A frame consists of the possible situations, the mental states a person can be in, the mental state the person is in at each situation, and what each mental state believes. |
| `Claim F` | `F.Sit → Prop` | A claim is identified with the situations in which it is true. |
| `Believes φ` | `fun w => F.bel (F.mind w) φ` | The person believes a claim in a situation if the mental state the person is in there includes believing it. |
| `SameMind w v` | `F.mind v = F.mind w` | Two situations are indistinguishable from the inside if the person is in exactly the same mental state in both. |
| `Standard F` | `Claim F → Claim F` | A standard of certainty says, for each claim and situation, whether the claim is certain for the person in that situation. |
| `Knows C φ` | `fun w => φ w ∧ Believes φ w ∧ C φ w` | A person knows a claim with certainty if the claim is true, the person believes it, and it is certain for them. |
| `Necessary φ` | `∀ w, φ w` | A claim is necessary if it is true in every possible situation. |
| `CountsNecessaryCertain C` | `∀ φ, Necessary φ → ∀ w, C φ w` | A standard of certainty counts necessary truths as certain if every necessary claim is certain in every situation. |
| `internalCert` | `fun φ w => ∀ v, SameMind w v → φ v` | On the hallucination reading, a claim is certain for a person if no situation indistinguishable from the inside makes it false. |
| `infallibleCert` | `fun φ _ => ∀ v, Believes φ v → φ v` | On the infallibility reading, a claim is certain for a person if there is no possible situation in which they believe it and it is false. |
| `Touched φ w` | `∃ v, SameMind w v ∧ ¬ φ v` | A person could be hallucinating about a claim if some situation indistinguishable from the inside makes the claim false. |
| `Internal φ` | `∀ w v, SameMind w v → (φ w ↔ φ v)` | A claim is about the person's own mind if every two situations indistinguishable from the inside agree on it. |
| `Valid Γ φ` | `∀ w, (∀ γ, Γ γ → γ w) → φ w` | An argument is valid if no possible situation makes all of its premises true and its conclusion false. |
| `CannotKnow C P` | `fun _ => ∀ u, P u → ∀ φ, ¬ Knows C φ u` (`CannotKnowAnything C`: `P` = every situation) | Nothing can be known for certain: in no possible situation does the person know any claim with certainty. |
| `KnowsNothing C` | `fun w => ∀ φ, ¬ Knows C φ w` | I know nothing for certain: here and now the person knows no claim with certainty. |
| `HasBelief` | `fun w => ∃ φ, Believes φ w` | The person has a belief: there is at least one claim the person believes. |
| `NoBeliefs` | `fun w => ¬ HasBelief w` | The person has no beliefs: there is no claim the person believes. |
| `SuspendsAll` (`Blocks`) | `fun w => ∀ φ, Suspends φ w` | The person suspends judgement on everything: for every claim, the person believes neither the claim nor its negation. |
| `SelfFalsifying T` (`Blocks`) | `∀ w, Believes T w → ¬ T w` | A claim is self-falsifying if the claim is false in every situation in which the person believes the claim. |
| `AllOrNothing T` (`Blocks`) | `∀ v w, T v ↔ T w` | A claim is all-or-nothing if the claim has the same truth value in every situation. |
| `KnowsNothingTouched C` | `fun w => ∀ φ, Touched φ w → ¬ Knows C φ w` | Nothing one could be hallucinating about is known: the person knows with certainty no claim they could be hallucinating about. |

## Properties of theses (`Skepticism/Core.lean`)

| Lean name | Lean (definition) | English |
|---|---|---|
| `SelfIncludingAt C T w` | `T w → ¬ Knows C T w` | A thesis includes itself if, when true, it rules out that it is itself known with certainty. |
| `SelfCertifyingAt C T w` | `T w → C T w` | A thesis certifies itself if, when true, it is certain. |
| `ClosedUnderMP w` | `∀ φ ψ, Believes (fun v => φ v → ψ v) w → Believes φ w → Believes ψ w` | A person's beliefs are closed under modus ponens if, whenever they believe 'if p then q' and believe p, they believe q. |

## Other definitions

| Lean name (file) | Lean (definition) | English |
|---|---|---|
| `relCert R` (`Luminosity`) | `fun φ w => ∀ v, R w v → φ v` | Relative to an indistinguishability relation, a claim is certain if every situation indistinguishable from the actual one makes it true. |
| `BeliefPreserving R` (`Luminosity`) | `∀ w v φ, R w v → (Believes φ w ↔ Believes φ v)` | A relation preserves beliefs if any two situations it relates agree on what the person believes. |
| `hyperbolicCert` (`Necessity`) | `fun _ _ => False` | On a hyperbolic standard, no claim is certain, not even a necessary one. |
| `probCert cr one` (`Probability`) | `fun φ w => cr (F.mind w) φ = one` | On the probability reading, a claim is certain for a person if their credence in it is the top value. |
| `Normalized cr one` (`Probability`) | `∀ m, cr m (fun _ => True) = one` | A credence function is normalized if in every mental state the claim that is true in every situation gets the top value. |
| `BottomImpossible cr zero` (`Probability`) | `∀ m, cr m (fun _ => False) = zero` | A credence function gives the impossible claim the bottom value if in every mental state the claim that is false in every situation gets that value. |
| `Suspends φ w` (`Pyrrhonism`) | `¬ Believes φ w ∧ ¬ Believes (fun v => ¬ φ v) w` | A person suspends judgement on a claim if they believe neither the claim nor its negation. |
| `Open φ w` (`Pyrrhonism`) | `(∃ v, SameMind w v ∧ φ v) ∧ (∃ v, SameMind w v ∧ ¬ φ v)` | A claim is left open by the person's mind if some situation indistinguishable from the inside makes it true and some makes it false. |
| `PyrrhonianAt w` (`Pyrrhonism`) | `∀ φ, Open φ w → Suspends φ w` | A person takes the Pyrrhonian stance if they suspend judgement on every claim their mind leaves open. |
| `Undermines T S` (`Undermining`) | `∀ w, T w → ∀ φ, ¬ S φ w` | A thesis undermines a status if, wherever it is true, no belief has that status. |
| `FollowsNorm S w` (`Undermining`) | `∀ φ, Believes φ w → S φ w` | A person follows the norm of a status if every belief they hold has that status. |
| `AppearsTo A X` (`Hedges`) | `fun w => A (F.mind w) X` | 'It appears to me that X': the mental state the person is in presents X as being so. |
| `MightBe X` (`Hedges`) | `fun w => ∃ v, SameMind w v ∧ X v` | 'For all I can tell, X might be true': some situation indistinguishable from the inside makes X true. |
| `DoubtfulGivenEvidence cr low X` (`Hedges`) | `fun w => low (cr (F.mind w) X)` | 'Given my evidence, X is doubtful': the person's credence in X, which is fixed by their mental state, is low. |
| `fallibleCert` (`Models`) | `fun _ _ => True` | On the fallibilist standard, every claim is certain enough: knowledge is simply true belief. |
| `LP.Accepted` (`Paraconsistent`) | `trueOnly ↦ True`, `both ↦ True`, `falseOnly ↦ False` | In LP, a claim is accepted if its value is true only or both. |

## Main theorems

| Lean name | Lean (statement, slightly abbreviated) | English |
|---|---|---|
| `master` | `SelfIncludingAt C T w → SelfCertifyingAt C T w → Believes T w → ¬ T w` | A thesis that includes itself and certifies itself is false wherever it is believed. |
| `classification` | `Believes T w → ¬ SelfIncludingAt C T w ∨ ¬ SelfCertifyingAt C T w ∨ ¬ T w` | Every believed thesis exempts itself, or fails to certify itself, or is false. |
| `no_fourth_bin` | `¬ (SelfIncludingAt C T w ∧ SelfCertifyingAt C T w ∧ Believes T w ∧ T w)` | No thesis includes itself, certifies itself, is believed and is true. |
| `believing_cannotKnow_false` | `CountsNecessaryCertain C → P w → Believes (CannotKnow C P) w → ¬ CannotKnow C P w` | On every standard of certainty that counts necessary truths as certain, whoever believes "nothing can be known for certain" believes something false. |
| `retreat_sentence_inconsistent` | `CountsNecessaryCertain C → P w → ¬ (CannotKnow C P w ∧ Believes (CannotKnow C P) w)` | "Nothing can be known for certain, and that is my belief" can never be true. |
| `believing_cannotKnow_false_internal`, `_infallible`, `_prob`, `_rel` | the same, for `internalCert`, `infallibleCert`, `probCert` (normalized), `relCert R` (any `R`) | The same on the hallucination, infallibility and probability readings and on every indistinguishability relation. |
| `knows_and`, `countsNecessaryCertain_and` | `Knows (C ∧ X) φ w ↔ Knows C φ w ∧ X φ w`; `CountsNecessaryCertain C → (∀ φ, Necessary φ → ∀ w, X φ w) → CountsNecessaryCertain (C ∧ X)` | A further condition on knowledge folds into the standard; the main result holds whenever necessary truths meet it. |
| `cannotKnow_false_if_believable` | `CountsNecessaryCertain C → (∃ u, P u ∧ Believes (CannotKnow C P) u) → ∀ w, ¬ CannotKnow C P w` | If the person could believe "nothing can be known for certain" in even one situation, it is false in every situation. |
| `cannotKnow_true_only_if_unbelievable` | `CountsNecessaryCertain C → CannotKnow C P w → ∀ u, P u → ¬ Believes (CannotKnow C P) u` | "Nothing can be known for certain" can be true of a person only if that person could not possibly believe it. |
| `believing_noBeliefs_false`, `noBeliefs_not_believed` | `Believes NoBeliefs w → ¬ NoBeliefs w`; `NoBeliefs w → ¬ Believes NoBeliefs w` | Believing "I have no beliefs" makes it false; whoever truly has none does not believe that. |
| `not_knows_cannotKnow`, `not_knows_knowsNothing` | `P w → ¬ Knows C (CannotKnow C P) w`; `¬ Knows C (KnowsNothing C) w` | On every standard, nobody knows with certainty that nothing can be known with certainty, or that they know nothing with certainty. |
| `believing_knowsNothing_false` | `Believes (KnowsNothing internalCert) w → ¬ KnowsNothing internalCert w` | On the hallucination reading, whoever believes "I know nothing for certain" believes something false. |
| `retreat_sentence_inconsistent_firstPerson` | `¬ (KnowsNothing internalCert w ∧ Believes (KnowsNothing internalCert) w)` | On the hallucination reading, "I know nothing for certain, and that is my belief" can never be true. |
| `equivalence_refutes` | `Equivalence R → BeliefPreserving R → Believes (KnowsNothing (relCert R)) w → ¬ KnowsNothing (relCert R) w` | With an equivalence relation that preserves beliefs, whoever believes "I know nothing for certain" believes something false. |
| `cogito_internal`, `cogito_infallible`, `cogito_relational` | `Believes HasBelief w → Knows C HasBelief w` | Whoever believes that they have a belief knows it with certainty (hallucination reading, infallibility reading, every relation that preserves beliefs). |
| `internal_true_believed_known` | `Internal ψ → ψ w → Believes ψ w → Knows internalCert ψ w` | On the hallucination reading, a true belief about one's own mind is known with certainty. |
| `retreat_known` | `Believes φ w → Believes (Believes φ) w → Knows internalCert (Believes φ) w` | On the hallucination reading, whoever believes p and believes that they believe p knows with certainty that they believe p. |
| `second_retreat_collapses` | `Believes (Believes φ) w → ¬ Knows internalCert (Believes φ) w → ¬ Believes φ w` | On the hallucination reading, whoever believes that they believe p but is not certain of it does not believe p. |
| `retreat_gives_cogito`, `retreat_refutes_infallible` | `ClosedUnderMP w → Believes (fun v => Believes T v → HasBelief v) w → Believes (Believes T) w → …` | "That is my belief", plus one modus ponens from a necessary truth, gives "I have a belief", which refutes "I know nothing for certain" on the infallibility reading. |
| `accepting_the_theorem` | `ClosedUnderMP w → Believes T w → Believes (Believes T) w → Believes (fun v => Believes T v → ¬ T v) w → Believes T w ∧ Believes (fun v => ¬ T v) w` | Whoever believes the thesis, that it is their belief, and the theorem's conclusion, and reasons by modus ponens, believes both the thesis and its negation. |
| `cannotKnow_belief_implies_negation` | `CountsNecessaryCertain C → ∀ w, Believes (CannotKnowAnything C) w → ¬ CannotKnowAnything C w` | Wherever "nothing can be known for certain" is believed, it is false. |
| `selfFalsifying_of_denies` | `(∀ w, Believes T w → Q w) → (∀ w, T w → ¬ Q w) → SelfFalsifying T` | A claim is false whenever believed if believing the claim supplies exactly what the claim denies. |
| `selfFalsifying_of_implies_noBeliefs` | `(∀ w, T w → NoBeliefs w) → SelfFalsifying T` | Every claim that implies "I believe nothing" is false whenever believed. |
| `noBeliefs_selfFalsifying`, `suspendsAll_selfFalsifying` | `SelfFalsifying NoBeliefs`; `SelfFalsifying SuspendsAll` | "I believe nothing" and "I suspend judgement on everything" are false whenever believed. |
| `mightBe_iff_of_internal`, `mightBe_iff_of_allOrNothing` | `Internal ψ → (MightBe ψ w ↔ ψ w)`; `AllOrNothing T → (MightBe T w ↔ T w)` | Adding "for all I can tell, … might be true" does not soften a claim about one's own mind or an all-or-nothing claim. |
| `mightBe_noBeliefs_selfFalsifying`, `mightBe_suspendsAll_selfFalsifying` | `SelfFalsifying (MightBe NoBeliefs)`; `SelfFalsifying (MightBe SuspendsAll)` | "For all I can tell, I might believe nothing" and "… might be suspending judgement on everything" are false whenever believed. |
| `allOrNothing_selfFalsifying`, `selfFalsifying_of_implies_cannotKnow` | `CountsNecessaryCertain C → AllOrNothing T → (∀ w, T w → ¬ Knows C T w) → SelfFalsifying T`; `… → (∀ w, T w → CannotKnowAnything C w) → SelfFalsifying T` | Every all-or-nothing claim that rules out its own being known for certain, or implies "nothing can be known for certain", is false whenever believed. |
| `cannotKnow_selfFalsifying`, `mightBe_cannotKnow_selfFalsifying` | `CountsNecessaryCertain C → SelfFalsifying (CannotKnowAnything C)`; `… → SelfFalsifying (MightBe (CannotKnowAnything C))` | "Nothing can be known for certain" and "for all I can tell, nothing might be knowable for certain" are false whenever believed. |
| `knowsNothing_selfFalsifying`, `mightBe_knowsNothing_selfFalsifying` | `SelfFalsifying (KnowsNothing internalCert)`; `SelfFalsifying (MightBe (KnowsNothing internalCert))` | "I know nothing for certain" and "for all I can tell, I might know nothing for certain" are false whenever believed (hallucination reading). |
| `unsure_unsure_known` | `Suspends (Suspends X) w → Believes (Suspends (Suspends X)) w → Knows internalCert (Suspends (Suspends X)) w` | "I'm unsure whether I'm unsure", held and true, is known for certain. |
| `believes_selfFalsifying_false_belief` | `SelfFalsifying T → Believes T w → ∃ φ, Believes φ w ∧ ¬ φ w` | Whoever believes a claim that is false whenever believed holds a false belief. |
| `report_excludes_nothing` | `Believes φ w → Touched φ w → ∃ v, Believes φ v ∧ ¬ φ v` | If one could be hallucinating about p, "I believe p" is compatible with "not p". |
| `attitude_independent` | `(¬ ∃ v, ∀ γ, Γ γ → γ v) → (∀ γ, Γ γ → Believes γ w) → ∃ γ, Γ γ ∧ Believes γ w ∧ ¬ γ w` | Whoever believes every member of a set of claims that cannot all be true believes something false. |
| `hedges_internal_for_every_claim` | `Internal (Believes X) ∧ Internal (Suspends X) ∧ Internal (AppearsTo A X) ∧ Internal (MightBe X) ∧ Internal (DoubtfulGivenEvidence cr low X)`, for every `X` | Whatever X is about, every hedge on X is a claim about the speaker's own mind. |
| `unsure_known`, `appears_known`, `mightBe_known`, `doubtful_known` | `H X w → Believes (H X) w → Knows internalCert (H X) w`, for each hedge `H` | Held and true, every hedge is known with certainty (hallucination reading). |
| `true_belief_about_self_refutes` | `Internal ψ → ψ w → Believes ψ w → ¬ KnowsNothing internalCert w ∧ ∀ P, P w → ¬ CannotKnow internalCert P w` | Whoever holds a true claim about their own mind knows something with certainty, so "nothing can be known for certain" is false. |
| `tiger_contrast` | in `tigerFrame`: `Touched tigersOrange (true, true)` and each hedge on `tigersOrange` is known with certainty there | The certainty comes from the hedge, not from X: X can stay uncertain while every hedge on it is known for certain. |
| `knowsNothing_iff_all_touched`, `cannotKnow_iff_all_touched` | `KnowsNothing internalCert w ↔ ∀ φ, Believes φ w → Touched φ w` | "I know nothing for certain" is true of a person exactly when every claim they believe is one they could be hallucinating about. |
| `knowsNothing_no_true_inner_belief`, `knowsNothing_no_necessary_belief` | `KnowsNothing internalCert w → Internal ψ → ψ w → ¬ Believes ψ w`; `… → Necessary φ → ¬ Believes φ w` | Such a person holds no true belief about their own mind and no necessary truth. |
| `worldOnly_knowsNothing` | in `worldOnlyFrame`: `HasBelief true ∧ KnowsNothing internalCert true` | A person can have beliefs about the world and still know nothing for certain. |
| `not_touched_of_necessary`, `not_touched_of_internal` | `Necessary φ → ¬ Touched φ w`; `Internal ψ → ψ w → ¬ Touched ψ w` | The hallucination premise never reaches a necessary truth or a true claim about one's own mind. |
| `restricted_thesis_true_internal`, `_infallible` | `∀ w, KnowsNothingTouched C w` | Nothing one could be hallucinating about is known with certainty, in every situation, by definition. |
| `barrier` | `Valid Γ φ → (∀ γ, Γ γ → Internal γ) → (∀ γ, Γ γ → γ w) → ¬ Touched φ w` | From true premises about one's own mind, no valid argument reaches a claim one could be hallucinating about. |
| `uncertainty_inherits` | `Valid Γ φ → Touched φ w → ∃ γ, Γ γ ∧ Touched γ w` | Every valid argument for a claim one could be hallucinating about has a premise one could be hallucinating about. |
| `restricted_compatible_with_fallible_knowledge` | a frame where `KnowsNothingTouched internalCert`, `Touched det`, `¬ Knows internalCert det` and `Knows fallibleCert det` all hold | The restricted thesis can be true while the person knows, in the fallibilist sense, the very claim it denies certainty to. |
| `hyperbolic_escape` | `Believes (CannotKnowAnything hyperbolicCert) () ∧ CannotKnowAnything hyperbolicCert ()` | On a standard by which not even necessary truths are certain, "nothing can be known for certain" can be believed truly. |
| `hyperbolic_thesis_true`, `hyperbolic_rules_out_nothing` | `CannotKnow hyperbolicCert P w` for every frame and `w`; `(∃ w, φ w) → ∃ w, φ w ∧ CannotKnow hyperbolicCert P w` | On a hyperbolic standard the thesis is true of everyone in every situation and rules out no way things could be. |
| `hyperbolic_ignores_error` | in `necFrame` every belief is known on both other readings, in `skepticFrame` a belief is false everywhere, and `KnowsNothing hyperbolicCert` holds in both | On a hyperbolic standard the verdict "knows nothing" is the same for someone who cannot be wrong and for someone who believes an impossibility. |
| `infallible_escape` | `Believes (KnowsNothing infallibleCert) true ∧ KnowsNothing infallibleCert true` (in `boolFrame`) | On the infallibility reading, "I know nothing for certain" can be believed truly. |
| `nonEquivalence_escape` | `Believes (KnowsNothing (relCert threeRel)) a ∧ KnowsNothing (relCert threeRel) a` | With a non-transitive indistinguishability relation, "I know nothing for certain" can be believed truly. |
| `infallible_report_not_known` | believing p and "I believe p" without `Knows infallibleCert (Believes p)` (in `reportFrame`) | On the infallibility reading, believing p and believing "I believe p" do not give certainty that one believes p. |
| `thesis_credence_extreme` | `Normalized cr one → BottomImpossible cr zero → cr m (CannotKnow C P) = one ∨ cr m (CannotKnow C P) = zero` | A coherent credence in "nothing can be known for certain" is the top value or the bottom value. |
| `lewis_weak`, `lewis_strong_fails` | `Normalized cr one → ∃ φ, ∀ x, probCert cr one φ x`; in `countFrame`, `¬ Necessary φ → ¬ probCert countCr 2 φ x` | With normalized credences something is certain; but there are credences under which nothing that is not necessary is certain. |
| `mixed_stance_inconsistent` | `PyrrhonianAt w → Believes φ w → Open φ w → False` | Suspending on everything one's mind leaves open while believing a claim it leaves open is impossible. |
| `urbane_pyrrhonian`, `rustic_pyrrhonian` | `∀ w, PyrrhonianAt w` in `urbaneFrame`, `rusticFrame` | The Pyrrhonian stance is consistent, with beliefs about appearances or with no beliefs. |
| `undermining_self_defeat`, `norm_self_defeat` | `Undermines T S → S T w → ¬ T w`; `Undermines T S → FollowsNorm S w → Believes T w → ¬ T w` | A belief with a status, in a thesis that undermines that status, is a belief in a falsehood. |
| `undermining_needs_bridge` | a frame where `T` is true and believed, every belief has status `S`, and `¬ Undermines T S` | Without the premise that the thesis undermines the status, nothing follows. |
| `knowledge_norm_excludes_thesis` | `FollowsNorm (Knows C) w → ¬ Believes (KnowsNothing C) w` | Whoever believes only what they know with certainty cannot believe "I know nothing for certain". |
| `lp_denial_compatible`, `lp_exclusion_iff` | `∃ x : LP, x.Accepted ∧ x.neg.Accepted`; `(x.neg.Accepted → ¬ x.Accepted) ↔ x ≠ .both` | In LP a claim and its negation can both be accepted; a denial excludes only where the value is not "both". |
