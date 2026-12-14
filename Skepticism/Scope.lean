/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Core

/-!
# What the hallucination premise reaches, and the restricted thesis

"We could be hallucinating" is a claim of a definite shape: some situation that is the same
from the inside makes a given claim false. This file maps exactly which claims that premise
reaches, proves that the restricted thesis it supports is true by definition (so it survives
every self-refutation charge), and proves what holding it costs.

The barrier theorem here is the analogue of the "master" theorem of the author's earlier Hume's
law project (`KERYGIUM/is-ought-theorem`, `HumesLaw.Barrier.master`), with "same non-moral facts"
replaced by "same mental state": from premises about one's own mind, no valid argument reaches a
claim one could be hallucinating about. It is re-proved here rather than imported; the proof is
three lines.

## Main results

* `not_touched_of_internal`, `not_touched_of_necessary`: the hallucination premise never reaches
  a true claim about one's own mind, nor a necessary truth.
* `cannotKnow_not_touched_of_true`: in particular it never reaches the root thesis itself.
* `restricted_thesis_true_internal`, `restricted_thesis_true_infallible`: on both readings,
  "nothing one could be hallucinating about is known for certain" is true in every situation.
* `knowsNothing_iff_all_touched`, `cannotKnow_iff_all_touched`: "I know nothing for certain" is
  true of a person exactly when every claim they believe is one they could be hallucinating
  about; so such a person holds no true belief about their own mind and no necessary truth
  (`knowsNothing_no_true_inner_belief`, `knowsNothing_no_necessary_belief`).
* `barrier`: from true premises about one's own mind, no valid argument reaches a claim one
  could be hallucinating about.
* `uncertainty_inherits`, `classification_arguments`: every valid argument for a claim one could
  be hallucinating about has a premise one could be hallucinating about.
* `report_excludes_nothing`, `report_does_not_entail`: "I believe p" is compatible with "not p"
  whenever one could be hallucinating about p.
* `attitude_independent`: weakening "I know" to "I believe" removes no contradiction among the
  contents believed.
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-! ## The reach of the hallucination premise -/

/-- The hallucination premise never reaches a true claim about one's own mind. -/
theorem not_touched_of_internal {ψ : Claim F} (hψ : Internal ψ) {w : F.Sit} (ht : ψ w) :
    ¬ Touched ψ w :=
  fun ⟨v, hv, hn⟩ => hn ((hψ w v hv).mp ht)

/-- The hallucination premise never reaches a necessary truth. -/
theorem not_touched_of_necessary {φ : Claim F} (hφ : Necessary φ) (w : F.Sit) :
    ¬ Touched φ w :=
  fun ⟨v, _, hn⟩ => hn (hφ v)

/-- The hallucination premise never reaches "nothing can be known for certain", if that thesis
is true. So it cannot be the reason to doubt it. -/
theorem cannotKnow_not_touched_of_true {C : Standard F} {P : F.Sit → Prop} {w : F.Sit}
    (h : CannotKnow C P w) : ¬ Touched (CannotKnow C P) w :=
  not_touched_of_necessary (cannotKnow_necessary_of_true h) w

/-- On the hallucination reading, whoever could be hallucinating about a claim does not know it
with certainty. -/
theorem touched_not_known_internal {φ : Claim F} {w : F.Sit} (h : Touched φ w) :
    ¬ Knows internalCert φ w :=
  fun hk => let ⟨v, hv, hn⟩ := h; hn (hk.2.2 v hv)

/-- On the infallibility reading, whoever believes a claim they could be hallucinating about does
not know it with certainty: in the hallucination they believe it, and it is false. -/
theorem touched_not_known_infallible {φ : Claim F} {w : F.Sit} (h : Touched φ w) :
    ¬ Knows infallibleCert φ w := by
  rintro ⟨_, hb, hc⟩
  obtain ⟨v, hv, hn⟩ := h
  exact hn (hc v ((believes_internal φ w v hv).mp hb))

/-- **The restricted thesis is true by definition (hallucination reading).** In every situation,
nothing one could be hallucinating about is known with certainty. -/
theorem restricted_thesis_true_internal (w : F.Sit) :
    KnowsNothingTouched (internalCert (F := F)) w :=
  fun _ ht => touched_not_known_internal ht

/-- **The restricted thesis is true by definition (infallibility reading).** -/
theorem restricted_thesis_true_infallible (w : F.Sit) :
    KnowsNothingTouched (infallibleCert (F := F)) w :=
  fun _ ht => touched_not_known_infallible ht

/-- The restricted thesis exempts itself: it does not rule out that it is itself known. On the
hallucination reading, whoever believes it knows it with certainty. -/
theorem restricted_thesis_known {w : F.Sit}
    (hb : Believes (KnowsNothingTouched (internalCert (F := F))) w) :
    Knows internalCert (KnowsNothingTouched internalCert) w :=
  ⟨restricted_thesis_true_internal w, hb,
    internalCert_countsNecessary _ restricted_thesis_true_internal w⟩

/-! ## What it takes for "I know nothing for certain" to be true of a person -/

/-- **"I know nothing for certain" is true of a person exactly when every claim they believe is
one they could be hallucinating about** (hallucination reading). -/
theorem knowsNothing_iff_all_touched {w : F.Sit} :
    KnowsNothing (internalCert (F := F)) w ↔ ∀ φ, Believes φ w → Touched φ w := by
  constructor
  · intro h φ hb
    apply Classical.byContradiction
    intro hnt
    have hc : internalCert φ w := internalCert_iff_not_touched.mpr hnt
    exact h φ ⟨internalCert_true hc, hb, hc⟩
  · intro h φ hk
    exact touched_not_known_internal (h φ hk.2.1) hk

/-- **"Nothing can be known for certain" is true exactly when, in every situation counted as
possible, every claim the person believes is one they could be hallucinating about.** -/
theorem cannotKnow_iff_all_touched {P : F.Sit → Prop} {w : F.Sit} :
    CannotKnow (internalCert (F := F)) P w ↔ ∀ u, P u → ∀ φ, Believes φ u → Touched φ u :=
  ⟨fun h u hu => knowsNothing_iff_all_touched.mp (h u hu),
    fun h u hu => knowsNothing_iff_all_touched.mpr (h u hu)⟩

/-- A person of whom "I know nothing for certain" is true holds no true belief about their own
mind. -/
theorem knowsNothing_no_true_inner_belief {w : F.Sit}
    (h : KnowsNothing (internalCert (F := F)) w) {ψ : Claim F} (hψ : Internal ψ) (ht : ψ w) :
    ¬ Believes ψ w :=
  fun hb => not_touched_of_internal hψ ht (knowsNothing_iff_all_touched.mp h ψ hb)

/-- A person of whom "I know nothing for certain" is true holds no necessary truth. -/
theorem knowsNothing_no_necessary_belief {w : F.Sit}
    (h : KnowsNothing (internalCert (F := F)) w) {φ : Claim F} (hφ : Necessary φ) :
    ¬ Believes φ w :=
  fun hb => not_touched_of_necessary hφ w (knowsNothing_iff_all_touched.mp h φ hb)

/-! ## The barrier: from one's own mind to the world -/

/-- On the hallucination reading, certainty is closed under valid argument: if every premise is
certain, so is the conclusion. -/
theorem certain_of_valid {Γ : Claim F → Prop} {φ : Claim F} (hv : Valid Γ φ) {w : F.Sit}
    (hc : ∀ γ, Γ γ → internalCert γ w) : internalCert φ w :=
  fun v hwv => hv v (fun γ hγ => hc γ hγ v hwv)

/-- **Barrier.** From true premises about one's own mind, no valid argument reaches a claim one
could be hallucinating about. -/
theorem barrier {Γ : Claim F → Prop} {φ : Claim F} (hv : Valid Γ φ)
    (hint : ∀ γ, Γ γ → Internal γ) {w : F.Sit} (htrue : ∀ γ, Γ γ → γ w) :
    ¬ Touched φ w :=
  fun ⟨v, hwv, hn⟩ =>
    hn (certain_of_valid hv (fun γ hγ => internal_certain (hint γ hγ) (htrue γ hγ)) v hwv)

/-- **Uncertainty is inherited.** Every valid argument for a claim one could be hallucinating
about has a premise one could be hallucinating about. -/
theorem uncertainty_inherits {Γ : Claim F → Prop} {φ : Claim F} (hv : Valid Γ φ) {w : F.Sit}
    (ht : Touched φ w) : ∃ γ, Γ γ ∧ Touched γ w := by
  apply Classical.byContradiction
  intro h
  apply internalCert_iff_not_touched.mp _ ht
  apply certain_of_valid hv
  intro γ hγ
  exact internalCert_iff_not_touched.mpr (fun hγt => h ⟨γ, hγ, hγt⟩)

/-- **Classification of arguments for claims about the world.** Every argument has a premise one
could be hallucinating about, or is invalid, or has a conclusion one could not be hallucinating
about. -/
theorem classification_arguments (Γ : Claim F → Prop) (φ : Claim F) (w : F.Sit) :
    (∃ γ, Γ γ ∧ Touched γ w) ∨ ¬ Valid Γ φ ∨ ¬ Touched φ w := by
  by_cases hv : Valid Γ φ
  · by_cases ht : Touched φ w
    · exact Or.inl (uncertainty_inherits hv ht)
    · exact Or.inr (Or.inr ht)
  · exact Or.inr (Or.inl hv)

/-! ## The content-shifting retreat: "I'm only reporting my belief" -/

/-- **A report excludes nothing.** If one could be hallucinating about p, then "I believe p" is
compatible with "not p": some situation makes both true. -/
theorem report_excludes_nothing {φ : Claim F} {w : F.Sit} (hb : Believes φ w)
    (ht : Touched φ w) : ∃ v, Believes φ v ∧ ¬ φ v := by
  obtain ⟨v, hv, hn⟩ := ht
  exact ⟨v, (believes_internal φ w v hv).mp hb, hn⟩

/-- If one could be hallucinating about p, "I believe p" does not imply p. -/
theorem report_does_not_entail {φ : Claim F} {w : F.Sit} (hb : Believes φ w)
    (ht : Touched φ w) : ¬ Valid (fun γ => γ = Believes φ) φ := by
  intro hv
  obtain ⟨v, hbv, hn⟩ := report_excludes_nothing hb ht
  exact hn (hv v (fun γ hγ => hγ ▸ hbv))

/-! ## The attitude-shifting retreat: "I don't know it, I just believe it" -/

/-- **Weakening the attitude removes no contradiction among contents.** If no possible situation
makes all the claims in Γ true, then whoever believes all of them believes something false;
it makes no difference whether they say they know them or merely believe them. -/
theorem attitude_independent {Γ : Claim F → Prop} (hinc : ¬ ∃ v, ∀ γ, Γ γ → γ v) {w : F.Sit}
    (hb : ∀ γ, Γ γ → Believes γ w) : ∃ γ, Γ γ ∧ Believes γ w ∧ ¬ γ w := by
  apply Classical.byContradiction
  intro h
  apply hinc
  refine ⟨w, fun γ hγ => ?_⟩
  apply Classical.byContradiction
  intro hn
  exact h ⟨γ, hγ, hb γ hγ, hn⟩

end Skepticism
