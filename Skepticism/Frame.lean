/-
Copyright (c) 2026. Released under the MIT license.
-/

/-!
# The setting

This file fixes the vocabulary of the whole project. It models only what the skeptic's own
words presuppose:

* possible **situations**;
* the **mental state** a person is in at each situation, and what each mental state believes;
* **claims**, each treated as nothing more than "true in this situation or not";
* a **standard of certainty** ("100%"), left as a parameter so that every reading of
  "certain" the skeptic might mean can be plugged in;
* **knowledge with certainty**: true belief that meets the standard. This is the skeptic's own
  definition of knowledge ("knowing = being 100% certain").

Every definition carries its plain-English sentence, word for word as it appears in the
summary (`docs/summary.md`) and in the translation table (`docs/translation-table.md`);
`scripts/check-english.sh` checks this.
-/

namespace Skepticism

universe u v

/-- English: “A frame consists of the possible situations, the mental states a person can be in,
the mental state the person is in at each situation, and what each mental state believes.” -/
structure Frame where
  /-- The possible situations. -/
  Sit  : Type u
  /-- The mental states the person can be in. -/
  Mind : Type v
  /-- The mental state the person is in at each situation. -/
  mind : Sit → Mind
  /-- `bel m φ`: being in mental state `m` includes believing the claim `φ`. -/
  bel  : Mind → (Sit → Prop) → Prop

/-- English: “A claim is identified with the situations in which it is true.” -/
abbrev Claim (F : Frame.{u, v}) : Type u := F.Sit → Prop

variable {F : Frame.{u, v}}

/-! ## Belief, indistinguishability, certainty, knowledge -/

/-- English: “The person believes a claim in a situation if the mental state the person is in
there includes believing it.” -/
def Believes (φ : Claim F) : Claim F := fun w => F.bel (F.mind w) φ

/-- English: “Two situations are indistinguishable from the inside if the person is in exactly
the same mental state in both.” -/
def SameMind (w v : F.Sit) : Prop := F.mind v = F.mind w

/-- English: “A standard of certainty says, for each claim and situation, whether the claim is
certain for the person in that situation.” -/
abbrev Standard (F : Frame.{u, v}) : Type u := Claim F → Claim F

/-- English: “A person knows a claim with certainty if the claim is true, the person believes
it, and it is certain for them.” -/
def Knows (C : Standard F) (φ : Claim F) : Claim F := fun w => φ w ∧ Believes φ w ∧ C φ w

/-- English: “A claim is necessary if it is true in every possible situation.” -/
def Necessary (φ : Claim F) : Prop := ∀ w, φ w

/-- English: “A standard of certainty counts necessary truths as certain if every necessary claim
is certain in every situation.” -/
def CountsNecessaryCertain (C : Standard F) : Prop := ∀ φ, Necessary φ → ∀ w, C φ w

/-! ## Two readings of "certain" -/

/-- **The hallucination reading.** English: “On the hallucination reading, a claim is certain
for a person if no situation indistinguishable from the inside makes it false.” This is the
reading behind "I can't rule out that we are hallucinating". -/
def internalCert : Standard F := fun φ w => ∀ v, SameMind w v → φ v

/-- **The infallibility reading.** English: “On the infallibility reading, a claim is certain
for a person if there is no possible situation in which they believe it and it is false.” This
is the reading behind "you could always be wrong". -/
def infallibleCert : Standard F := fun φ _ => ∀ v, Believes φ v → φ v

/-! ## Claims about one's own mind, and claims one could be hallucinating about -/

/-- English: “A person could be hallucinating about a claim if some situation indistinguishable
from the inside makes the claim false.” -/
def Touched (φ : Claim F) (w : F.Sit) : Prop := ∃ v, SameMind w v ∧ ¬ φ v

/-- English: “A claim is about the person's own mind if every two situations indistinguishable
from the inside agree on it.” -/
def Internal (φ : Claim F) : Prop := ∀ w v, SameMind w v → (φ w ↔ φ v)

/-- English: “An argument is valid if no possible situation makes all of its premises true and
its conclusion false.” (Stated positively: every situation that makes all premises true makes
the conclusion true.) Premises are given as a predicate on claims. -/
def Valid (Γ : Claim F → Prop) (φ : Claim F) : Prop := ∀ w, (∀ γ, Γ γ → γ w) → φ w

/-! ## The skeptical theses -/

/-- **The root thesis, "nothing can be known for certain".** English: “Nothing can be known for
certain: in no possible situation does the person know any claim with certainty.” The range
`P` says which situations count as possible for this "can"; `CannotKnowAnything` takes all of
them. -/
def CannotKnow (C : Standard F) (P : F.Sit → Prop) : Claim F :=
  fun _ => ∀ u, P u → ∀ φ, ¬ Knows C φ u

/-- "Nothing can be known for certain", with every situation in range. -/
def CannotKnowAnything (C : Standard F) : Claim F := CannotKnow C (fun _ => True)

/-- **The first-person, here-and-now thesis.** English: “I know nothing for certain: here and
now the person knows no claim with certainty.” -/
def KnowsNothing (C : Standard F) : Claim F := fun w => ∀ φ, ¬ Knows C φ w

/-- English: “The person has a belief: there is at least one claim the person believes.” -/
def HasBelief : Claim F := fun w => ∃ φ, Believes φ w

/-- **The restricted thesis.** English: “Nothing one could be hallucinating about is known: the
person knows with certainty no claim they could be hallucinating about.” -/
def KnowsNothingTouched (C : Standard F) : Claim F :=
  fun w => ∀ φ, Touched φ w → ¬ Knows C φ w

/-! ## Basic facts -/

theorem sameMind_refl (w : F.Sit) : SameMind w w := rfl

theorem sameMind_symm {w v : F.Sit} (h : SameMind w v) : SameMind v w := h.symm

theorem sameMind_trans {w v x : F.Sit} (h₁ : SameMind w v) (h₂ : SameMind v x) :
    SameMind w x := h₂.trans h₁

/-- Indistinguishability from the inside is an equivalence relation. -/
theorem sameMind_equivalence : Equivalence (SameMind (F := F)) where
  refl := sameMind_refl
  symm := sameMind_symm
  trans := sameMind_trans

/-- Knowledge with certainty is factive: what is known is true. -/
theorem Knows.true {C : Standard F} {φ : Claim F} {w : F.Sit} (h : Knows C φ w) : φ w := h.1

/-- Both readings count necessary truths as certain. -/
theorem internalCert_countsNecessary : CountsNecessaryCertain (internalCert (F := F)) :=
  fun _ h _ v _ => h v

theorem infallibleCert_countsNecessary : CountsNecessaryCertain (infallibleCert (F := F)) :=
  fun _ h _ v _ => h v

/-- What a person believes is a fact about their own mind. -/
theorem believes_internal (φ : Claim F) : Internal (Believes φ) := by
  intro w v h
  simp only [Believes, SameMind] at *
  rw [h]

/-- Having a belief is a fact about one's own mind. -/
theorem hasBelief_internal : Internal (HasBelief (F := F)) := by
  intro w v h
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (believes_internal φ w v h).mp hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, (believes_internal φ w v h).mpr hφ⟩

/-- On the hallucination reading, what is certain is true. -/
theorem internalCert_true {φ : Claim F} {w : F.Sit} (h : internalCert φ w) : φ w :=
  h w (sameMind_refl w)

/-- On the hallucination reading, a claim is certain exactly when one could not be hallucinating
about it. -/
theorem internalCert_iff_not_touched {φ : Claim F} {w : F.Sit} :
    internalCert φ w ↔ ¬ Touched φ w := by
  constructor
  · rintro h ⟨v, hv, hn⟩
    exact hn (h v hv)
  · intro h v hv
    apply Classical.byContradiction
    intro hn
    exact h ⟨v, hv, hn⟩

/-- On the hallucination reading, whether a claim is certain is itself a fact about one's own
mind. -/
theorem internalCert_internal (φ : Claim F) : Internal (internalCert φ) := by
  intro w v h
  constructor
  · intro hc x hx
    exact hc x (sameMind_trans h hx)
  · intro hc x hx
    exact hc x (sameMind_trans (sameMind_symm h) hx)

/-- On the hallucination reading, whether a claim is known with certainty is a fact about one's
own mind. -/
theorem knows_internalCert_internal (φ : Claim F) : Internal (Knows internalCert φ) := by
  intro w v h
  constructor
  · rintro ⟨_, hb, hc⟩
    have hc' := (internalCert_internal φ w v h).mp hc
    exact ⟨internalCert_true hc', (believes_internal φ w v h).mp hb, hc'⟩
  · rintro ⟨_, hb, hc⟩
    have hc' := (internalCert_internal φ w v h).mpr hc
    exact ⟨internalCert_true hc', (believes_internal φ w v h).mpr hb, hc'⟩

/-- On the hallucination reading, a true claim about one's own mind is certain. -/
theorem internal_certain {ψ : Claim F} (hψ : Internal ψ) {w : F.Sit} (ht : ψ w) :
    internalCert ψ w :=
  fun v hv => (hψ w v hv).mp ht

end Skepticism
