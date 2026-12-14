/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Hedges

/-!
# Building blocks: a ladder of self-falsifying claims

One rule generates every result in this file (`selfFalsifying_of_denies`): if believing a claim
guarantees some fact, and the claim rules that fact out, then the claim is false whenever it is
believed. The rungs of the ladder differ only in which facts believing is known to guarantee.

* **Rung 0 (no conditions).** Believing any claim guarantees having a belief. So every claim that
  implies "I believe nothing" is false whenever believed (`selfFalsifying_of_implies_noBeliefs`):
  "I believe nothing" (`noBeliefs_selfFalsifying`), "I suspend judgement on everything"
  (`suspendsAll_selfFalsifying`).
* **Rung 0, with the meaning of "for all I can tell".** For a claim about one's own mind, "for all
  I can tell, the claim might be true" is true exactly when the claim is true
  (`mightBe_iff_of_internal`). So adding "might" does not soften such a claim: "for all I can tell,
  I might believe nothing" is false whenever believed (`mightBe_noBeliefs_selfFalsifying`), and so
  is "for all I can tell, I might be suspending judgement on everything"
  (`mightBe_suspendsAll_selfFalsifying`).
* **Rung 1 (knowing for certain means believing something true that is certain for you; anything
  that cannot possibly be false is certain).** Every all-or-nothing claim that rules out its own
  being known for certain is false whenever believed (`allOrNothing_selfFalsifying`). So is every
  all-or-nothing claim that implies "nothing can be known for certain"
  (`selfFalsifying_of_implies_cannotKnow`): that claim itself (`cannotKnow_selfFalsifying`), and
  "for all I can tell, nothing might be knowable for certain" (`mightBe_cannotKnow_selfFalsifying`),
  because "might" does not soften all-or-nothing claims either (`mightBe_iff_of_allOrNothing`).
  Whoever believes a self-falsifying claim holds a false belief
  (`believes_selfFalsifying_false_belief`).
* **Rung 2 (adds: any true fact about your own mind is certain for you).** "I know nothing for
  certain" is false whenever believed (`knowsNothing_selfFalsifying`), and so is "for all I can
  tell, I might know nothing for certain" (`mightBe_knowsNothing_selfFalsifying`). Reports about
  one's own mind, at every level of nesting ("I'm unsure whether I'm unsure"), are known for
  certain when held truly (`unsure_unsure_known`, from `unsure_known`, which holds for every claim).
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-- English: “A claim is self-falsifying if the claim is false in every situation in which the
person believes the claim.” -/
def SelfFalsifying (T : Claim F) : Prop := ∀ w, Believes T w → ¬ T w

/-- English: “A claim is all-or-nothing if the claim has the same truth value in every
situation.” -/
def AllOrNothing (T : Claim F) : Prop := ∀ v w, T v ↔ T w

/-- English: “The person suspends judgement on everything: for every claim, the person believes
neither the claim nor its negation.” -/
def SuspendsAll : Claim F := fun w => ∀ φ, Suspends φ w

/-! ## The generating rule -/

/-- **The generating rule.** If believing a claim guarantees some fact, and the claim rules that
fact out, then the claim is false whenever it is believed. -/
theorem selfFalsifying_of_denies {T Q : Claim F} (hguar : ∀ w, Believes T w → Q w)
    (hden : ∀ w, T w → ¬ Q w) : SelfFalsifying T :=
  fun w hb ht => hden w ht (hguar w hb)

/-- Whoever believes a self-falsifying claim holds a false belief. -/
theorem believes_selfFalsifying_false_belief {T : Claim F} (hT : SelfFalsifying T) {w : F.Sit}
    (hb : Believes T w) : ∃ φ : Claim F, Believes φ w ∧ ¬ φ w :=
  ⟨T, hb, hT w hb⟩

/-! ## Rung 0: no conditions -/

/-- Believing any claim guarantees having a belief. -/
theorem believing_gives_belief {T : Claim F} {w : F.Sit} (h : Believes T w) : HasBelief w :=
  ⟨T, h⟩

/-- **Every claim that implies "I believe nothing" is false whenever believed.** -/
theorem selfFalsifying_of_implies_noBeliefs {T : Claim F} (h : ∀ w, T w → NoBeliefs w) :
    SelfFalsifying T :=
  selfFalsifying_of_denies (fun _ hb => believing_gives_belief hb) h

/-- **"I believe nothing" is false whenever believed.** -/
theorem noBeliefs_selfFalsifying : SelfFalsifying (NoBeliefs (F := F)) :=
  selfFalsifying_of_implies_noBeliefs (fun _ h => h)

/-- Suspending judgement on everything implies believing nothing. -/
theorem suspendsAll_implies_noBeliefs {w : F.Sit} (h : SuspendsAll w) : NoBeliefs w :=
  fun ⟨φ, hφ⟩ => (h φ).1 hφ

/-- **"I suspend judgement on everything" is false whenever believed.** -/
theorem suspendsAll_selfFalsifying : SelfFalsifying (SuspendsAll (F := F)) :=
  selfFalsifying_of_implies_noBeliefs (fun _ h => suspendsAll_implies_noBeliefs h)

/-! ## "For all I can tell" does not soften claims about one's own mind -/

/-- **For a claim about one's own mind, "for all I can tell, the claim might be true" is true
exactly when the claim is true.** -/
theorem mightBe_iff_of_internal {ψ : Claim F} (hψ : Internal ψ) (w : F.Sit) :
    MightBe ψ w ↔ ψ w :=
  ⟨fun ⟨v, hv, h⟩ => (hψ w v hv).mpr h, fun h => ⟨w, sameMind_refl w, h⟩⟩

/-- "I believe nothing" is a claim about one's own mind. -/
theorem noBeliefs_internal : Internal (NoBeliefs (F := F)) := by
  intro w v h
  have h' := hasBelief_internal w v h
  exact ⟨fun hn hv => hn (h'.mpr hv), fun hn hw => hn (h'.mp hw)⟩

/-- "I suspend judgement on everything" is a claim about one's own mind. -/
theorem suspendsAll_internal : Internal (SuspendsAll (F := F)) := by
  intro w v h
  exact ⟨fun hs φ => (suspends_internal φ w v h).mp (hs φ),
    fun hs φ => (suspends_internal φ w v h).mpr (hs φ)⟩

/-- **"For all I can tell, I might believe nothing" is false whenever believed.** -/
theorem mightBe_noBeliefs_selfFalsifying : SelfFalsifying (MightBe (NoBeliefs (F := F))) :=
  selfFalsifying_of_implies_noBeliefs
    (fun w h => (mightBe_iff_of_internal noBeliefs_internal w).mp h)

/-- **"For all I can tell, I might be suspending judgement on everything" is false whenever
believed.** -/
theorem mightBe_suspendsAll_selfFalsifying : SelfFalsifying (MightBe (SuspendsAll (F := F))) :=
  selfFalsifying_of_implies_noBeliefs
    (fun w h => suspendsAll_implies_noBeliefs ((mightBe_iff_of_internal suspendsAll_internal w).mp h))

/-! ## Rung 1: knowing for certain, and logic counted as certain -/

/-- "Nothing can be known for certain" is all-or-nothing. -/
theorem cannotKnow_allOrNothing (C : Standard F) (P : F.Sit → Prop) :
    AllOrNothing (CannotKnow C P) :=
  fun _ _ => Iff.rfl

/-- **For an all-or-nothing claim, "for all I can tell, the claim might be true" is true exactly
when the claim is true.** -/
theorem mightBe_iff_of_allOrNothing {T : Claim F} (hT : AllOrNothing T) (w : F.Sit) :
    MightBe T w ↔ T w :=
  ⟨fun ⟨v, _, h⟩ => (hT v w).mp h, fun h => ⟨w, sameMind_refl w, h⟩⟩

/-- "For all I can tell, the claim might be true", said of an all-or-nothing claim, is itself
all-or-nothing. -/
theorem mightBe_allOrNothing {T : Claim F} (hT : AllOrNothing T) : AllOrNothing (MightBe T) :=
  fun v w => (mightBe_iff_of_allOrNothing hT v).trans
    ((hT v w).trans (mightBe_iff_of_allOrNothing hT w).symm)

/-- On every standard that counts necessary truths as certain, an all-or-nothing claim is certain
whenever it is true. -/
theorem allOrNothing_selfCertifying {C : Standard F} (hC : CountsNecessaryCertain C)
    {T : Claim F} (hT : AllOrNothing T) (w : F.Sit) : SelfCertifyingAt C T w :=
  fun h => hC T (fun v => (hT v w).mpr h) w

/-- **Every all-or-nothing claim that rules out its own being known for certain is false whenever
believed**, on every standard that counts necessary truths as certain. -/
theorem allOrNothing_selfFalsifying {C : Standard F} (hC : CountsNecessaryCertain C)
    {T : Claim F} (hT : AllOrNothing T) (hinc : ∀ w, T w → ¬ Knows C T w) :
    SelfFalsifying T :=
  fun w hb => master (hinc w) (allOrNothing_selfCertifying hC hT w) hb

/-- **Every all-or-nothing claim that implies "nothing can be known for certain" is false whenever
believed**, on every standard that counts necessary truths as certain. -/
theorem selfFalsifying_of_implies_cannotKnow {C : Standard F} (hC : CountsNecessaryCertain C)
    {T : Claim F} (hT : AllOrNothing T) (h : ∀ w, T w → CannotKnowAnything C w) :
    SelfFalsifying T :=
  allOrNothing_selfFalsifying hC hT (fun w ht hk => h w ht w trivial T hk)

/-- **"Nothing can be known for certain" is false whenever believed.** -/
theorem cannotKnow_selfFalsifying {C : Standard F} (hC : CountsNecessaryCertain C) :
    SelfFalsifying (CannotKnowAnything C) :=
  selfFalsifying_of_implies_cannotKnow hC (cannotKnow_allOrNothing C _) (fun _ h => h)

/-- **"For all I can tell, nothing might be knowable for certain" is false whenever believed.** -/
theorem mightBe_cannotKnow_selfFalsifying {C : Standard F} (hC : CountsNecessaryCertain C) :
    SelfFalsifying (MightBe (CannotKnowAnything C)) :=
  selfFalsifying_of_implies_cannotKnow hC (mightBe_allOrNothing (cannotKnow_allOrNothing C _))
    (fun w h => (mightBe_iff_of_allOrNothing (cannotKnow_allOrNothing C _) w).mp h)

/-! ## Rung 2: any true fact about your own mind is certain for you -/

/-- **"I know nothing for certain" is false whenever believed** (hallucination reading). -/
theorem knowsNothing_selfFalsifying : SelfFalsifying (KnowsNothing (internalCert (F := F))) :=
  fun _ hb => believing_knowsNothing_false hb

/-- **"For all I can tell, I might know nothing for certain" is false whenever believed**
(hallucination reading). -/
theorem mightBe_knowsNothing_selfFalsifying :
    SelfFalsifying (MightBe (KnowsNothing (internalCert (F := F)))) := by
  intro w hb hm
  have hk : KnowsNothing internalCert w := (mightBe_iff_of_internal knowsNothing_internal w).mp hm
  exact hk _ (internal_true_believed_known (mightBe_internal _) hm hb)

/-- **"I'm unsure whether I'm unsure", held and true, is known for certain** (hallucination
reading). The same holds at every level of nesting, because `unsure_known` holds for every
claim, including claims of the form "I'm unsure whether …". -/
theorem unsure_unsure_known {X : Claim F} {w : F.Sit} (ht : Suspends (Suspends X) w)
    (hb : Believes (Suspends (Suspends X)) w) :
    Knows internalCert (Suspends (Suspends X)) w :=
  unsure_known ht hb

end Skepticism
