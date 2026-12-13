/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Probability

/-!
# The Pyrrhonian escape route

The Pyrrhonist (Sextus Empiricus) does not hold "nothing can be known"; he suspends judgement on
every non-evident matter, including that one, and reports only how things appear to him. This
file shows that this position is consistent and escapes the master theorem, and proves what it
costs: it forbids believing any claim one's own mind leaves open. The "mixed" stance (Pyrrhonian
when challenged, believing claims about the world otherwise) is a contradiction.

## Main results

* `internal_not_open`: claims about one's own mind are never left open by it. So suspending on
  everything left open permits believing reports of appearances.
* `open_of_touched`: a true claim one could be hallucinating about is left open.
* `pyrrhonist_no_open_belief`: the Pyrrhonian stance forbids believing any claim left open.
* `mixed_stance_inconsistent`: the Pyrrhonian stance, plus believing a claim left open, is a
  contradiction.
* Consistency: `urbane_pyrrhonian`, `urbane_knows_appearance`, `urbane_suspends_thesis` (a
  Pyrrhonist who believes appearances is consistent, knows the appearances with certainty, and
  suspends on the skeptical thesis); `rustic_pyrrhonian`, `rustic_cannotKnow` (a Pyrrhonist with
  no beliefs at all is consistent, and for him "nothing can be known for certain" is true and
  not believed).
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-- English: “A person suspends judgement on a claim if they believe neither the claim nor its
negation.” -/
def Suspends (φ : Claim F) (w : F.Sit) : Prop :=
  ¬ Believes φ w ∧ ¬ Believes (fun v => ¬ φ v) w

/-- English: “A claim is left open by the person's mind if some situation indistinguishable from
the inside makes it true and some makes it false.” -/
def Open (φ : Claim F) (w : F.Sit) : Prop :=
  (∃ v, SameMind w v ∧ φ v) ∧ (∃ v, SameMind w v ∧ ¬ φ v)

/-- English: “A person takes the Pyrrhonian stance if they suspend judgement on every claim their
mind leaves open.” -/
def PyrrhonianAt (w : F.Sit) : Prop := ∀ φ : Claim F, Open φ w → Suspends φ w

/-- Claims about one's own mind are never left open by it. -/
theorem internal_not_open {ψ : Claim F} (hψ : Internal ψ) (w : F.Sit) : ¬ Open ψ w := by
  rintro ⟨⟨v, hv, hψv⟩, ⟨x, hx, hψx⟩⟩
  exact hψx ((hψ v x (sameMind_trans (sameMind_symm hv) hx)).mp hψv)

/-- A true claim one could be hallucinating about is left open. -/
theorem open_of_touched {φ : Claim F} {w : F.Sit} (ht : φ w) (htouch : Touched φ w) :
    Open φ w :=
  ⟨⟨w, sameMind_refl w, ht⟩, htouch⟩

/-- The Pyrrhonian stance forbids believing any claim the mind leaves open. -/
theorem pyrrhonist_no_open_belief {φ : Claim F} {w : F.Sit} (hp : PyrrhonianAt w)
    (ho : Open φ w) : ¬ Believes φ w :=
  (hp φ ho).1

/-- **The mixed stance is a contradiction.** Suspending on everything one's mind leaves open,
while believing a claim it leaves open, is impossible. -/
theorem mixed_stance_inconsistent {φ : Claim F} {w : F.Sit} (hp : PyrrhonianAt w)
    (hb : Believes φ w) (ho : Open φ w) : False :=
  pyrrhonist_no_open_belief hp ho hb

/-- In particular: suspending on everything left open, believing a claim, and granting that it
is true but one could be hallucinating about it, is impossible. -/
theorem mixed_stance_inconsistent' {φ : Claim F} {w : F.Sit} (hp : PyrrhonianAt w)
    (hb : Believes φ w) (ht : φ w) (htouch : Touched φ w) : False :=
  mixed_stance_inconsistent hp hb (open_of_touched ht htouch)

/-! ## The urbane Pyrrhonist: believes how things appear, nothing more -/

/-- Situations are pairs (how things appear, how the world is). The mental state is how things
appear. In the mental state `true` the person believes exactly the claim "it appears so". -/
def urbaneFrame : Frame.{0, 0} where
  Sit := Bool × Bool
  Mind := Bool
  mind := Prod.fst
  bel := fun m φ => m = true ∧ ∀ s, φ s ↔ s.1 = true

/-- "It appears so": a claim about the person's own mind. -/
def appears : Claim urbaneFrame := fun s => s.1 = true

/-- "The world is so": a claim about the world. -/
def worldIsSo : Claim urbaneFrame := fun s => s.2 = true

theorem appears_internal : Internal appears := by
  intro w v h
  simp only [appears]
  show w.1 = true ↔ v.1 = true
  have h' : v.1 = w.1 := h
  rw [h']

theorem urbane_believes_iff {φ : Claim urbaneFrame} {w : urbaneFrame.Sit} :
    Believes φ w ↔ w.1 = true ∧ ∀ s, φ s ↔ appears s := Iff.rfl

/-- **The urbane Pyrrhonist is consistent**: in every situation, he suspends on everything his
mind leaves open. -/
theorem urbane_pyrrhonian (w : urbaneFrame.Sit) : PyrrhonianAt w := by
  intro φ ho
  constructor
  · rintro ⟨_, hφ⟩
    have hint : Internal φ := by
      intro x y hxy
      rw [hφ x, hφ y]
      exact appears_internal x y hxy
    exact internal_not_open hint w ho
  · rintro ⟨_, hφ⟩
    have hint : Internal (fun v => ¬ φ v) := by
      intro x y hxy
      rw [hφ x, hφ y]
      exact appears_internal x y hxy
    apply internal_not_open hint w
    obtain ⟨⟨v, hv, hφv⟩, ⟨x, hx, hφx⟩⟩ := ho
    exact ⟨⟨x, hx, hφx⟩, ⟨v, hv, fun h => h hφv⟩⟩

/-- The urbane Pyrrhonist knows with certainty how things appear to him. -/
theorem urbane_knows_appearance (b : Bool) :
    Knows (F := urbaneFrame) internalCert appears (true, b) :=
  internal_true_believed_known appears_internal rfl ⟨rfl, fun _ => Iff.rfl⟩

/-- So "I know nothing for certain" is false of him; he does not hold it. -/
theorem urbane_not_knowsNothing (b : Bool) :
    ¬ KnowsNothing (F := urbaneFrame) internalCert (true, b) :=
  fun h => h _ (urbane_knows_appearance b)

/-- The urbane Pyrrhonist suspends on how the world is, which his mind leaves open. -/
theorem urbane_suspends_world (w : urbaneFrame.Sit) :
    Open worldIsSo w ∧ Suspends worldIsSo w := by
  have ho : Open worldIsSo w :=
    ⟨⟨(w.1, true), rfl, rfl⟩, ⟨(w.1, false), rfl, Bool.noConfusion⟩⟩
  exact ⟨ho, urbane_pyrrhonian w _ ho⟩

/-- In this frame "nothing can be known for certain" is false everywhere. -/
theorem urbane_cannotKnow_false (w : urbaneFrame.Sit) :
    ¬ CannotKnowAnything (F := urbaneFrame) internalCert w :=
  fun h => h (true, false) trivial _ (urbane_knows_appearance false)

/-- The urbane Pyrrhonist suspends on the skeptical thesis itself. -/
theorem urbane_suspends_thesis (w : urbaneFrame.Sit) :
    Suspends (CannotKnowAnything (F := urbaneFrame) internalCert) w := by
  constructor
  · rintro ⟨_, hφ⟩
    exact urbane_cannotKnow_false (true, false) ((hφ (true, false)).mpr rfl)
  · rintro ⟨_, hφ⟩
    exact Bool.noConfusion ((hφ (false, false)).mp (urbane_cannotKnow_false (false, false)))

/-! ## The rustic Pyrrhonist: no beliefs at all -/

/-- Two situations, one mental state, no beliefs. -/
def rusticFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ _ => False

theorem rustic_pyrrhonian (w : rusticFrame.Sit) : PyrrhonianAt w :=
  fun _ _ => ⟨id, id⟩

/-- For the rustic Pyrrhonist, "nothing can be known for certain" is true, on every standard. -/
theorem rustic_cannotKnow (C : Standard rusticFrame) (w : rusticFrame.Sit) :
    CannotKnowAnything C w :=
  fun _ _ _ hk => hk.2.1

/-- And he does not believe it. -/
theorem rustic_suspends_thesis (C : Standard rusticFrame) (w : rusticFrame.Sit) :
    Suspends (CannotKnowAnything C) w :=
  ⟨id, id⟩

end Skepticism
