/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Necessity

/-!
# The probabilistic escape route

"I don't deduce it, I just think it is probable." On this route, "100% certain" means credence
1 (the top value). This file shows that the route does not save the root thesis, and that it
does save the restricted thesis.

## Main results

* `probCert_countsNecessary`: every normalized credence function gives necessary truths the top
  value. So the headline theorem applies (`believing_cannotKnow_false_prob`): believing "nothing
  can be known for certain" makes it false on the probability reading too.
* `thesis_credence_extreme`: a coherent credence in "nothing can be known for certain" is the
  top value or the bottom value; "it is probably true that nothing can be known" has no coherent
  intermediate version, because the thesis does not vary from situation to situation.
* `lewis_weak`: if credences are normalized, something is certain (C. I. Lewis's "if anything is
  to be probable, then something must be certain", in its weak form).
* `count_certain_iff`, `lewis_strong_fails`: there are normalized credences that give the top
  value only to necessary truths. So probability does not require any contingent certainty
  (Lewis's dictum in its strong form fails; this is the point of Jeffrey's "probabilities all the
  way down").
-/

namespace Skepticism

universe u v w

variable {F : Frame.{u, v}}

/-- English: “On the probability reading, a claim is certain for a person if their credence in it
is the top value.” The credence values form an arbitrary type `α` with a top value `one`. -/
def probCert {α : Type w} (cr : F.Mind → Claim F → α) (one : α) : Standard F :=
  fun φ w => cr (F.mind w) φ = one

/-- English: “A credence function is normalized if in every mental state the claim that is true
in every situation gets the top value.” -/
def Normalized {α : Type w} (cr : F.Mind → Claim F → α) (one : α) : Prop :=
  ∀ m, cr m (fun _ => True) = one

/-- A necessary claim is the claim true in every situation. -/
theorem necessary_eq_top {φ : Claim F} (h : Necessary φ) : φ = fun _ => True :=
  funext fun w => propext ⟨fun _ => trivial, fun _ => h w⟩

/-- Normalized credences give necessary truths the top value. -/
theorem probCert_countsNecessary {α : Type w} {cr : F.Mind → Claim F → α} {one : α}
    (h : Normalized cr one) : CountsNecessaryCertain (probCert cr one) := by
  intro φ hφ w
  show cr (F.mind w) φ = one
  rw [necessary_eq_top hφ]
  exact h _

/-- **The probabilistic route does not save the root thesis.** With normalized credences,
believing "nothing can be known for certain" makes it false. -/
theorem believing_cannotKnow_false_prob {α : Type w} {cr : F.Mind → Claim F → α} {one : α}
    (h : Normalized cr one) {x : F.Sit}
    (hb : Believes (CannotKnowAnything (probCert cr one)) x) :
    ¬ CannotKnowAnything (probCert cr one) x :=
  believing_cannotKnowAnything_false (probCert_countsNecessary h) hb

/-- **Lewis, weak form.** With normalized credences, something is certain in every situation. -/
theorem lewis_weak {α : Type w} {cr : F.Mind → Claim F → α} {one : α}
    (h : Normalized cr one) : ∃ φ : Claim F, ∀ x, probCert cr one φ x :=
  ⟨fun _ => True, fun x => h (F.mind x)⟩

/-- English: “A credence function gives the impossible claim the bottom value if in every mental
state the claim that is false in every situation gets that value.” -/
def BottomImpossible {α : Type w} (cr : F.Mind → Claim F → α) (zero : α) : Prop :=
  ∀ m, cr m (fun _ => False) = zero

/-- A claim that does not vary from situation to situation gets the top or the bottom credence. -/
theorem constant_credence_extreme {α : Type w} {cr : F.Mind → Claim F → α} {one zero : α}
    (h1 : Normalized cr one) (h0 : BottomImpossible cr zero) (X : Prop) (m : F.Mind) :
    cr m (fun _ => X) = one ∨ cr m (fun _ => X) = zero := by
  by_cases hX : X
  · left
    have : (fun _ : F.Sit => X) = fun _ => True := funext fun _ => propext ⟨fun _ => trivial, fun _ => hX⟩
    rw [this]; exact h1 m
  · right
    have : (fun _ : F.Sit => X) = fun _ => False := funext fun _ => propext ⟨hX, False.elim⟩
    rw [this]; exact h0 m

/-- **"Probably nothing can be known" is not available to a coherent reasoner.** Credence in
"nothing can be known for certain" is the top value or the bottom value, never in between. -/
theorem thesis_credence_extreme {α : Type w} {cr : F.Mind → Claim F → α} {one zero : α}
    (h1 : Normalized cr one) (h0 : BottomImpossible cr zero) (C : Standard F)
    (P : F.Sit → Prop) (m : F.Mind) :
    cr m (CannotKnow C P) = one ∨ cr m (CannotKnow C P) = zero :=
  constant_credence_extreme h1 h0 _ m

/-! ## A credence function with no contingent certainty -/

open Classical in
/-- Counting credence on two situations: the number of situations (out of 2) at which the claim
is true. The top value is 2. -/
noncomputable def boolCount (φ : Bool → Prop) : Nat :=
  (if φ true then 1 else 0) + (if φ false then 1 else 0)

theorem boolCount_top : boolCount (fun _ => True) = 2 := by
  simp [boolCount]

/-- Counting credence gives the top value exactly to necessary claims. -/
theorem count_certain_iff (φ : Bool → Prop) : boolCount φ = 2 ↔ ∀ b, φ b := by
  unfold boolCount
  constructor
  · intro h b
    by_cases ht : φ true <;> by_cases hf : φ false <;> simp_all
    cases b <;> assumption
  · intro h
    simp [h]

/-- A frame on two situations, with one mental state that believes whatever has credence at
least one half. -/
noncomputable def countFrame : Frame.{0, 0} where
  Sit := Bool
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ φ => 1 ≤ boolCount φ

/-- The counting credence, as a credence function on `countFrame`. -/
noncomputable def countCr : countFrame.Mind → Claim countFrame → Nat := fun _ φ => boolCount φ

theorem countCr_normalized : Normalized countCr 2 := fun _ => boolCount_top

theorem countCr_bottom : BottomImpossible countCr 0 := fun _ => by simp [countCr, boolCount]

/-- **Lewis, strong form, fails.** In `countFrame` no claim that is not necessary is certain. -/
theorem lewis_strong_fails (φ : Claim countFrame) (hφ : ¬ Necessary φ) (x : countFrame.Sit) :
    ¬ probCert countCr 2 φ x :=
  fun h => hφ ((count_certain_iff φ).mp h)

/-- In `countFrame` "the actual situation is `true`" has credence one half: probable to a
degree, and not certain. -/
theorem count_half : countCr () (fun b : Bool => b = true) = 1 := by
  simp [countCr, boolCount]

end Skepticism
