/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Scope

/-!
# Indistinguishability that is not an equivalence

The hallucination reading treats "the same from the inside" as *being in exactly the same mental
state*, which is an equivalence relation. Some epistemologists (Williamson's anti-luminosity
argument) hold that the relevant relation is *indiscriminability*, which need not be transitive.
This file states certainty relative to an arbitrary relation and finds exactly where the results
of `Skepticism.Core` depend on the relation.

## Main results

* `relCert_countsNecessary`: on every relation, necessary truths are certain. So the headline
  theorem `believing_cannotKnow_false` holds on every relation (`believing_cannotKnow_false_rel`).
* `equivalence_refutes`: if the relation is an equivalence and preserves beliefs, believing
  "I know nothing for certain" makes it false (generalizing `believing_knowsNothing_false`).
* `nonEquivalence_escape`: with a reflexive, symmetric, non-transitive relation that preserves
  beliefs, a person can believe "I know nothing for certain" truly. So the equivalence hypothesis
  is needed for the first-person, here-and-now thesis.
* `cogito_relational`: on every relation that preserves beliefs, believing one has a belief is
  knowing it with certainty. The escape above is closed for anyone who believes they have a
  belief.
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-- English: “Relative to an indistinguishability relation, a claim is certain if every situation
indistinguishable from the actual one makes it true.” -/
def relCert (R : F.Sit → F.Sit → Prop) : Standard F := fun φ w => ∀ v, R w v → φ v

/-- English: “A relation preserves beliefs if any two situations it relates agree on what the
person believes.” -/
def BeliefPreserving (R : F.Sit → F.Sit → Prop) : Prop :=
  ∀ w v (φ : Claim F), R w v → (Believes φ w ↔ Believes φ v)

/-- The hallucination reading is the special case where the relation is sameness of mental
state. -/
theorem internalCert_eq_relCert : (internalCert (F := F)) = relCert SameMind := rfl

theorem sameMind_beliefPreserving : BeliefPreserving (SameMind (F := F)) :=
  fun w v φ h => believes_internal φ w v h

/-- On every relation, necessary truths are certain. -/
theorem relCert_countsNecessary (R : F.Sit → F.Sit → Prop) :
    CountsNecessaryCertain (relCert R) :=
  fun _ h _ v _ => h v

/-- **The headline theorem holds on every relation.** -/
theorem believing_cannotKnow_false_rel (R : F.Sit → F.Sit → Prop) {w : F.Sit}
    (hb : Believes (CannotKnowAnything (relCert R)) w) : ¬ CannotKnowAnything (relCert R) w :=
  believing_cannotKnowAnything_false (relCert_countsNecessary R) hb

/-- **With an equivalence relation that preserves beliefs, believing "I know nothing for certain"
makes it false.** -/
theorem equivalence_refutes {R : F.Sit → F.Sit → Prop} (hR : Equivalence R)
    (hpres : BeliefPreserving R) {w : F.Sit}
    (hb : Believes (KnowsNothing (relCert R)) w) : ¬ KnowsNothing (relCert R) w := by
  intro hn
  apply hn (KnowsNothing (relCert R))
  refine ⟨hn, hb, ?_⟩
  intro v hwv φ hk
  obtain ⟨_, hbv, hcv⟩ := hk
  apply hn φ
  refine ⟨hcv w (hR.symm hwv), (hpres w v φ hwv).mpr hbv, ?_⟩
  intro x hwx
  exact hcv x (hR.trans (hR.symm hwv) hwx)

/-- **Cogito on every belief-preserving relation.** -/
theorem cogito_relational {R : F.Sit → F.Sit → Prop} (hpres : BeliefPreserving R) {w : F.Sit}
    (h : Believes HasBelief w) : Knows (relCert R) (HasBelief (F := F)) w := by
  refine ⟨hasBelief_of_believes h, h, ?_⟩
  intro v hwv
  obtain ⟨φ, hφ⟩ := hasBelief_of_believes h
  exact ⟨φ, (hpres w v φ hwv).mp hφ⟩

theorem cogito_refutes_relational {R : F.Sit → F.Sit → Prop} (hpres : BeliefPreserving R)
    {w : F.Sit} (h : Believes HasBelief w) : ¬ KnowsNothing (relCert R) w :=
  fun hn => hn _ (cogito_relational hpres h)

/-! ## The counterexample: a non-transitive relation -/

/-- Three situations. -/
inductive Three
  | a | b | c
  deriving DecidableEq

/-- A frame with three situations and a single mental state, in which the person believes
exactly the claims that are not necessary. -/
def threeFrame : Frame.{0, 0} where
  Sit := Three
  Mind := Unit
  mind := fun _ => ()
  bel := fun _ φ => ¬ ∀ v, φ v

/-- `a` is indistinguishable from `b` and from `c`; `b` and `c` are not indistinguishable. -/
def threeRel : Three → Three → Prop
  | .b, .c => False
  | .c, .b => False
  | _, _ => True

theorem threeRel_refl (x : Three) : threeRel x x := by cases x <;> trivial

theorem threeRel_symm {x y : Three} (h : threeRel x y) : threeRel y x := by
  cases x <;> cases y <;> simp_all [threeRel]

theorem threeRel_not_transitive : ¬ ∀ x y z, threeRel x y → threeRel y z → threeRel x z :=
  fun h => h .b .a .c trivial trivial

theorem threeRel_beliefPreserving :
    BeliefPreserving (F := threeFrame) threeRel :=
  fun _ _ _ _ => Iff.rfl

/-- In `threeFrame`, nothing is known with certainty at `a`. -/
theorem three_knowsNothing_a : KnowsNothing (F := threeFrame) (relCert threeRel) Three.a := by
  rintro φ ⟨_, hb, hc⟩
  apply hb
  intro x
  exact hc x (by cases x <;> trivial)

/-- In `threeFrame`, something is known with certainty at `b`. -/
theorem three_not_knowsNothing_b :
    ¬ KnowsNothing (F := threeFrame) (relCert threeRel) Three.b := by
  intro h
  apply h (fun x => x ≠ Three.c)
  refine ⟨Three.noConfusion, fun hall => hall Three.c rfl, ?_⟩
  intro x hx
  cases x
  · exact Three.noConfusion
  · exact Three.noConfusion
  · exact absurd hx (by simp [threeRel])

/-- **Escape for the non-transitive relation.** At `a` the person believes "I know nothing for
certain", and it is true. -/
theorem nonEquivalence_escape :
    Believes (F := threeFrame) (KnowsNothing (relCert threeRel)) Three.a ∧
      KnowsNothing (F := threeFrame) (relCert threeRel) Three.a :=
  ⟨fun hall => three_not_knowsNothing_b (hall Three.b), three_knowsNothing_a⟩

/-- The person in `threeFrame` does not believe that they have a belief, as the cogito requires
(`cogito_refutes_relational`). -/
theorem three_no_cogito : ¬ Believes (F := threeFrame) HasBelief Three.a := by
  intro h
  apply h
  intro x
  exact ⟨fun _ => False, fun hall => hall x⟩

end Skepticism
