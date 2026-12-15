import Skepticism
/-! Probe: what the headline theorem amounts to in the main model. Not part of the project. -/
namespace Probe
open Skepticism
universe u v
variable {F : Frame.{u, v}}

/-- The trivially true claim ("2 + 2 = 4", or any tautology: in this model they are all one claim). -/
def Top : Claim F := fun _ => True

/-- (1) THE COLLAPSE. If N is true anywhere, N is literally the same object as the tautology. -/
theorem N_eq_Top {C : Standard F} {P : F.Sit → Prop} {w : F.Sit} (h : CannotKnow C P w) :
    CannotKnow C P = Top :=
  funext fun _ => propext ⟨fun _ => trivial, fun _ => h⟩

/-- So, when N is true, "believing N" and "believing 2 + 2 = 4" are the same mental fact. -/
theorem believes_N_iff_believes_Top {C : Standard F} {P : F.Sit → Prop} {w : F.Sit}
    (h : CannotKnow C P w) (v : F.Sit) : Believes (CannotKnow C P) v ↔ Believes Top v := by
  rw [N_eq_Top h]

/-- (2) Any necessary claim is known for certain by merely believing it, on any standard that
counts necessary truths as certain. (A coin-flip belief in a true Goldbach conjecture would count.) -/
theorem knows_necessary_iff_believes {C : Standard F} (hC : CountsNecessaryCertain C)
    {φ : Claim F} (hφ : Necessary φ) (w : F.Sit) : Knows C φ w ↔ Believes φ w :=
  ⟨fun h => h.2.1, fun hb => ⟨hφ w, hb, hC φ hφ w⟩⟩

/-- (3) The headline restated without mentioning N's content: if nothing is known, nobody (in range)
believes the tautology. This is all the headline says. -/
theorem headline_is_about_Top {C : Standard F} (hC : CountsNecessaryCertain C)
    {P : F.Sit → Prop} {w : F.Sit} (h : CannotKnow C P w) : ∀ u, P u → ¬ Believes Top u :=
  fun u hu hb => h u hu Top ((knows_necessary_iff_believes hC (fun _ => trivial) u).mpr hb)

/-- ...and the headline follows back from it. -/
theorem headline_from_Top {C : Standard F} (hC : CountsNecessaryCertain C)
    {P : F.Sit → Prop} {w : F.Sit} (hw : P w) (hb : Believes (CannotKnow C P) w) :
    ¬ CannotKnow C P w := fun h =>
  headline_is_about_Top hC h w hw ((believes_N_iff_believes_Top h w).mp hb)

/-- (4) Epistemic "might" collapses into plain truth for N: one cannot even be unsure about N
in the model's sense. (Already in the project as `mightBe_iff_of_allOrNothing`.) -/
example {C : Standard F} (w : F.Sit) : MightBe (CannotKnowAnything C) w ↔ CannotKnowAnything C w :=
  mightBe_iff_of_allOrNothing (cannotKnow_allOrNothing C _) w

/-- (5) No classical modal collapse: there is a frame with a contingent claim. -/
def twoSit : Frame.{0, 0} where
  Sit := Bool
  Mind := Bool
  mind := id
  bel := fun _ _ => False

theorem contingent_exists : ∃ φ : Claim twoSit, φ true ∧ ¬ φ false :=
  ⟨fun b => b = true, rfl, Bool.noConfusion⟩

/-- (6) "I have a belief" is contingent (not necessary) yet cannot be believed falsely: its
certainty does not come from necessity. -/
def oneBeliever : Frame.{0, 0} where
  Sit := Bool
  Mind := Bool
  mind := id
  bel := fun m _ => m = true

theorem hasBelief_contingent_but_selfVerifying :
    HasBelief (F := oneBeliever) true ∧ ¬ HasBelief (F := oneBeliever) false ∧
    ∀ w, Believes (HasBelief (F := oneBeliever)) w → HasBelief (F := oneBeliever) w :=
  ⟨⟨Top, rfl⟩, fun ⟨_, h⟩ => Bool.noConfusion h, fun _ h => ⟨_, h⟩⟩

end Probe
