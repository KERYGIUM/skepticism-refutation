/-! Probe: a definition-free core. No possible worlds, no definition of "know" or "certain".
Contents are an arbitrary type (sentences, so nothing is identified with anything else). A "status"
is ANY property of contents: certain, known, justified, probable, reasonable, warranted, ... -/
namespace Probe.Status
universe u

/-- The sentences: atoms, "x has the status", "something has the status", "nothing has the status". -/
inductive Sent (A : Type u)
  | atom : A → Sent A
  | has : Sent A → Sent A
  | someHas : Sent A
  | noneHas : Sent A

variable {A : Type u}

/-- Truth, given ANY status `S` and any valuation of the atoms. -/
def tr (S : Sent A → Prop) (val : A → Prop) : Sent A → Prop
  | .atom a => val a
  | .has x => S x
  | .someHas => ∃ x, S x
  | .noneHas => ∀ x, ¬ S x

/-- (1) For EVERY status whatsoever: if "nothing has S" has S, it is false.
Zero assumptions about S (not factive, not closed, nothing). -/
theorem noneHas_false_if_has (S : Sent A → Prop) (val : A → Prop)
    (h : S .noneHas) : ¬ tr S val .noneHas :=
  fun ht => ht _ h

/-- (1') The general rule: if the thesis has S whenever it is true ("self-certifying"), it is false.
For S = truth this is automatic, so "nothing is true" is false outright; for S = certainty it needs
"true implies certain" for this thesis, which is exactly what the old headline assumed. -/
theorem noneHas_false_of_selfCertifying (S : Sent A → Prop) (val : A → Prop)
    (h : tr S val .noneHas → S .noneHas) : ¬ tr S val .noneHas :=
  fun ht => noneHas_false_if_has S val (h ht) ht

/-- "Nothing is true" is false, for ANY truth predicate on ANY sentences. -/
theorem nothing_is_true_false {Φ : Type u} (T : Φ → Prop) (n : Φ) (hn : T n ↔ ∀ x, ¬ T x) :
    ¬ T n :=
  fun h => (hn.mp h) n h

/-- "Something has S" and "nothing has S" are contradictories, for every S. -/
theorem some_iff_not_none (S : Sent A → Prop) (val : A → Prop) :
    tr S val .someHas ↔ ¬ tr S val .noneHas :=
  ⟨fun ⟨x, hx⟩ hn => hn x hx, fun hn => Classical.byContradiction fun hs => hn fun x hx => hs ⟨x, hx⟩⟩

/-- A believer whose beliefs are closed under ONE inference: from "x has S" to "something has S".
(Far weaker than logical omniscience.) -/
def ClosedEG (B : Sent A → Prop) : Prop := ∀ x, B (.has x) → B .someHas

/-- (2) The doxastic version, for EVERY status S: whoever believes "nothing has S" and believes
that this very thesis has S (and draws the one inference) believes a pair of contradictories. -/
theorem holder_contradicts {B : Sent A → Prop} (hc : ClosedEG B)
    (hN : B .noneHas) (hS : B (.has .noneHas)) : B .noneHas ∧ B .someHas :=
  ⟨hN, hc _ hS⟩

/-! Countermodels: the three ways out, each consistent. Atoms: `Unit`. -/

/-- (3a) FALLIBILIST TIER. "Nothing is certain" is true and held at a LOWER status
("reasonable") that it does not deny. Consistent. -/
theorem fallibilist_tier_consistent :
    let certain : Sent Unit → Prop := fun _ => False
    let reasonable : Sent Unit → Prop := fun x => x = .noneHas
    tr certain (fun _ => True) .noneHas ∧ reasonable .noneHas ∧ ¬ certain .noneHas :=
  ⟨fun _ h => h, rfl, id⟩

/-- ...but then "nothing is reasonable" is false, by the holder's own lights (instance of (1)). -/
theorem fallibilist_concedes_lower_tier :
    let reasonable : Sent Unit → Prop := fun x => x = .noneHas
    ¬ tr reasonable (fun _ => True) .noneHas :=
  noneHas_false_if_has _ _ rfl

/-- (3b) PYRRHONIAN. Nothing has any status, the thesis included; the believer believes nothing.
Consistent, and the thesis gets no status (so, by its own lights, no more than its negation). -/
theorem pyrrhonian_consistent :
    let S : Sent Unit → Prop := fun _ => False
    let B : Sent Unit → Prop := fun _ => False
    tr S (fun _ => True) .noneHas ∧ ClosedEG B ∧ ¬ S .noneHas ∧ ¬ S (.atom ()) :=
  ⟨fun _ h => h, fun _ h => h, id, id⟩

/-- (3c) The "mere belief" holder: believes "nothing has S" but NOT that it has S.
Consistent, for S = certainty: this is where the old headline needed logical omniscience. -/
theorem mere_belief_consistent :
    let S : Sent Unit → Prop := fun _ => False
    let B : Sent Unit → Prop := fun x => x = .noneHas
    B .noneHas ∧ ClosedEG B ∧ tr S (fun _ => True) .noneHas :=
  by
    refine ⟨rfl, ?_, fun _ h => h⟩
    intro x h
    exact nomatch (h : Sent.has x = Sent.noneHas)

end Probe.Status
