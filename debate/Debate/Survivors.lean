import Debate.Certainty

/-!
# Who survives, and why each premise is needed

Each result here is a small, concrete example (a "countermodel"), checked by Lean. Each example
shows that a position is consistent, or that a premise cannot be dropped. There is one situation,
and four sentences: "nothing can be known (for certain)", "I have at least one belief", "I have no
beliefs", and a mathematical truth, such as Goldbach's conjecture if it is true.
-/

namespace Debate.Examples

open Debate

/-- The four sentences of the examples. -/
inductive S
  | nothingKnown
  | iHaveABelief
  | iHaveNoBeliefs
  | mathTruth

/-- A one-situation setting: the speaker believes the sentences in `bels`, and "nothing can be
known" is true exactly when `nkTrue` holds. The other three sentences mean what they say. -/
def model (bels : S → Prop) (nkTrue : Prop) : Setting.{0, 0} where
  Sit := Unit
  Sent := S
  holds := fun _ s => match s with
    | .nothingKnown => nkTrue
    | .iHaveABelief => ∃ x, bels x
    | .iHaveNoBeliefs => ∀ x, ¬ bels x
    | .mathTruth => True
  bel := fun _ s => bels s

theorem model_says_belief (bels : S → Prop) (p : Prop) :
    SaysIHaveABelief (D := model bels p) S.iHaveABelief := fun _ => Iff.rfl

theorem model_says_noBeliefs (bels : S → Prop) (p : Prop) :
    SaysIHaveNoBeliefs (D := model bels p) S.iHaveNoBeliefs := fun _ => Iff.rfl

/-- Knowing for certain, built from certainty in the skeptic's own way. -/
def knowsFor (bels : S → Prop) (p : Prop) (cert : Property (model bels p)) :
    Property (model bels p) :=
  fun w x => (model bels p).holds w x ∧ (model bels p).bel w x ∧ cert w x

theorem knowsFor_certainKnowledge (bels : S → Prop) (p : Prop) (cert : Property (model bels p)) :
    CertainKnowledge (knowsFor bels p cert) cert :=
  fun _ _ h b c => ⟨h, b, c⟩

/-! ## Survivor 1: the silent skeptic, who believes nothing at all -/

/-- The silent skeptic believes nothing. -/
def silent : Setting := model (fun _ => False) True

/-- **The silent skeptic is consistent.** All premises hold, "nothing can be known for certain" is
true, and the speaker believes nothing: not the thesis, not "I am a skeptic", not even "I have no
beliefs", although that last sentence is true of them. -/
theorem silent_skeptic_consistent :
    CertainKnowledge (knowsFor (fun _ => False) True (fun _ _ => False)) (fun _ _ => False) ∧
      NoErrorNoDoubt (D := silent) (fun _ _ => False) S.iHaveABelief ∧
      DeniesToAll (D := silent) S.nothingKnown
        (knowsFor (fun _ => False) True (fun _ _ => False)) ∧
      silent.holds () S.nothingKnown ∧ (∀ x, ¬ silent.bel () x) ∧
      silent.holds () S.iHaveNoBeliefs :=
  ⟨knowsFor_certainKnowledge _ _ _, fun _ _ hb => hb, fun _ _ _ hk => hk.2.2, trivial,
    fun _ hb => hb, fun _ hb => hb⟩

/-! ## Survivor 2: the quiet believer, who believes the thesis and is never asked the question -/

def quietBels : S → Prop := fun x => x = S.nothingKnown

def quiet : Setting := model quietBels True

/-- Only "I have at least one belief" is certain in this example. -/
def quietCert : Property quiet := fun _ x => x = S.iHaveABelief

/-- **The quiet believer is consistent.** All premises hold; the speaker believes "nothing can be
known for certain", and it is true, because the speaker never forms the belief "I have at least
one belief", although that belief is true of them. So the question must be asked. -/
theorem quiet_believer_consistent :
    CertainKnowledge (knowsFor quietBels True quietCert) quietCert ∧
      NoErrorNoDoubt (D := quiet) quietCert S.iHaveABelief ∧
      DeniesToAll (D := quiet) S.nothingKnown (knowsFor quietBels True quietCert) ∧
      quiet.bel () S.nothingKnown ∧ quiet.holds () S.nothingKnown ∧
      ¬ quiet.bel () S.iHaveABelief ∧ quiet.holds () S.iHaveABelief := by
  refine ⟨knowsFor_certainKnowledge _ _ _, fun _ _ _ => rfl, ?_, rfl, trivial, ?_,
    ⟨S.nothingKnown, rfl⟩⟩
  · intro _ _ x ⟨_, hb, hc⟩
    have hb' : x = S.nothingKnown := hb
    have hc' : x = S.iHaveABelief := hc
    subst hb'
    exact nomatch hc'
  · intro hb
    exact nomatch (hb : S.iHaveABelief = S.nothingKnown)

/-! ## Premise 3 is needed -/

def bothBels : S → Prop := fun x => x = S.nothingKnown ∨ x = S.iHaveABelief

def both : Setting := model bothBels True

/-- **Without the premise "no possible error means certain", the question fails.** If nothing at
all counts as certain, a speaker can believe "I have at least one belief" and "nothing can be
known for certain", and the second is true. The premise fails in this example, although
"I have at least one belief" cannot be believed wrongly. -/
theorem premise_no_error_needed :
    CertainKnowledge (knowsFor bothBels True (fun _ _ => False)) (fun _ _ => False) ∧
      ¬ NoErrorNoDoubt (D := both) (fun _ _ => False) S.iHaveABelief ∧
      CannotBeBelievedWrongly (D := both) S.iHaveABelief ∧
      DeniesToAll (D := both) S.nothingKnown (knowsFor bothBels True (fun _ _ => False)) ∧
      both.bel () S.iHaveABelief ∧ both.bel () S.nothingKnown ∧ both.holds () S.nothingKnown :=
  ⟨knowsFor_certainKnowledge _ _ _,
    fun h => h (i_have_a_belief_cannot_be_wrong (model_says_belief _ _)) () (Or.inr rfl),
    i_have_a_belief_cannot_be_wrong (model_says_belief _ _), fun _ _ _ hk => hk.2.2,
    Or.inr rfl, Or.inl rfl, trivial⟩

/-! ## Premise 2 is needed -/

def nkOnly : Setting := model quietBels True

/-- **Without the everyday view of knowledge, "we can't know anything" can be believed for good
reasons and be true**, if nothing at all counts as knowledge. -/
theorem premise_everyday_needed :
    ¬ EverydayKnowledge (D := nkOnly) (fun _ _ => False) (fun _ x => x = S.nothingKnown) ∧
      DeniesToAll (D := nkOnly) S.nothingKnown (fun _ _ => False) ∧
      nkOnly.bel () S.nothingKnown ∧ nkOnly.holds () S.nothingKnown :=
  ⟨fun h => h () S.nothingKnown trivial rfl rfl, fun _ _ _ h => h, rfl, trivial⟩

/-! ## Why premise 3 is narrow -/

/-- English: “On the broad premise, anything that cannot be believed wrongly is certain whenever
it is believed.” -/
def BroadPremise {D : Setting} (cert : Property D) : Prop :=
  ∀ w x, CannotBeBelievedWrongly x → D.bel w x → cert w x

def guessBels : S → Prop := fun x => x = S.mathTruth

def guesser : Setting := model guessBels False

/-- **The broad premise certifies a lucky guess.** A speaker who believes a mathematical truth for
no reason at all (say, on a coin flip) would count as certain of it, because a sentence that is
true in every situation cannot be believed wrongly. This is why premise 3 speaks only about "I
have at least one belief". -/
theorem broad_premise_certifies_lucky_guess (cert : Property guesser)
    (hB : BroadPremise cert) : cert () S.mathTruth :=
  hB () S.mathTruth (fun _ _ => trivial) rfl

/-! ## Non-vacuity: the hypotheses of the main theorems can all hold together -/

def yesBels : S → Prop := fun x => x = S.nothingKnown ∨ x = S.iHaveABelief

def yesModel : Setting := model yesBels False

def yesCert : Property yesModel := fun _ x => x = S.iHaveABelief

/-- The hypotheses of `the_question` and `answer_yes` hold together. -/
theorem the_question_hypotheses_consistent :
    CertainKnowledge (knowsFor yesBels False yesCert) yesCert ∧
      NoErrorNoDoubt (D := yesModel) yesCert S.iHaveABelief ∧
      SaysIHaveABelief (D := yesModel) S.iHaveABelief ∧
      SaysIHaveNoBeliefs (D := yesModel) S.iHaveNoBeliefs ∧
      DeniesToAll (D := yesModel) S.nothingKnown (knowsFor yesBels False yesCert) ∧
      yesModel.bel () S.nothingKnown ∧ yesModel.bel () S.iHaveABelief :=
  ⟨knowsFor_certainKnowledge _ _ _, fun _ _ _ => rfl, model_says_belief _ _,
    model_says_noBeliefs _ _, fun _ h => h.elim, Or.inl rfl, Or.inr rfl⟩

def goodModel : Setting := model quietBels False

/-- The hypotheses of `good_reasons_make_it_false` hold together. -/
theorem good_reasons_hypotheses_consistent :
    EverydayKnowledge (D := goodModel)
        (fun w x => goodModel.holds w x ∧ goodModel.bel w x) (fun _ x => x = S.nothingKnown) ∧
      DeniesToAll (D := goodModel) S.nothingKnown
        (fun w x => goodModel.holds w x ∧ goodModel.bel w x) ∧
      goodModel.bel () S.nothingKnown :=
  ⟨fun _ _ h b _ => ⟨h, b⟩, fun _ h => h.elim, rfl⟩

end Debate.Examples
