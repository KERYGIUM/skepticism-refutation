/-
Copyright (c) 2026. Released under the MIT license.
-/
import Skepticism.Pyrrhonism

/-!
# Undermining theses: determinism, evolution, and the like

Some theses are argued to strip *every* belief of a good epistemic status: "if determinism is
true, no belief is held because of reasons", "if our faculties evolved only for survival, none is
reliable", "if nothing can be known, none is knowledge". This file states the general shape of
that argument, proves what it delivers, and shows that its bridge premise cannot be dropped.

## Main results

* `undermining_self_defeat`: if a thesis undermines a status, then a belief in it that has the
  status is a belief in a falsehood.
* `norm_self_defeat`: whoever believes only what has the status, and believes an undermining
  thesis, believes something false.
* `knowsNothing_undermines_knowledge`: "I know nothing for certain" undermines knowledge; so the
  negative-dogmatism result `not_knows_knowsNothing` is an instance
  (`not_knows_knowsNothing'`).
* `knowledge_norm_excludes_thesis`: whoever believes only what they know with certainty cannot
  believe "I know nothing for certain" at all.
* `undermining_needs_bridge`: without the premise that the thesis undermines the status, nothing
  follows: there is a frame in which the thesis is true and believed and every belief has the
  status.
-/

namespace Skepticism

universe u v

variable {F : Frame.{u, v}}

/-- A *status* a belief can have in a situation, such as "held because of good reasons" or
"produced by a reliable process". -/
abbrev Status (F : Frame.{u, v}) : Type u := Claim F → Claim F

/-- English: “A thesis undermines a status if, wherever it is true, no belief has that
status.” -/
def Undermines (T : Claim F) (S : Status F) : Prop := ∀ w, T w → ∀ φ, ¬ S φ w

/-- English: “A person follows the norm of a status if every belief they hold has that
status.” -/
def FollowsNorm (S : Status F) (w : F.Sit) : Prop := ∀ φ, Believes φ w → S φ w

/-- **Undermining self-defeat.** If a thesis undermines a status, a belief in it that has the
status is a belief in a falsehood. -/
theorem undermining_self_defeat {T : Claim F} {S : Status F} (h : Undermines T S) {w : F.Sit}
    (hs : S T w) : ¬ T w :=
  fun ht => h w ht T hs

/-- **Norm self-defeat.** Whoever believes only what has a status, and believes a thesis that
undermines it, believes something false. -/
theorem norm_self_defeat {T : Claim F} {S : Status F} (h : Undermines T S) {w : F.Sit}
    (hn : FollowsNorm S w) (hb : Believes T w) : ¬ T w :=
  undermining_self_defeat h (hn T hb)

/-- "I know nothing for certain" undermines knowledge with certainty. -/
theorem knowsNothing_undermines_knowledge (C : Standard F) :
    Undermines (KnowsNothing C) (Knows C) :=
  fun _ h φ => h φ

/-- Negative dogmatism, as an instance of undermining self-defeat. -/
theorem not_knows_knowsNothing' (C : Standard F) (w : F.Sit) :
    ¬ Knows C (KnowsNothing C) w :=
  fun hk => undermining_self_defeat (knowsNothing_undermines_knowledge C) hk hk.1

/-- **The certainty norm excludes the first-person thesis.** Whoever believes only what they
know with certainty cannot believe "I know nothing for certain" at all. -/
theorem knowledge_norm_excludes_thesis (C : Standard F) {w : F.Sit}
    (hn : FollowsNorm (Knows C) w) : ¬ Believes (KnowsNothing C) w :=
  fun hb => not_knows_knowsNothing C w (hn _ hb)

/-- **The bridge premise is needed.** In `unitFrame` the thesis "true everywhere" is true and
believed, and every belief has the status "true everywhere": no self-defeat. -/
theorem undermining_needs_bridge :
    let T : Claim unitFrame := fun _ => True
    let S : Status unitFrame := fun _ _ => True
    (∀ w, T w) ∧ (∀ w, Believes T w) ∧ (∀ w, FollowsNorm S w) ∧ ¬ Undermines T S :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial,
    fun h => h () trivial (fun _ => True) trivial⟩

end Skepticism
