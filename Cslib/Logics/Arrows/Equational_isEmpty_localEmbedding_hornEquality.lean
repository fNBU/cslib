/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Equational.isEmpty_localEmbedding_hornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace HornEqualityToEquational

open Equational (PhraseSort Constructor)

variable {L : Language.{u, u}} {Var : Type u}

/-- A phrase of term sort has the same filling whatever fills holes of other sorts, when it has no holes of term sort. -/
theorem bind_term_irrelevant {H H' : PhraseSort → Type} (hH : IsEmpty (H .term)) :
    ∀ (P : Phrase (Equational.signature L Var) H .term)
      (f g : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind f = P.bind g
  | .hole h, _, _ => (hH.false h).elim
  | Phrase.con (S := Equational.signature L Var) (Constructor.var x) args, f, g => by
    simp only [Phrase.bind_con]
    congr 1
    funext p
    exact p.elim
  | Phrase.con (S := Equational.signature L Var) (Constructor.func _) args, f, g => by
    simp only [Phrase.bind_con]
    congr 1
    funext i
    exact bind_term_irrelevant hH (args i) f g

/-- A template of sort axiom with no holes of term or axiom sort is an axiom asserting one hole, or it ignores what fills its holes. -/
theorem classify_axiom_template {H : PhraseSort → Type} (hT : IsEmpty (H .term)) (hA : IsEmpty (H .axiom))
    (P : Phrase (Equational.signature L Var) H .axiom) :
    (∃ h : H .equation, ∀ (H' : PhraseSort → Type) (F : ∀ t, H t → Phrase (Equational.signature L Var) H' t),
      P.bind F = Phrase.con (S := Equational.signature L Var) Constructor.axiom fun _ => F .equation h) ∨
    ∀ (H' : PhraseSort → Type) (F G : ∀ t, H t → Phrase (Equational.signature L Var) H' t),
      P.bind F = P.bind G := by
  match P with
  | .hole h => exact (hA.false h).elim
  | Phrase.con (S := Equational.signature L Var) Constructor.axiom args =>
    have hargs : args = fun _ => args 0 := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    rw [hargs]
    generalize args 0 = a
    match a with
    | .hole h => exact .inl ⟨h, fun _ _ => rfl⟩
    | Phrase.con (S := Equational.signature L Var) Constructor.equation targs =>
      refine .inr fun H' F G => ?_
      simp only [Phrase.bind_con]
      congr 1
      funext _
      congr 1
      funext b
      exact bind_term_irrelevant hT (targs b) F G

end HornEqualityToEquational

/-- No local embedding goes from Horn clauses with equality to equational theories: a rule with a body is conditional, and an equational theory has no template for a condition. Needs one relation symbol `R` and one variable `x`. -/
theorem Equational.isEmpty_localEmbedding_hornEquality (L : Language.{u, u}) (Var : Type u)
    {n : ℕ} (R : L.Relations n) (x : Var) :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic L Var) (Equational.syntacticLogic L Var)) := by
  sorry

end Cslib.Logic
