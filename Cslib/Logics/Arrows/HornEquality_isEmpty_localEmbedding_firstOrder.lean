/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HornEquality.isEmpty_localEmbedding_firstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace HornEquality

/-- A phrase of the atom sort is a hole, a relation symbol applied to term phrases, or an equation of term phrases. -/
theorem atom_cases {L : Language.{u, u}} {Var : Type u} {H : (signature L Var).Sorts → Type}
    {s : (signature L Var).Sorts} (p : Phrase (signature L Var) H s) (hs : s = PhraseSort.atom) :
    (∃ h : H PhraseSort.atom, HEq p (Phrase.hole (S := signature L Var) h)) ∨
      (∃ (n : ℕ) (R : L.Relations n) (args : (_ : Fin n) → Phrase (signature L Var) H PhraseSort.term),
        HEq p (Phrase.con (S := signature L Var) (Constructor.rel R) args)) ∨
      ∃ args : Bool → Phrase (signature L Var) H PhraseSort.term,
        HEq p (Phrase.con (S := signature L Var) (Constructor.equal (L := L) (Var := Var)) args) := by
  cases p with
  | hole h => subst hs; exact Or.inl ⟨h, HEq.rfl⟩
  | con c args =>
    cases c with
    | rel R => exact Or.inr (Or.inl ⟨_, R, args, HEq.rfl⟩)
    | equal => exact Or.inr (Or.inr ⟨args, HEq.rfl⟩)
    | var _ => exact nomatch hs
    | func _ => exact nomatch hs
    | rule _ => exact nomatch hs

/-- Filling the holes of a term phrase does not depend on the fillers when no hole is a term. -/
theorem bind_term_eq {L : Language.{u, u}} {Var : Type u} {H : (signature L Var).Sorts → Type}
    {H' : (signature L Var).Sorts → Type} (hH : H PhraseSort.term → False)
    (f g : ∀ t, H t → Phrase (signature L Var) H' t) {s : (signature L Var).Sorts}
    (p : Phrase (signature L Var) H s) : s = PhraseSort.term → p.bind f = p.bind g := by
  induction p with
  | hole h => intro hs; cases hs; exact (hH h).elim
  | con c args ih =>
    intro hs
    cases c with
    | var x =>
      change Phrase.con _ _ = Phrase.con _ _
      congr 1
      funext q
      exact PEmpty.elim q
    | func f' =>
      change Phrase.con _ _ = Phrase.con _ _
      congr 1
      funext q
      exact ih q rfl
    | rel _ => exact nomatch hs
    | equal => exact nomatch hs
    | rule _ => exact nomatch hs

end HornEquality

/-- No local embedding goes from first-order logic to Horn clauses with equality. A sentence of first-order logic translates to a rule and a query to an atom, so a formula is translated to an atom. The template of `imp` is then a hole, or an atom independent of the two premises. A hole makes `⊤ = (⊥ → ⊥)` and `⊥` translate to the same atom, and a constant atom makes `⊥ → ⊥` and `(⊥ → ⊥) → ⊥` translate to the same atom; in both cases the empty theory entails one of the pair and not the other. -/
theorem HornEquality.isEmpty_localEmbedding_firstOrder (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (FirstOrderLogic.syntacticLogic L Var) (HornEquality.syntacticLogic L Var)) := by
  refine ⟨fun e => ?_⟩
  have hf : e.translation.onSort FirstOrderLogic.PhraseSort.formula = HornEquality.PhraseSort.atom :=
    e.onSort_query
  let F : Closed (FirstOrderLogic.signature L Var) .formula :=
    Phrase.con (S := FirstOrderLogic.signature L Var) FirstOrderLogic.Constructor.falsum fun p => nomatch p
  let I : Closed (FirstOrderLogic.signature L Var) .formula →
      Closed (FirstOrderLogic.signature L Var) .formula →
      Closed (FirstOrderLogic.signature L Var) .formula := fun φ ψ =>
    Phrase.con (S := FirstOrderLogic.signature L Var) FirstOrderLogic.Constructor.imp fun b => cond b ψ φ
  have key : ∀ φ : Closed (FirstOrderLogic.signature L Var) .formula,
      (HornEquality.syntacticLogic L Var).Entails ∅ ((e.translation.apply φ).castSort hf) ↔
        (FirstOrderLogic.syntacticLogic L Var).Entails ∅ φ := fun φ => by
    have := e.entails_iff ∅ φ trivial
    rwa [Set.image_empty] at this
  let _ : L.Structure PUnit.{u + 1} := ⟨fun _ _ => PUnit.unit, fun _ _ => False⟩
  have hF : ¬ (FirstOrderLogic.syntacticLogic L Var).Entails ∅ F := fun h =>
    h PUnit.{u + 1} (fun _ hφ => absurd hφ (Set.notMem_empty _)) (fun _ => PUnit.unit)
  have hT : (FirstOrderLogic.syntacticLogic L Var).Entails ∅ (I F F) := fun M _ _ _ _ h => h
  have hN : ¬ (FirstOrderLogic.syntacticLogic L Var).Entails ∅ (I (I F F) F) := fun h =>
    h PUnit.{u + 1} (fun _ hφ => absurd hφ (Set.notMem_empty _)) (fun _ => PUnit.unit) (fun x => x)
  let τ := e.translation
  let T0 := (τ.template (FirstOrderLogic.Constructor.imp (L := L) (Var := Var))).castSort hf
  have hT0 : τ.template (FirstOrderLogic.Constructor.imp (L := L) (Var := Var)) = T0.castSort hf.symm := by
    exact ((Phrase.castSort_castSort hf hf.symm _).trans (Phrase.castSort_rfl _)).symm
  have happly : ∀ φ ψ, τ.apply (I φ ψ) =
      (T0.bind fun t i => (τ.apply (cond i.1 ψ φ)).castSort i.2).castSort hf.symm := fun φ ψ => by
    change (τ.template _).bind _ = _
    rw [hT0]
    exact Phrase.bind_castSort _ _ _
  have hterm : ∀ i : {p : Bool // τ.onSort FirstOrderLogic.PhraseSort.formula = HornEquality.PhraseSort.term},
      False := fun i => by
    have := i.2
    rw [hf] at this
    exact nomatch this
  have hne : τ.apply (I (I F F) F) ≠ τ.apply (I F F) := fun heq => by
    have h1 := (key (I (I F F) F)).1
    rw [heq] at h1
    exact hN (h1 ((key (I F F)).2 hT))
  rcases HornEquality.atom_cases T0 rfl with ⟨h, hh⟩ | ⟨n, R, args, hh⟩ | ⟨args, hh⟩
  · have hh := eq_of_heq hh
    have hid : (τ.apply (I F F)).castSort hf = (τ.apply F).castSort hf := by
      rw [happly, hh]
      change Phrase.castSort _ (Phrase.castSort _ (Phrase.castSort _ (τ.apply (cond h.1 F F)))) = _
      refine (congrArg (fun x => Phrase.castSort hf (Phrase.castSort _ (Phrase.castSort _ (τ.apply x))))
        (Bool.cond_self h.1 F)).trans ?_
      refine (congrArg (Phrase.castSort hf) (Phrase.castSort_castSort _ _ _)).trans ?_
      exact (Phrase.castSort_castSort _ _ _)
    exact hF ((key F).1 (hid ▸ (key (I F F)).2 hT))
  · refine hne ?_
    have hh := eq_of_heq hh
    rw [happly, happly, hh]
    refine congrArg (fun x => Phrase.castSort _ x) ?_
    change Phrase.con _ _ = Phrase.con _ _
    congr 1
    funext i
    exact HornEquality.bind_term_eq (fun x => hterm x) _ _ _ rfl
  · refine hne ?_
    have hh := eq_of_heq hh
    rw [happly, happly, hh]
    refine congrArg (fun x => Phrase.castSort _ x) ?_
    change Phrase.con _ _ = Phrase.con _ _
    congr 1
    funext i
    exact HornEquality.bind_term_eq (fun x => hterm x) _ _ _ rfl

end Cslib.Logic
