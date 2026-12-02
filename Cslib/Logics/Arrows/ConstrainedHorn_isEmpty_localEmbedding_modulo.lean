/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # ConstrainedHorn.isEmpty_localEmbedding_modulo -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace ConstrainedHorn

variable {L : Language.{u, u}} {Pred Var : Type u} {arity : Pred → ℕ} {H : PhraseSort → Type}

/-- Filling the holes of a constructor application is filling those of its arguments. -/
private theorem bind_con_congr {S : Signature} {H : S.Sorts → Type} (c : S.Constructor)
    (args : ∀ p : S.Position c, Phrase S H (S.argSort c p)) (f g : ∀ t, H t → Closed S t)
    (h : ∀ p, (args p).bind f = (args p).bind g) : (Phrase.con c args).bind f = (Phrase.con c args).bind g := by
  rw [Phrase.bind_con, Phrase.bind_con]
  congr 1
  funext p
  exact h p

/-- The constructors that build terms and atoms take terms. -/
private theorem argSort_eq_term (c : Constructor L Pred Var)
    (h : (signature L Pred Var arity).result c = .term ∨ (signature L Pred Var arity).result c = .atom)
    (p : (signature L Pred Var arity).Position c) : (signature L Pred Var arity).argSort c p = .term := by
  cases c <;> first | rfl | exact p.elim | (rcases h with h | h <;> simp [signature] at h)

/-- Filling the holes of a term phrase is independent of the filler when there are no term holes. -/
private theorem bind_term_irrel (hH : IsEmpty (H .term)) :
    {s : PhraseSort} → (U : Phrase (signature L Pred Var arity) H s) → s = .term →
    ∀ f g : ∀ t, H t → Closed (signature L Pred Var arity) t, U.bind f = U.bind g
  | _, .hole h, hs, _, _ => by subst hs; exact hH.elim h
  | _, .con c args, hs, f, g =>
    bind_con_congr c args f g fun p => bind_term_irrel hH (args p) (argSort_eq_term c (Or.inl hs) p) f g

/-- A phrase of atom sort is a hole or an atom whose filling is independent of the filler. -/
private theorem bind_atom_cases (hH : IsEmpty (H .term)) {s : PhraseSort}
    (T : Phrase (signature L Pred Var arity) H s) (hs : s = .atom) :
    (∀ f g : ∀ t, H t → Closed (signature L Pred Var arity) t, T.bind f = T.bind g) ∨ ∃ h : H s, T = .hole h :=
  match s, T, hs with
  | _, .hole h, _ => Or.inr ⟨h, rfl⟩
  | _, .con c args, hs => Or.inl fun f g =>
    bind_con_congr c args f g fun p => bind_term_irrel hH (args p) (argSort_eq_term c (Or.inr hs) p) f g

end ConstrainedHorn

open FirstOrderLogic in
/-- No local embedding goes from first-order logic modulo the structures isomorphic to `D` to constrained Horn clauses over `D`: constrained Horn queries are atoms, and an atom has no template for implication. No hypotheses are needed beyond those of the statement. -/
theorem ConstrainedHorn.isEmpty_localEmbedding_modulo (L : Language.{u, u}) (D : Type u) [L.Structure D] [Nonempty D]
    (Pred Var : Type u) (arity : Pred → ℕ) :
    IsEmpty (LocalEmbedding
      (Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) (fun M _ => Nonempty (M ≃[L] D)) Var)
      (ConstrainedHorn.syntacticLogic L D Pred Var arity)) := by
  refine ⟨fun e => ?_⟩
  let B := ConstrainedHorn.syntacticLogic L D Pred Var arity
  let A := Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) (fun M _ => Nonempty (M ≃[L] D)) Var
  let S := FirstOrderLogic.signature (L.sum (ConstrainedHorn.predicateLanguage arity)) Var
  let bot : Closed S .formula := .con (S := S) FirstOrderLogic.Constructor.falsum fun p => (p : PEmpty).elim
  let top : Closed S .formula := .con (S := S) FirstOrderLogic.Constructor.imp fun _ => bot
  let neg : Closed S .formula := .con (S := S) FirstOrderLogic.Constructor.imp fun b => cond b bot top
  let _ : (ConstrainedHorn.predicateLanguage arity).Structure D := ⟨fun f => PEmpty.elim f, fun _ _ => False⟩
  obtain ⟨v⟩ : Nonempty (Var → D) := ⟨fun _ => Classical.arbitrary D⟩
  have hbot : ¬ A.Entails ∅ bot := fun h => h D ⟨Language.Equiv.refl L D⟩ (fun φ hφ => absurd hφ (Set.notMem_empty φ)) v
  have htop : A.Entails ∅ top := fun M _ _ _ _ _ v hf => hf
  have hneg : ¬ A.Entails ∅ neg := fun h => h D ⟨Language.Equiv.refl L D⟩ 
    (fun φ hφ => absurd hφ (Set.notMem_empty φ)) v (fun hf => hf)
  have key : ∀ q, A.Entails ∅ q ↔ B.Entails ∅ (e.onQuery q) := fun q => by
    have := (e.entails_iff ∅ q trivial).symm
    rw [Set.image_empty] at this
    exact this
  have hs : e.translation.onSort (S.result FirstOrderLogic.Constructor.imp) = .atom := e.onSort_query
  have hH : IsEmpty {p : Bool // e.translation.onSort (S.argSort FirstOrderLogic.Constructor.imp p) =
      .term} := ⟨fun p => by have := p.2.symm.trans hs; exact nomatch this⟩
  have happly : ∀ args, e.onQuery (Phrase.con (S := S) FirstOrderLogic.Constructor.imp args) =
      ((e.translation.template FirstOrderLogic.Constructor.imp).bind
        fun _ i => (e.translation.apply (args i.1)).castSort i.2).castSort e.onSort_query := fun args => by
    rfl
  rcases bind_atom_cases (H := fun t => {p : Bool // e.translation.onSort (S.argSort FirstOrderLogic.Constructor.imp p) = t})
    hH (e.translation.template FirstOrderLogic.Constructor.imp) hs with hind | ⟨h, hh⟩
  · have e1 : e.onQuery neg = e.onQuery top := by
      exact (happly _).trans ((congrArg (fun p => p.castSort e.onSort_query) (hind _ _)).trans (happly _).symm)
    exact hneg ((key _).2 (e1 ▸ (key _).1 htop))
  · have e2 : e.onQuery top = e.onQuery bot := by
      refine (happly _).trans ?_
      rw [hh]
      rfl
    exact hbot ((key _).2 (e2 ▸ (key _).1 htop))

end Cslib.Logic
