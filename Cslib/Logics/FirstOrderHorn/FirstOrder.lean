/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Cslib.Logics.FirstOrderHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Definite Horn programs with function symbols embed in first-order logic

A rule becomes the universal closure of `body₁ ⊓ … ⊓ bodyₙ ⟹ head`, and a ground atom becomes an
atomic sentence. A ground atom belongs to every Herbrand model of the program exactly when its
sentence is true in every first-order model of the translated theory.

No condition on `L` is needed: the Herbrand universe is never empty, as first-order models are
never empty.

## Main definitions

- `Atom.toFormula`, `Rule.toSentence`, `Program.theory` : the translation.
- `toFirstOrder` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.FirstOrderHorn

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {Var : Type w}

/-- An atom as a first-order formula. -/
def Atom.toFormula (a : Atom L Var) : L.Formula Var :=
  Relations.formula a.rel a.args

/-- A rule as the universal closure of `body → head`. -/
noncomputable def Rule.toSentence [DecidableEq Var] (r : Rule L Var) : L.Sentence :=
  FunctionFreeHorn.forallClosure
    (((r.body.map Atom.toFormula).foldr (· ⊓ ·) ⊤).imp r.head.toFormula)

/-- The first-order theory of a program. -/
noncomputable def Program.theory [DecidableEq Var] (P : Program L Var) : L.Theory :=
  Rule.toSentence '' P.rules


theorem Atom.realize_toFormula {M : Type*} [L.Structure M] {α : Type*} (a : Atom L α) (v : α → M) :
    a.toFormula.Realize v ↔ Structure.RelMap a.rel (fun i => (a.args i).realize v) := by
  simp [Atom.toFormula]

theorem realize_foldr_inf {M : Type*} [L.Structure M] {α : Type*} (l : List (L.Formula α))
    (v : α → M) :
    (l.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

theorem realize_toSentence_iff [DecidableEq Var] {M : Type*} [L.Structure M] [Nonempty M]
    (r : Rule L Var) :
    M ⊨ r.toSentence ↔ ∀ v : Var → M,
      (∀ b ∈ r.body, b.toFormula.Realize v) → r.head.toFormula.Realize v := by
  rw [Rule.toSentence, FunctionFreeHorn.realize_forallClosure]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, realize_foldr_inf]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Definite Horn programs over `L` embed in first-order logic over `L`. -/
noncomputable def toFirstOrder (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] :
    (entailmentSystem L Var).ConservativeTranslation (firstOrderEntailmentSystem L) where
  onTheory := Program.theory
  onQuery := Atom.toFormula
  entails_iff P g := by
    sorry

end Cslib.Logic.FirstOrderHorn
