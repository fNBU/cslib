/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Mathlib.ModelTheory.Semantics

/-! # Constrained Horn clauses

A constrained Horn clause `h :- b₁, …, bₙ, φ` has atoms that apply an uninterpreted predicate to
terms of a first-order language `L`, and a constraint `φ` that is a formula of `L`. The terms and
the constraint are evaluated in a fixed `L`-structure `D` (e.g. the integers). An interpretation
is a set of facts: predicates applied to elements of `D`. It satisfies a clause if, under every
assignment that makes the constraint true in `D` and puts the body atoms in the interpretation,
the head atom is in the interpretation. A set of clauses entails a closed atom if the atom's fact
is in every interpretation satisfying the clauses.

## Main definitions

- `Atom`, `Clause` : syntax.
- `Atom.eval`, `Clause.Holds` : evaluation in `D` and satisfaction by an interpretation.
- `consequenceSystem` : sets of clauses, closed atoms, and membership in every satisfying
  interpretation.
-/

@[expose] public section

namespace Cslib.Logic.ConstrainedHorn

open FirstOrder

universe u v w x y

/-- An atom `p(t₁, …, tₙ)`: an uninterpreted predicate applied to terms of `L`. -/
structure Atom (L : Language.{u, v}) (Pred : Type w) (Var : Type x) where
  /-- The predicate symbol. -/
  pred : Pred
  /-- The arguments. -/
  args : List (L.Term Var)

/-- A clause `head :- body₁, …, bodyₙ, constraint`. -/
structure Clause (L : Language.{u, v}) (Pred : Type w) (Var : Type x) where
  /-- The conclusion. -/
  head : Atom L Pred Var
  /-- The premises that are atoms. -/
  body : List (Atom L Pred Var)
  /-- The premise that is a formula of the background language. -/
  constraint : L.Formula Var

variable {L : Language.{u, v}} {Pred : Type w} {Var : Type x} {D : Type y} [L.Structure D]

/-- The fact denoted by an atom under an assignment: the predicate with the values of the
arguments. -/
def Atom.eval (a : Atom L Pred Var) (v : Var → D) : Pred × List D :=
  (a.pred, a.args.map fun t => t.realize v)

/-- The interpretation `I` satisfies the clause. -/
def Clause.Holds (c : Clause L Pred Var) (I : Set (Pred × List D)) : Prop :=
  ∀ v : Var → D, c.constraint.Realize v → (∀ b ∈ c.body, b.eval v ∈ I) → c.head.eval v ∈ I

/-- Constrained Horn clauses over the background structure `D`: a set of clauses entails a closed
atom if the atom's fact is in every interpretation satisfying the clauses. -/
def consequenceSystem (L : Language.{u, v}) (D : Type y) [L.Structure D] (Pred : Type w)
    (Var : Type x) : ConsequenceSystem where
  Theory := Set (Clause L Pred Var)
  Query := Atom L Pred Empty
  Entails T q := ∀ I : Set (Pred × List D), (∀ c ∈ T, c.Holds I) → q.eval (default : Empty → D) ∈ I

end Cslib.Logic.ConstrainedHorn
