/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.EntailmentSystem
public import Mathlib.ModelTheory.Syntax

/-! # Definite Horn programs with function symbols

A definite Horn program over a first-order language `L` is a set of rules `h :- b₁, …, bₙ` whose
atoms apply a relation symbol of `L` to terms of `L`. Facts are rules with an empty body. A program
may be any set of rules; a program in the usual sense is a finite one.

The Herbrand universe consists of the closed terms of `L` together with one additional constant
`★`. A Herbrand model is a set of atoms over the Herbrand universe closed under every instance of
every rule, where an instance substitutes elements of the Herbrand universe for the variables. A
program entails a ground atom of `L` if the atom belongs to every Herbrand model.

The usual definition adds a constant to the Herbrand universe only when `L` has none, so that the
universe is never empty. Adding `★` in every case gives the same entailment between programs and
ground atoms of `L` when `L` has a closed term (`entails_iff_forall_mem_closedModels`), and avoids
a case distinction.

This is the declarative (least Herbrand model) semantics of definite programs. It is not the
operational semantics of Prolog, whose depth-first search without occurs check is incomplete for
it. A query here is one ground atom; goals with variables, answered by substitutions, are not
represented.

## Main definitions

- `Atom`, `GroundAtom`, `HerbrandAtom`, `Rule`, `Program` : syntax.
- `Program.models` : the Herbrand models.
- `Program.Derives` : derivability by rule instances.
- `Program.closedModels` : sets of ground atoms closed under instances by closed terms of `L`.
- `entailmentSystem` : programs, ground atoms, and membership in every Herbrand model.

## Main statements

- `entails_iff_derives` : entailment is derivability.
- `entails_iff_forall_mem_closedModels` : when `L` has a closed term, entailment is membership in
  every set of ground atoms closed under instances by closed terms.

## References

* Wikipedia, *Herbrand structure*, section "Herbrand universe" (secondary source for adding a
  constant when the language has none; to be replaced by Lloyd, *Foundations of Logic
  Programming*).
-/

@[expose] public section

namespace Cslib.Logic.FirstOrderHorn

open FirstOrder

universe u v w

/-- An atom `R(t₁, …, tₙ)` with variables in `Var`. -/
structure Atom (L : Language.{u, v}) (Var : Type w) where
  /-- The number of arguments. -/
  arity : ℕ
  /-- The relation symbol. -/
  rel : L.Relations arity
  /-- The arguments. -/
  args : Fin arity → L.Term Var

/-- A ground atom: its arguments are closed terms. -/
abbrev GroundAtom (L : Language.{u, v}) : Type (max u v) := Atom L Empty

/-- An atom over the Herbrand universe: its arguments are closed terms of `L` extended by the
constant `★`, represented as the terms over the one variable `()`. -/
abbrev HerbrandAtom (L : Language.{u, v}) : Type (max u v) := Atom L Unit

/-- A rule `head :- body₁, …, bodyₙ`. -/
structure Rule (L : Language.{u, v}) (Var : Type w) where
  /-- The conclusion. -/
  head : Atom L Var
  /-- The premises. -/
  body : List (Atom L Var)

/-- A definite Horn program. -/
structure Program (L : Language.{u, v}) (Var : Type w) where
  /-- The rules of the program. -/
  rules : Set (Rule L Var)

variable {L : Language.{u, v}} {Var : Type w}

/-- Apply a substitution of terms for variables. -/
def Atom.subst {β : Type*} (σ : Var → L.Term β) (a : Atom L Var) : Atom L β :=
  ⟨a.arity, a.rel, fun i => (a.args i).subst σ⟩

/-- A ground atom as an atom over the Herbrand universe. -/
def GroundAtom.toHerbrand (g : GroundAtom L) : HerbrandAtom L :=
  ⟨g.arity, g.rel, fun i => (g.args i).relabel Empty.elim⟩

namespace Program

/-- The Herbrand models: sets of atoms over the Herbrand universe closed under every instance of
every rule. -/
def models (P : Program L Var) : Set (Set (HerbrandAtom L)) :=
  {M | ∀ r ∈ P.rules, ∀ σ : Var → L.Term Unit,
    (∀ b ∈ r.body, b.subst σ ∈ M) → r.head.subst σ ∈ M}

/-- Derivability: the head of a rule instance whose body atoms are derivable. -/
inductive Derives (P : Program L Var) : HerbrandAtom L → Prop
  | rule {r : Rule L Var} : r ∈ P.rules → (σ : Var → L.Term Unit) →
      (∀ b ∈ r.body, Derives P (b.subst σ)) → Derives P (r.head.subst σ)

/-- The sets of ground atoms closed under every instance of every rule by closed terms of `L`.
These are the Herbrand models in the usual sense when `L` has a closed term. -/
def closedModels (P : Program L Var) : Set (Set (GroundAtom L)) :=
  {M | ∀ r ∈ P.rules, ∀ σ : Var → L.Term Empty,
    (∀ b ∈ r.body, b.subst σ ∈ M) → r.head.subst σ ∈ M}

end Program

/-- Definite Horn programs over `L`: a program entails a ground atom if the atom belongs to every
Herbrand model of the program. -/
def entailmentSystem (L : Language.{u, v}) (Var : Type w) : EntailmentSystem where
  Theory := Program L Var
  Query := GroundAtom L
  Entails P g := ∀ M ∈ P.models, g.toHerbrand ∈ M

/-- Entailment is derivability. -/
theorem entails_iff_derives (P : Program L Var) (g : GroundAtom L) :
    (entailmentSystem L Var).Entails P g ↔ P.Derives g.toHerbrand := by
  sorry

/-- When `L` has a closed term, the additional constant of the Herbrand universe does not change
entailment: a ground atom is entailed exactly when it belongs to every set of ground atoms closed
under instances by closed terms of `L`. -/
theorem entails_iff_forall_mem_closedModels [Nonempty (L.Term Empty)] (P : Program L Var)
    (g : GroundAtom L) :
    (entailmentSystem L Var).Entails P g ↔ ∀ M ∈ P.closedModels, g ∈ M := by
  sorry

end Cslib.Logic.FirstOrderHorn
