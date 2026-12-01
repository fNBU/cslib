/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Mathlib.ModelTheory.Syntax

/-! # Definite Horn programs with function symbols

A definite Horn program over a first-order language `L` is a set of rules `h :- b₁, …, bₙ` whose
atoms apply a relation symbol of `L` to terms of `L` (e.g. the logic of pure Prolog programs). A
ground atom has closed terms as arguments. A Herbrand model is a set of ground atoms closed under
every instance of every rule, where an instance substitutes closed terms for the variables. A
program entails a ground atom if the atom belongs to every Herbrand model.

Facts are rules with an empty body.

## Main definitions

- `Atom`, `GroundAtom`, `Rule`, `Program` : syntax.
- `Program.models` : the Herbrand models.
- `Program.Derives` : derivability by rule instances.
- `consequenceSystem` : programs, ground atoms, and membership in every Herbrand model.

## Main statements

- `entails_iff_derives` : entailment is derivability.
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

/-- Apply a substitution of closed terms for variables, giving a ground atom. -/
def Atom.subst (σ : Var → L.Term Empty) (a : Atom L Var) : GroundAtom L :=
  ⟨a.arity, a.rel, fun i => (a.args i).subst σ⟩

namespace Program

/-- The Herbrand models: sets of ground atoms closed under every instance of every rule. -/
def models (P : Program L Var) : Set (Set (GroundAtom L)) :=
  {M | ∀ r ∈ P.rules, ∀ σ : Var → L.Term Empty,
    (∀ b ∈ r.body, b.subst σ ∈ M) → r.head.subst σ ∈ M}

/-- Derivability: the head of a rule instance whose body atoms are derivable. -/
inductive Derives (P : Program L Var) : GroundAtom L → Prop
  | rule {r : Rule L Var} : r ∈ P.rules → (σ : Var → L.Term Empty) →
      (∀ b ∈ r.body, Derives P (b.subst σ)) → Derives P (r.head.subst σ)

end Program

/-- Definite Horn programs over `L`: a program entails a ground atom if the atom belongs to every
Herbrand model of the program. -/
def consequenceSystem (L : Language.{u, v}) (Var : Type w) : ConsequenceSystem where
  Theory := Program L Var
  Query := GroundAtom L
  Entails P g := ∀ M ∈ P.models, g ∈ M

/-- Entailment is derivability. -/
theorem entails_iff_derives (P : Program L Var) (g : GroundAtom L) :
    (consequenceSystem L Var).Entails P g ↔ P.Derives g := by
  constructor
  · intro h
    exact h {g | P.Derives g} fun r hr σ hb => Program.Derives.rule hr σ hb
  · intro h M hM
    induction h with
    | rule hr σ _ ih => exact hM _ hr σ ih

end Cslib.Logic.FirstOrderHorn
