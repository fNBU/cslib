/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.EntailmentSystem
public import Mathlib.ModelTheory.Semantics

/-! # Universal Horn logic with equality

An atom is a relation symbol applied to terms, or an equation between terms. A rule
`h :- b₁, …, bₙ` holds in a structure if, under every assignment satisfying the body atoms, the
head atom is satisfied. A set of rules entails an atom if the atom holds, under every assignment,
in every nonempty structure in which the rules hold. This is first-order consequence restricted to
universally quantified Horn clauses with equality.

This is not the semantics of egglog. An egglog program denotes the fixpoint of an operator on a
database of partial functions, in which conflicting outputs are merged and fresh identifiers are
created, and its queries are patterns matched against that database (Zhang et al., Sections 3.2
and 4.2). Here function symbols are total, there is no merge, and a query is one atom read
universally. The two are related only for the fragment discussed in Section 7 of that paper.

## Main definitions

- `Atom`, `Rule` : syntax.
- `Atom.toFormula`, `Atom.Holds`, `Rule.Holds` : satisfaction.
- `entailmentSystem` : sets of rules, atoms, and truth in every nonempty structure.

## References

* Yihong Zhang, Yisu Remy Wang, Oliver Flatt, David Cao, Philip Zucker, Eli Rosenthal, Zachary
  Tatlock and Max Willsey, *Better Together: Unifying Datalog and Equality Saturation*, PLDI 2023.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder FirstOrder.Language

universe u v w

/-- An atom: `R(t₁, …, tₙ)` or `s = t`. -/
inductive Atom (L : Language.{u, v}) (Var : Type w) where
  /-- A relation symbol applied to terms. -/
  | rel {n : ℕ} (R : L.Relations n) (args : Fin n → L.Term Var)
  /-- An equation between terms. -/
  | eq (lhs rhs : L.Term Var)

/-- A rule `head :- body₁, …, bodyₙ`. -/
structure Rule (L : Language.{u, v}) (Var : Type w) where
  /-- The conclusion. -/
  head : Atom L Var
  /-- The premises. -/
  body : List (Atom L Var)

variable {L : Language.{u, v}} {Var : Type w}

/-- An atom as a first-order formula. -/
def Atom.toFormula : Atom L Var → L.Formula Var
  | .rel R args => Relations.formula R args
  | .eq lhs rhs => Term.equal lhs rhs

/-- The atom is satisfied in `M` under the assignment `v`. -/
def Atom.Holds (a : Atom L Var) (M : Type*) [L.Structure M] (v : Var → M) : Prop :=
  a.toFormula.Realize v

/-- The rule holds in `M`: every assignment satisfying the body satisfies the head. -/
def Rule.Holds (r : Rule L Var) (M : Type*) [L.Structure M] : Prop :=
  ∀ v : Var → M, (∀ b ∈ r.body, b.Holds M v) → r.head.Holds M v

/-- Horn clauses with equality over `L`: a set of rules entails an atom if the atom is satisfied
under every assignment in every nonempty structure in which every rule holds. -/
def entailmentSystem (L : Language.{u, v}) (Var : Type w) : EntailmentSystem where
  Theory := Set (Rule L Var)
  Query := Atom L Var
  Entails T a := ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
    (∀ r ∈ T, r.Holds M) → ∀ v : Var → M, a.Holds M v

end Cslib.Logic.HornEquality
