/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.EntailmentSystem
public import Mathlib.ModelTheory.Semantics

/-! # Equational theories

An equation `s = t` between terms of a first-order language `L` holds in an `L`-structure if the
two terms have the same value under every assignment of the variables. A set of equations entails
an equation if the equation holds in every nonempty structure in which the set holds (Burris and
Sankappanavar, Chapter II, Definitions 1.1, 11.1 and 14.11; algebras have nonempty universes).

Only the function symbols of `L` matter: relation symbols do not occur in equations, so the
entailment relation is that of the language without them. Structures are taken in the universe
`max u v` of the language; an equation uses finitely many variables, so this does not restrict the
entailment relation, although that is not proved here.

Ground equations are the case `Var = Empty`: the terms are closed.

## Main definitions

- `Equation`, `Equation.Holds` : syntax and satisfaction.
- `entailmentSystem` : sets of equations, equations, and truth in every nonempty structure.
- `ofGround` : ground equations embed in equations with variables.

## References

* Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium edition,
  2012, Chapter II.
-/

@[expose] public section

namespace Cslib.Logic.Equational

open FirstOrder

universe u v w w'

/-- An equation `lhs = rhs` between terms with variables in `Var`. -/
structure Equation (L : Language.{u, v}) (Var : Type w) where
  /-- The left-hand side. -/
  lhs : L.Term Var
  /-- The right-hand side. -/
  rhs : L.Term Var

variable {L : Language.{u, v}} {Var : Type w}

/-- The equation holds in `M`: both sides have the same value under every assignment. -/
def Equation.Holds (e : Equation L Var) (M : Type*) [L.Structure M] : Prop :=
  ∀ v : Var → M, e.lhs.realize v = e.rhs.realize v

/-- Rename the variables of an equation. -/
def Equation.relabel {Var' : Type w'} (g : Var → Var') (e : Equation L Var) : Equation L Var' :=
  ⟨e.lhs.relabel g, e.rhs.relabel g⟩

/-- Equational logic over `L`: a set of equations entails an equation if the equation holds in
every nonempty structure in which every equation of the set holds. -/
def entailmentSystem (L : Language.{u, v}) (Var : Type w) : EntailmentSystem where
  Theory := Set (Equation L Var)
  Query := Equation L Var
  Entails E e := ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
    (∀ e' ∈ E, e'.Holds M) → e.Holds M

private theorem holds_relabel_elim {Var : Type w} (e : Equation L Empty) (M : Type*)
    [L.Structure M] : (e.relabel (Empty.elim : Empty → Var)).Holds M ↔ e.Holds M := by
  constructor
  · intro h v
    have := h (fun _ => e.lhs.realize v)
    simp only [Equation.relabel, Language.Term.realize_relabel] at this
    have hv : ((fun _ => e.lhs.realize v) ∘ (Empty.elim : Empty → Var)) = v :=
      funext fun x => x.elim
    rwa [hv] at this
  · intro h w
    simpa [Equation.relabel, Language.Term.realize_relabel] using h (w ∘ Empty.elim)

/-- Ground equations embed in equations with variables. -/
def ofGround (L : Language.{u, v}) (Var : Type w) :
    (entailmentSystem L Empty).ConservativeTranslation (entailmentSystem L Var) where
  onTheory E := Equation.relabel Empty.elim '' E
  onQuery := Equation.relabel Empty.elim
  entails_iff E e := by
    constructor
    · intro h M _ _ hE
      exact (holds_relabel_elim e M).1
        (h M fun e' he' => by
          obtain ⟨e'', he'', rfl⟩ := he'
          exact (holds_relabel_elim e'' M).2 (hE e'' he''))
    · intro h M _ _ hE
      exact (holds_relabel_elim e M).2
        (h M fun e' he' => (holds_relabel_elim e' M).1 (hE _ ⟨e', he', rfl⟩))

end Cslib.Logic.Equational
