/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Init
public import Mathlib.Logic.Equiv.Defs

/-! # Entailment systems and conservative translations

An entailment system is a type of theories, a type of queries, and a relation saying which
queries a theory entails. Theories and queries are unrelated types, and the relation is not
required to satisfy reflexivity, monotonicity or cut, so this is weaker than a deductive system
in the sense of Jeřábek, Definition 2.1.

A conservative translation of `A` into `B` translates theories and queries such that entailment in
`A` holds exactly when entailment of the translations holds in `B`. It generalises Jeřábek's
Definition 2.2, where one map on formulas is applied to every member of a theory: here the map on
theories may be any function. By his Theorem 2.4 conservative translations exist between almost
any two logics, so the existence of one says little; `Cslib.Logic.LocalEmbedding` is the
restricted notion.

## Main definitions

- `EntailmentSystem` : theories, queries and entailment.
- `EntailmentSystem.ConservativeTranslation` : a translation that preserves and reflects
  entailment, with `refl` and `trans`.
- `EntailmentSystem.Isomorphism` : bijections on theories and queries that preserve and reflect
  entailment.
- `EntailmentSystem.ConservativeTranslation.Agrees` : two translations with the same source and
  target translate every theory to theories with the same consequences, and every query to
  queries with the same entailing theories. This is the sense in which a triangle of translations
  commutes.

## References

* Emil Jeřábek, *The ubiquity of conservative translations*, Review of Symbolic Logic 5(4), 2012.
-/

@[expose] public section

namespace Cslib.Logic

universe u v u' v' u'' v''

/-- A type of theories, a type of queries, and the entailment relation between them. No structural
law (reflexivity, monotonicity, cut) is required. -/
structure EntailmentSystem where
  /-- What is asserted: a program, a set of axioms. -/
  Theory : Type u
  /-- What is asked. -/
  Query : Type v
  /-- `Entails T q`: theory `T` entails query `q`. -/
  Entails : Theory → Query → Prop

namespace EntailmentSystem

/-- A translation of theories and queries that preserves and reflects entailment (a conservative
translation in the sense of Jeřábek, Definition 2.2, with an arbitrary map on theories). -/
structure ConservativeTranslation (A : EntailmentSystem.{u, v}) (B : EntailmentSystem.{u', v'})
    where
  /-- Translation of theories. -/
  onTheory : A.Theory → B.Theory
  /-- Translation of queries. -/
  onQuery : A.Query → B.Query
  /-- Entailment in `A` is entailment of the translations in `B`. -/
  entails_iff (T : A.Theory) (q : A.Query) : B.Entails (onTheory T) (onQuery q) ↔ A.Entails T q

namespace ConservativeTranslation

/-- The identity translation. -/
@[refl]
def refl (A : EntailmentSystem.{u, v}) : A.ConservativeTranslation A where
  onTheory := id
  onQuery := id
  entails_iff _ _ := Iff.rfl

/-- Composition of translations. -/
@[trans]
def trans {A : EntailmentSystem.{u, v}} {B : EntailmentSystem.{u', v'}}
    {C : EntailmentSystem.{u'', v''}} (f : A.ConservativeTranslation B)
    (g : B.ConservativeTranslation C) :
    A.ConservativeTranslation C where
  onTheory := g.onTheory ∘ f.onTheory
  onQuery := g.onQuery ∘ f.onQuery
  entails_iff T q := (g.entails_iff _ _).trans (f.entails_iff T q)

/-- `f` and `g` agree: the translations of a theory entail the same queries, and the translations
of a query are entailed by the same theories. -/
def Agrees {A : EntailmentSystem.{u, v}} {B : EntailmentSystem.{u', v'}}
    (f g : A.ConservativeTranslation B) :
    Prop :=
  (∀ T q, B.Entails (f.onTheory T) q ↔ B.Entails (g.onTheory T) q) ∧
    ∀ T q, B.Entails T (f.onQuery q) ↔ B.Entails T (g.onQuery q)

end ConservativeTranslation

/-- An isomorphism of consequence systems: bijections on theories and on queries that preserve and
reflect entailment. Two presentations of one logic are related by an isomorphism. -/
structure Isomorphism (A : EntailmentSystem.{u, v}) (B : EntailmentSystem.{u', v'}) where
  /-- The bijection on theories. -/
  onTheory : A.Theory ≃ B.Theory
  /-- The bijection on queries. -/
  onQuery : A.Query ≃ B.Query
  /-- Entailment in `A` is entailment of the images in `B`. -/
  entails_iff (T : A.Theory) (q : A.Query) : B.Entails (onTheory T) (onQuery q) ↔ A.Entails T q

namespace Isomorphism

variable {A : EntailmentSystem.{u, v}} {B : EntailmentSystem.{u', v'}}

/-- An isomorphism is a conservative translation. -/
def toConservativeTranslation (e : A.Isomorphism B) : A.ConservativeTranslation B where
  onTheory := e.onTheory
  onQuery := e.onQuery
  entails_iff := e.entails_iff

/-- The inverse isomorphism. -/
def symm (e : A.Isomorphism B) : B.Isomorphism A where
  onTheory := e.onTheory.symm
  onQuery := e.onQuery.symm
  entails_iff T q := by
    have := e.entails_iff (e.onTheory.symm T) (e.onQuery.symm q)
    simpa using this.symm

end Isomorphism

end EntailmentSystem

end Cslib.Logic
