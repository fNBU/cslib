/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Init
public import Mathlib.Logic.Equiv.Defs

/-! # Consequence systems and embeddings

A consequence system is a type of theories, a type of queries, and a relation saying which
queries a theory entails. An embedding of `A` into `B` translates theories and queries such that
entailment in `A` holds exactly when entailment of the translations holds in `B`: every question
about `A` has an encoding in `B` with the same answer.

## Main definitions

- `ConsequenceSystem` : theories, queries and entailment.
- `ConsequenceSystem.Embedding` : a translation that preserves and reflects entailment.
- `ConsequenceSystem.Embedding.refl`, `ConsequenceSystem.Embedding.trans` : identity and
  composition.
- `ConsequenceSystem.Isomorphism` : bijections on theories and queries that preserve and reflect
  entailment.
- `ConsequenceSystem.Embedding.Agrees` : two embeddings with the same source and target translate
  every theory to theories with the same consequences, and every query to queries with the same
  entailing theories. This is the sense in which a triangle of embeddings commutes.
-/

@[expose] public section

namespace Cslib.Logic

universe u v u' v' u'' v''

/-- A type of theories, a type of queries, and the entailment relation between them. -/
structure ConsequenceSystem where
  /-- What is asserted: a program, a set of axioms. -/
  Theory : Type u
  /-- What is asked. -/
  Query : Type v
  /-- `Entails T q`: theory `T` entails query `q`. -/
  Entails : Theory → Query → Prop

namespace ConsequenceSystem

/-- A translation of theories and queries that preserves and reflects entailment. -/
structure Embedding (A : ConsequenceSystem.{u, v}) (B : ConsequenceSystem.{u', v'}) where
  /-- Translation of theories. -/
  onTheory : A.Theory → B.Theory
  /-- Translation of queries. -/
  onQuery : A.Query → B.Query
  /-- Entailment in `A` is entailment of the translations in `B`. -/
  entails_iff (T : A.Theory) (q : A.Query) : B.Entails (onTheory T) (onQuery q) ↔ A.Entails T q

namespace Embedding

/-- The identity embedding. -/
@[refl]
def refl (A : ConsequenceSystem.{u, v}) : A.Embedding A where
  onTheory := id
  onQuery := id
  entails_iff _ _ := Iff.rfl

/-- Composition of embeddings. -/
@[trans]
def trans {A : ConsequenceSystem.{u, v}} {B : ConsequenceSystem.{u', v'}}
    {C : ConsequenceSystem.{u'', v''}} (f : A.Embedding B) (g : B.Embedding C) :
    A.Embedding C where
  onTheory := g.onTheory ∘ f.onTheory
  onQuery := g.onQuery ∘ f.onQuery
  entails_iff T q := (g.entails_iff _ _).trans (f.entails_iff T q)

/-- `f` and `g` agree: the translations of a theory entail the same queries, and the translations
of a query are entailed by the same theories. -/
def Agrees {A : ConsequenceSystem.{u, v}} {B : ConsequenceSystem.{u', v'}} (f g : A.Embedding B) :
    Prop :=
  (∀ T q, B.Entails (f.onTheory T) q ↔ B.Entails (g.onTheory T) q) ∧
    ∀ T q, B.Entails T (f.onQuery q) ↔ B.Entails T (g.onQuery q)

end Embedding

/-- An isomorphism of consequence systems: bijections on theories and on queries that preserve and
reflect entailment. Two presentations of one logic are related by an isomorphism. -/
structure Isomorphism (A : ConsequenceSystem.{u, v}) (B : ConsequenceSystem.{u', v'}) where
  /-- The bijection on theories. -/
  onTheory : A.Theory ≃ B.Theory
  /-- The bijection on queries. -/
  onQuery : A.Query ≃ B.Query
  /-- Entailment in `A` is entailment of the images in `B`. -/
  entails_iff (T : A.Theory) (q : A.Query) : B.Entails (onTheory T) (onQuery q) ↔ A.Entails T q

namespace Isomorphism

variable {A : ConsequenceSystem.{u, v}} {B : ConsequenceSystem.{u', v'}}

/-- An isomorphism is an embedding. -/
def toEmbedding (e : A.Isomorphism B) : A.Embedding B where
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

end ConsequenceSystem

end Cslib.Logic
