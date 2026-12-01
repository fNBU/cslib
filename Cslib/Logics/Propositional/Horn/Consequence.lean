/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Cslib.Logics.Propositional.Horn.NaiveEvaluation

/-! # Propositional definite Horn programs as consequence systems

A program entails an atom if the atom belongs to every model of the program.

## Main definitions

- `consequenceSystem` : programs with any set of clauses.
- `finConsequenceSystem` : programs with finitely many clauses.
- `finEmbedding` : the embedding of finite programs into all programs.

## Main statements

- `entails_iff_derives` : entailment is derivability from no hypotheses.
-/

@[expose] public section

namespace Cslib.Logic.Horn

universe u

/-- Propositional definite Horn programs over `Atom`: a program entails an atom if the atom
belongs to every model of the program. -/
def consequenceSystem (Atom : Type u) : ConsequenceSystem where
  Theory := Program Atom
  Query := Atom
  Entails P a := ∀ I ∈ P.models, a ∈ I

/-- Entailment is derivability from no hypotheses. -/
theorem entails_iff_derives {Atom : Type u} (P : Program Atom) (a : Atom) :
    (consequenceSystem Atom).Entails P a ↔ P.Derives ∅ a := by
  constructor
  · intro h
    exact h _ (P.setOf_derives_mem_models ∅)
  · intro h I hI
    exact P.derives_subset_of_mem_models hI (Set.empty_subset _) h

/-- Finite propositional definite Horn programs over `Atom`, with entailment as in
`consequenceSystem`. -/
def finConsequenceSystem (Atom : Type u) : ConsequenceSystem where
  Theory := FinProgram Atom
  Query := Atom
  Entails P a := ∀ I ∈ P.toProgram.models, a ∈ I

/-- Finite programs embed in all programs. -/
def finEmbedding (Atom : Type u) :
    (finConsequenceSystem Atom).Embedding (consequenceSystem Atom) where
  onTheory := FinProgram.toProgram
  onQuery := id
  entails_iff _ _ := Iff.rfl

end Cslib.Logic.Horn
