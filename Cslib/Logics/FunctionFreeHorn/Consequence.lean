/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Coalgebra
public import Cslib.Logics.FunctionFreeHorn.Match
public import Cslib.Logics.Propositional.Horn.Consequence

/-! # Function-free Horn programs as an entailment system

A theory is a safe program together with a finite set of input facts whose predicates do not occur
in rule heads (the input, or extensional, predicates). It entails a ground atom if the atom belongs
to every Herbrand model of the program that contains the input facts, where Herbrand models are
closed under matches of rules (`Program.matchModels`).

Safety (every head variable occurs in the body) is part of the theory, so the entailed atoms use
only constants that occur in the program or the input, and do not depend on which other constants
exist. A query is one ground atom, not the whole output relation of a program.

## Main definitions

- `Theory` : a safe program with input facts over predicates that are not rule heads.
- `entailmentSystem` : theories, ground atoms, and membership in every Herbrand model.
- `Program.matchGroundAll`, `toHorn` : the embedding into propositional Horn programs over ground
  atoms, by taking all matches of all rules.
- `ofFinProgram`, `ofFinHorn` : the embedding of finite propositional Horn programs, reading each
  atom as a predicate applied to no arguments.

## Main statements

- `entails_iff_matchDerives` : entailment is derivability by matches.
- `entails_iff_derives` : when there is a constant, entailment is derivability by total
  assignments.

## References

* Markus Krötzsch, *Knowledge Graphs*, lecture 7 (Datalog), TU Dresden, 2025, Definitions 7.1,
  7.2, 7.4, 7.6 and 7.7. Safety (range restriction) and the split into input and derived
  predicates are as in Abiteboul, Hull and Vianu, *Foundations of Databases*, chapter 12, which
  was not consulted.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w}

/-- A theory of function-free Horn logic: a safe program and a finite set of input facts whose
predicates do not occur in the head of any rule. -/
structure Theory (Pred : Type u) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] where
  /-- The rules. -/
  program : Program Pred Var Const
  /-- The input facts. -/
  facts : Finset (GroundAtom Pred Const)
  /-- Every head variable of every rule occurs in the body of the rule. -/
  safe : program.Safe
  /-- No rule derives an atom of an input predicate. -/
  extensional : ∀ g ∈ facts, ∀ r ∈ program.rules, r.head.pred ≠ g.pred

/-- Function-free Horn logic: a theory entails a ground atom if the atom belongs to every Herbrand
model of the program that contains the input facts. -/
def entailmentSystem (Pred : Type u) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] : EntailmentSystem where
  Theory := Theory Pred Var Const
  Query := GroundAtom Pred Const
  Entails T g := ∀ M ∈ T.program.matchModels, ↑T.facts ⊆ M → g ∈ M

section

variable [DecidableEq Var] [DecidableEq Const]

/-- Entailment is derivability by matches. -/
theorem entails_iff_matchDerives (T : Theory Pred Var Const) (g : GroundAtom Pred Const) :
    (entailmentSystem Pred Var Const).Entails T g ↔ T.program.MatchDerives T.facts g :=
  (T.program.matchDerives_iff_forall_mem_matchModels T.facts g).symm

/-- When there is a constant, entailment is derivability by total assignments. -/
theorem entails_iff_derives [Nonempty Const] (T : Theory Pred Var Const)
    (g : GroundAtom Pred Const) :
    (entailmentSystem Pred Var Const).Entails T g ↔ T.program.Derives T.facts g :=
  (entails_iff_matchDerives T g).trans (T.program.matchDerives_iff_derives T.facts g)

/-- The propositional program on ground atoms: a fact clause for each input fact, and for each
match of each rule the clause from the matched body atoms to the matched head atom. -/
def Program.matchGroundAll (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    Horn.Program (GroundAtom Pred Const) where
  clauses := {c | (c.body = ∅ ∧ c.head ∈ X) ∨
    ∃ r ∈ P.rules, ∃ σ : Var → Option Const, r.head.Matches σ c.head ∧
      (∀ b ∈ r.body, ∃ g ∈ c.body, b.Matches σ g) ∧ ∀ g ∈ c.body, ∃ b ∈ r.body, b.Matches σ g}

/-- Taking all matches embeds function-free Horn logic in propositional Horn programs over ground
atoms. -/
def toHorn (Pred : Type u) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (Horn.entailmentSystem (GroundAtom Pred Const)) where
  onTheory T := T.program.matchGroundAll T.facts
  onQuery := id
  entails_iff T g := by
    sorry

end

/-- A finite propositional Horn program as a function-free Horn program: each atom is a predicate
applied to no arguments. -/
def ofFinProgram {Atom : Type u} (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] (P : Horn.FinProgram Atom) : Program Atom Var Const where
  rules := P.clauses.image fun c => ⟨⟨c.head, []⟩, c.body.image fun a => ⟨a, []⟩⟩

/-- The program of a propositional program has no variables, so it is safe. -/
theorem ofFinProgram_safe {Atom : Type u} (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] (P : Horn.FinProgram Atom) :
    (ofFinProgram Var Const P).Safe := by
  sorry

/-- Finite propositional Horn programs embed in function-free Horn logic, with no input facts. -/
def ofFinHorn (Atom : Type u) (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] :
    (Horn.finEntailmentSystem Atom).ConservativeTranslation (entailmentSystem Atom Var Const) where
  onTheory P :=
    { program := ofFinProgram Var Const P
      facts := ∅
      safe := ofFinProgram_safe Var Const P
      extensional := fun _ hg => absurd hg (Finset.notMem_empty _) }
  onQuery a := ⟨a, []⟩
  entails_iff P a := by
    sorry

end Cslib.Logic.FunctionFreeHorn
