/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.ConstrainedHorn.Modulo
public import Cslib.Logics.ConstrainedHorn.FunctionFreeHorn
public import Cslib.Logics.ConstrainedHorn.Local
public import Cslib.Logics.Equational.Local
public import Cslib.Logics.FirstOrder.Local
public import Cslib.Logics.FirstOrderHorn.Local
public import Cslib.Logics.FunctionFreeHorn.Local
public import Cslib.Logics.HigherOrder.FirstOrder
public import Cslib.Logics.HigherOrder.Local
public import Cslib.Logics.HornEquality.Local
public import Cslib.Logics.Propositional.Horn.Consequence

/-! # The logics as syntactic logics, and which arrows are local

Each logic of `Cslib/Logics` is presented as a `SyntacticLogic` (propositional Horn programs here, the others in the `Local.lean` file of their directory), and each embedding is to be restated as a `LocalEmbedding` or shown not to be one. The local embeddings and the non-existence statements below are stated with `sorry`.

A `SyntacticLogic` says which sets of sentences are its theories. Finite propositional Horn and propositional Horn have the same syntax and entailment and differ in that field.

## Expected classification of the arrows

Local (each constructor has a template):
- finite propositional Horn → function-free Horn (`FunctionFreeHorn.localOfHorn`)
- function-free Horn → Horn with function symbols (`FirstOrderHorn.localOfFunctionFree`)
- function-free Horn → constrained Horn clauses (`ConstrainedHorn.localOfFunctionFree`)
- ground equations → equational theories (`Equational.localOfGround`, proved)
- equational theories → Horn with equality (`HornEquality.localOfEquational`)
- Horn with function symbols → Horn with equality (`HornEquality.localOfFirstOrderHorn`)
- Horn with equality → first-order logic (`FirstOrderLogic.localOfHornEquality`), provided first-order theories are sets of formulas whose free variables are read as universally quantified; with sentences only, the closure of a rule depends on which variables occur in it
- constrained Horn clauses → first-order logic modulo theories (`Modulo.localOfConstrainedHorn`), with the same proviso
- first-order logic → first-order logic modulo theories (`Modulo.localOfFirstOrder`)
- first-order logic → higher-order logic (`HigherOrder.localOfFirstOrder`)

Not local:
- function-free Horn → propositional Horn by grounding: one rule becomes all its instances (`Horn.isEmpty_localEmbedding_functionFree`)

Expected separations:
- Horn with equality → Horn with function symbols: equality needs congruence axioms for every symbol (`FirstOrderHorn.isEmpty_localEmbedding_hornEquality`)
- first-order logic → Horn with function symbols: no template for negation or disjunction (`FirstOrderHorn.isEmpty_localEmbedding_firstOrder`)
- higher-order logic → first-order logic: first-order logic is compact, higher-order logic with standard semantics is not (`FirstOrderLogic.isEmpty_localEmbedding_higherOrder`)
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder

universe u v w x

/-! ### Propositional definite Horn programs, in full -/

namespace Horn

/-- The sorts of phrases of propositional Horn programs. -/
inductive PhraseSort where
  /-- Atoms. -/
  | atom
  /-- Clauses. -/
  | clause

/-- The constructors: one atom for each element of `Atom`, and for each `n` the clause with a head and `n` body atoms. -/
inductive Constructor (Atom : Type u) where
  /-- The atom `a`. -/
  | atom (a : Atom)
  /-- The clause `head :- body₁, …, bodyₙ`. -/
  | clause (n : ℕ)

/-- The syntax of propositional Horn programs over `Atom`. The positions of a clause are the head (`none`) and the body atoms (`some j`). -/
def signature (Atom : Type u) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor Atom
  Position
    | .atom _ => PEmpty
    | .clause n => Option (Fin n)
  argSort _ _ := .atom
  result
    | .atom _ => .atom
    | .clause _ => .clause

/-- What a closed phrase of each sort denotes. -/
def Denotation (Atom : Type u) : PhraseSort → Type u
  | .atom => Atom
  | .clause => DefiniteClause Atom

/-- The atom or clause a closed phrase denotes. -/
def denote {Atom : Type u} [DecidableEq Atom] {s : PhraseSort} (φ : Closed (signature Atom) s) :
    Denotation Atom s :=
  Phrase.fold (S := signature Atom) (X := Denotation Atom)
    (fun c => match c with
      | .atom a => fun _ => a
      | .clause _ => fun args => ⟨Finset.univ.image fun j => args (some j), args none⟩) φ

/-- Propositional Horn programs as a syntactic logic: sentences are clauses, queries are atoms, and entailment is that of `Horn.entailmentSystem` on the denoted program. -/
def syntacticLogic (Atom : Type u) [DecidableEq Atom] : SyntacticLogic where
  signature := signature Atom
  sentence := .clause
  query := .atom
  IsTheory _ := True
  Entails T q := (entailmentSystem Atom).Entails ⟨denote '' T⟩ (denote q)

/-- Finite propositional Horn programs: the same syntax and entailment, with only the finite sets of clauses as theories. -/
def finSyntacticLogic (Atom : Type u) [DecidableEq Atom] : SyntacticLogic where
  signature := signature Atom
  sentence := .clause
  query := .atom
  IsTheory T := T.Finite
  Entails T q := (entailmentSystem Atom).Entails ⟨denote '' T⟩ (denote q)

/-- Propositional Horn programs are monotone. -/
theorem monotone_syntacticLogic (Atom : Type u) [DecidableEq Atom] :
    (syntacticLogic Atom).Monotone := by
  sorry

/-- Propositional Horn programs are compact: a derivation uses finitely many clauses. -/
theorem compact_syntacticLogic (Atom : Type u) [DecidableEq Atom] :
    (syntacticLogic Atom).Compact := by
  sorry

end Horn

end Cslib.Logic
