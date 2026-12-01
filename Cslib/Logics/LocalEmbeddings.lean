/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.Propositional.Horn.Consequence

/-! # The logics as syntactic logics, and which arrows are local

Each logic of `Cslib/Logics` is to be presented as a `SyntacticLogic`, and each embedding either
restated as a `LocalEmbedding` or shown not to be one. Propositional Horn programs are presented
in full, as a check that the definitions are usable. The other presentations, the local
embeddings and the non-existence statements are stated with `sorry`.

A `SyntacticLogic` takes any set of sentences as a theory. Logics that differ only in requiring a
finite theory (finite propositional Horn and propositional Horn) therefore have the same
presentation; finiteness is a property of a theory, not of the logic.

## Expected classification of the arrows

Local (each constructor has a template):
- finite propositional Horn → function-free Horn (`FunctionFreeHorn.localOfHorn`)
- function-free Horn → Horn with function symbols (`FirstOrderHorn.localOfFunctionFree`)
- function-free Horn → constrained Horn clauses (`ConstrainedHorn.localOfFunctionFree`)
- ground equations → equational theories (`Equational.localOfGround`)
- equational theories → Horn with equality (`HornEquality.localOfEquational`)
- Horn with function symbols → Horn with equality (`HornEquality.localOfFirstOrderHorn`)
- Horn with equality → first-order logic (`FirstOrderLogic.localOfHornEquality`), provided
  first-order theories are sets of formulas whose free variables are read as universally quantified; with
  sentences only, the closure of a rule depends on which variables occur in it
- constrained Horn clauses → first-order logic modulo theories (`Modulo.localOfConstrainedHorn`),
  with the same proviso
- first-order logic → first-order logic modulo theories (`Modulo.localOfFirstOrder`)
- first-order logic → higher-order logic (`HigherOrder.localOfFirstOrder`)

Not local:
- function-free Horn → propositional Horn by grounding: one rule becomes all its instances
  (`Horn.isEmpty_localEmbedding_functionFree`)

Expected separations:
- Horn with equality → Horn with function symbols: equality needs congruence axioms for every
  symbol (`FirstOrderHorn.isEmpty_localEmbedding_hornEquality`)
- first-order logic → Horn with function symbols: no template for negation or disjunction
  (`FirstOrderHorn.isEmpty_localEmbedding_firstOrder`)
- higher-order logic → first-order logic: first-order logic is compact, higher-order logic with
  standard semantics is not (`FirstOrderLogic.isEmpty_localEmbedding_higherOrder`)
-/

@[expose] public section

namespace Cslib.Logic

universe u

/-! ### Propositional definite Horn programs, in full -/

namespace Horn

/-- The sorts of phrases of propositional Horn programs. -/
inductive PhraseSort where
  /-- Atoms. -/
  | atom
  /-- Clauses. -/
  | clause

/-- The constructors: one atom for each element of `Atom`, and for each `n` the clause with a
head and `n` body atoms. -/
inductive Constructor (Atom : Type u) where
  /-- The atom `a`. -/
  | atom (a : Atom)
  /-- The clause `head :- body₁, …, bodyₙ`. -/
  | clause (n : ℕ)

/-- The syntax of propositional Horn programs over `Atom`. The positions of a clause are the head
(`none`) and the body atoms (`some j`). -/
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

/-- Propositional Horn programs as a syntactic logic: sentences are clauses, queries are atoms,
and entailment is that of `Horn.consequenceSystem` on the denoted program. -/
def syntacticLogic (Atom : Type u) [DecidableEq Atom] : SyntacticLogic where
  signature := signature Atom
  sentence := .clause
  query := .atom
  Entails T q := (consequenceSystem Atom).Entails ⟨denote '' T⟩ (denote q)

/-- Propositional Horn programs are monotone. -/
theorem monotone_syntacticLogic (Atom : Type u) [DecidableEq Atom] :
    (syntacticLogic Atom).Monotone := by
  sorry

/-- Propositional Horn programs are compact: a derivation uses finitely many clauses. -/
theorem compact_syntacticLogic (Atom : Type u) [DecidableEq Atom] :
    (syntacticLogic Atom).Compact := by
  sorry

end Horn

/-! ### Presentations not yet written

Each docstring lists the intended sorts and constructors. -/

/-- Function-free Horn programs. Sorts: term, atom, rule. Constructors: a variable, a constant, a
predicate applied to `n` terms, a rule with a head and `n` body atoms. Input facts are rules with
no body. -/
def FunctionFreeHorn.syntacticLogic (Pred Var Const : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Horn programs with function symbols. As `FunctionFreeHorn.syntacticLogic`, with a term
constructor for each function symbol. -/
def FirstOrderHorn.syntacticLogic (Function Pred Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Equational theories. Sorts: term, equation. Ground equations are the case `Var = PEmpty`. -/
def Equational.syntacticLogic (Function Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Horn clauses with equality. As `FirstOrderHorn.syntacticLogic`, with an atom constructor for
an equation between two terms. -/
def HornEquality.syntacticLogic (Function Pred Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Constrained Horn clauses. Sorts: term, atom, formula of the background language, clause. -/
def ConstrainedHorn.syntacticLogic (Function Relation Pred Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- First-order logic with equality. Sorts: term, formula. Constructors: variables, function
symbols, relation symbols, equality, `⊥`, implication, and a quantifier for each variable name. A
theory is a set of formulas whose free variables are read as universally quantified. -/
def FirstOrderLogic.syntacticLogic (Function Relation Var : Type u) :
    SyntacticLogic.{0, u} :=
  sorry

/-- First-order logic modulo theories. The syntax of `FirstOrderLogic.syntacticLogic`, with the symbols
split into fixed and free ones. -/
def Modulo.syntacticLogic (Function Relation Pred Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Higher-order logic. Sorts: one for each simple type. Constructors: those of
`HigherOrder.Term`. -/
def HigherOrder.syntacticLogic (Constant : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-! ### Arrows expected to be local -/

/-- An atom becomes a predicate applied to no terms; a clause becomes a rule. -/
def FunctionFreeHorn.localOfHorn (Atom Var Const : Type u) [DecidableEq Atom] :
    LocalEmbedding (Horn.syntacticLogic Atom) (FunctionFreeHorn.syntacticLogic Atom Var Const) :=
  sorry

/-- A constant becomes a function symbol applied to no terms. -/
def FirstOrderHorn.localOfFunctionFree (Pred Var Const : Type u) :
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const)
      (FirstOrderHorn.syntacticLogic Const Pred Var) :=
  sorry

/-- A rule becomes a clause with the constraint `⊤`. -/
def ConstrainedHorn.localOfFunctionFree (Pred Var Const : Type u) :
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const)
      (ConstrainedHorn.syntacticLogic Const PEmpty Pred Var) :=
  sorry

/-- Every constructor is translated to itself. -/
def Equational.localOfGround (Function Var : Type u) :
    LocalEmbedding (Equational.syntacticLogic Function PEmpty)
      (Equational.syntacticLogic Function Var) :=
  sorry

/-- An equation becomes a rule with no body. -/
def HornEquality.localOfEquational (Function Pred Var : Type u) :
    LocalEmbedding (Equational.syntacticLogic Function Var)
      (HornEquality.syntacticLogic Function Pred Var) :=
  sorry

/-- Every constructor is translated to itself. -/
def HornEquality.localOfFirstOrderHorn (Function Pred Var : Type u) :
    LocalEmbedding (FirstOrderHorn.syntacticLogic Function Pred Var)
      (HornEquality.syntacticLogic Function Pred Var) :=
  sorry

/-- A rule becomes the implication from the conjunction of its body to its head. -/
def FirstOrderLogic.localOfHornEquality (Function Pred Var : Type u) :
    LocalEmbedding (HornEquality.syntacticLogic Function Pred Var)
      (FirstOrderLogic.syntacticLogic Function Pred Var) :=
  sorry

/-- A clause becomes the implication from its constraint and body to its head. -/
def Modulo.localOfConstrainedHorn (Function Relation Pred Var : Type u) :
    LocalEmbedding (ConstrainedHorn.syntacticLogic Function Relation Pred Var)
      (Modulo.syntacticLogic Function Relation Pred Var) :=
  sorry

/-- Every constructor is translated to itself; no symbol is fixed. -/
def Modulo.localOfFirstOrder (Function Relation Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic Function Relation Var)
      (Modulo.syntacticLogic PEmpty PEmpty (Function ⊕ Relation) Var) :=
  sorry

/-- A function or relation symbol applied to `n` terms becomes `n` applications of a constant. -/
def HigherOrder.localOfFirstOrder (Function Relation Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic Function Relation Var)
      (HigherOrder.syntacticLogic (Function ⊕ Relation)) :=
  sorry

/-! ### Expected non-existence -/

/-- Grounding is not local: with two constants and a variable, the fact `p(x)` entails `p(c)` for
both constants, and no single propositional clause does that for two distinct query atoms. -/
theorem Horn.isEmpty_localEmbedding_functionFree (Pred Var Const Atom : Type u) [DecidableEq Atom]
    [Nonempty Pred] [Nonempty Var] [Nontrivial Const] :
    IsEmpty (LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const)
      (Horn.syntacticLogic Atom)) := by
  sorry

/-- Equality is not locally eliminable from Horn clauses. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_hornEquality (Function Pred Var : Type u)
    [Nonempty Function] [Nonempty Pred] :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic Function Pred Var)
      (FirstOrderHorn.syntacticLogic Function Pred Var)) := by
  sorry

/-- Negation and disjunction have no template in Horn clauses. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_firstOrder (Function Pred Var : Type u)
    [Nonempty Pred] :
    IsEmpty (LocalEmbedding (FirstOrderLogic.syntacticLogic Function Pred Var)
      (FirstOrderHorn.syntacticLogic Function Pred Var)) := by
  sorry

/-- Higher-order logic with standard semantics is not compact, and first-order logic is. -/
theorem FirstOrderLogic.isEmpty_localEmbedding_higherOrder (Function Relation Var Constant : Type u)
    [Nonempty Constant] :
    IsEmpty (LocalEmbedding (HigherOrder.syntacticLogic Constant)
      (FirstOrderLogic.syntacticLogic Function Relation Var)) := by
  sorry

end Cslib.Logic
