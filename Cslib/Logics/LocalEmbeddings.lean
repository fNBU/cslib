/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.ConstrainedHorn.Modulo
public import Cslib.Logics.Equational.Local
public import Cslib.Logics.HigherOrder.FirstOrder
public import Cslib.Logics.Propositional.Horn.Consequence

/-! # The logics as syntactic logics, and which arrows are local

Each logic of `Cslib/Logics` is to be presented as a `SyntacticLogic`, and each embedding either restated as a `LocalEmbedding` or shown not to be one. Propositional Horn programs are presented in full, as a check that the definitions are usable. The other presentations, the local embeddings and the non-existence statements are stated with `sorry`.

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

/-! ### Presentations not yet written

Each docstring lists the intended sorts and constructors. -/

/-- Function-free Horn programs. Sorts: term, atom, rule. Constructors: a variable, a constant, a predicate applied to `n` terms, a rule with a head and `n` body atoms. Input facts are rules with no body. Theories are the finite sets of rules. -/
def FunctionFreeHorn.syntacticLogic (Pred Var Const : Type u) (arity : Pred → ℕ) : SyntacticLogic.{0, u} :=
  sorry

/-- Horn programs with function symbols over `L`. As `FunctionFreeHorn.syntacticLogic`, with a term constructor for each function symbol; every set of rules is a theory. -/
def FirstOrderHorn.syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Horn clauses with equality over `L`. As `FirstOrderHorn.syntacticLogic`, with an atom constructor for an equation between two terms. -/
def HornEquality.syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- Constrained Horn clauses over the background language `L`. Sorts: term, atom, formula of `L`, head, clause. A head is an atom or a formula of `L`. -/
def ConstrainedHorn.syntacticLogic (L : Language.{u, u}) (Pred Var : Type u) (arity : Pred → ℕ) :
    SyntacticLogic.{0, u} :=
  sorry

/-- First-order logic with equality over `L`. Sorts: term, formula. Constructors: variables, function symbols, relation symbols, equality, `⊥`, implication, and a quantifier for each variable name. A theory is a set of formulas whose free variables are read as universally quantified. -/
def FirstOrderLogic.syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} :=
  sorry

/-- First-order logic modulo theories. The syntax of `FirstOrderLogic.syntacticLogic` over `L.sum L'`; the symbols of `L` have a fixed meaning. -/
def Modulo.syntacticLogic (L : Language.{v, w}) (L' : Language.{x, u}) (Var : Type u) :
    SyntacticLogic.{0, max u v w x} :=
  sorry

/-- Higher-order logic over the constants `C`. Sorts: one for each simple type. Constructors: those of `HigherOrder.Term`. -/
def HigherOrder.syntacticLogic (C : HigherOrder.Ty → Type u) : SyntacticLogic.{0, u} :=
  sorry

/-! ### Arrows expected to be local

Ground equations → equational theories is proved: `Equational.localOfGround`. -/

/-- An atom becomes a predicate applied to no terms; a clause becomes a rule. -/
def FunctionFreeHorn.localOfHorn (Atom Var Const : Type u) [DecidableEq Atom] :
    LocalEmbedding (Horn.finSyntacticLogic Atom)
      (FunctionFreeHorn.syntacticLogic Atom Var Const fun _ => 0) :=
  sorry

/-- A constant becomes a function symbol applied to no terms. -/
def FirstOrderHorn.localOfFunctionFree (Pred Var Const : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (FirstOrderHorn.syntacticLogic (FunctionFreeHorn.language arity Const) Var) :=
  sorry

/-- A rule becomes a clause with the constraint `⊤`. -/
def ConstrainedHorn.localOfFunctionFree (Pred Var Const : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (ConstrainedHorn.syntacticLogic (FunctionFreeHorn.language arity Const) Pred Var arity) :=
  sorry

/-- An equation becomes a rule with no body. Sentences and queries of equational logic have the same sort, so this needs the queries of Horn clauses with equality to be rules with no body. -/
def HornEquality.localOfEquational (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (Equational.syntacticLogic L Var) (HornEquality.syntacticLogic L Var) :=
  sorry

/-- Every constructor is translated to itself. -/
def HornEquality.localOfFirstOrderHorn (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderHorn.syntacticLogic L Var) (HornEquality.syntacticLogic L Var) :=
  sorry

/-- A rule becomes the implication from the conjunction of its body to its head. -/
def FirstOrderLogic.localOfHornEquality (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (HornEquality.syntacticLogic L Var) (FirstOrderLogic.syntacticLogic L Var) :=
  sorry

/-- A clause becomes the implication from its constraint and body to its head. -/
def Modulo.localOfConstrainedHorn (L : Language.{u, u}) (Pred Var : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (ConstrainedHorn.syntacticLogic L Pred Var arity)
      (Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) Var) :=
  sorry

/-- Every constructor is translated to itself; no symbol is fixed. -/
def Modulo.localOfFirstOrder (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (Modulo.syntacticLogic Language.empty L Var) :=
  sorry

/-- A function or relation symbol applied to `n` terms becomes `n` applications of a constant. -/
def HigherOrder.localOfFirstOrder (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (HigherOrder.syntacticLogic (HigherOrder.FirstOrderConstant L)) :=
  sorry

/-! ### Expected non-existence

Each statement needs hypotheses saying that the languages have enough symbols; they are given in the docstrings and are not yet part of the statements. -/

/-- Grounding is not local: with two constants and a variable, the fact `p(x)` entails `p(c)` for both constants, and no single propositional clause does that for two distinct query atoms. -/
theorem Horn.isEmpty_localEmbedding_functionFree (Pred Var Const Atom : Type u) (arity : Pred → ℕ)
    [DecidableEq Atom]
    [Nonempty Pred] [Nonempty Var] [Nontrivial Const] :
    IsEmpty (LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (Horn.syntacticLogic Atom)) := by
  sorry

/-- Equality is not locally eliminable from Horn clauses. Needs a relation symbol and two closed terms. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_hornEquality (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic L Var)
      (FirstOrderHorn.syntacticLogic L Var)) := by
  sorry

/-- Negation and disjunction have no template in Horn clauses. Needs two relation symbols. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_firstOrder (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (FirstOrderHorn.syntacticLogic L Var)) := by
  sorry

/-- Higher-order logic with standard semantics is not compact, and first-order logic is. Needs constants for zero and successor. -/
theorem FirstOrderLogic.isEmpty_localEmbedding_higherOrder (L : Language.{u, u}) (Var : Type u)
    (C : HigherOrder.Ty → Type u) :
    IsEmpty (LocalEmbedding (HigherOrder.syntacticLogic C)
      (FirstOrderLogic.syntacticLogic L Var)) := by
  sorry

end Cslib.Logic
