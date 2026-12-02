/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.FirstOrder.Modulo

/-! # First-order logic, and first-order logic modulo theories, as syntactic logics

The syntax of first-order logic with equality over a language `L` and variable names `Var` has three sorts: terms, formulas and axioms. An axiom asserts one formula. Its constructors are the variables, the function symbols and relation symbols of `L`, equality of two terms, falsity, implication, and a quantifier for each variable name. Sentences are axioms and queries are formulas. A formula with free variables is read as its universal closure: a structure satisfies it when it holds under every assignment of the variables.

Entailment is evaluated directly on the named syntax: a set of axioms entails a formula if every nonempty structure in which each asserted formula holds under every assignment satisfies the formula under every assignment. Every set of axioms is a theory.

First-order logic modulo theories is the same syntax over `L.sum L'`, with entailment restricted to the structures whose `L`-part satisfies the class `K`.

## Main definitions

- `FirstOrderLogic.signature`, `FirstOrderLogic.denote`, `FirstOrderLogic.syntacticLogic` : the presentation.
- `FirstOrderLogic.ofFirstOrder` : the relation to `firstOrderEntailmentSystem`, a conservative translation (stated with `sorry`).
- `Modulo.syntacticLogic` : the presentation modulo theories.
- `Modulo.ofModulo` : the relation to `moduloEntailmentSystem`, a conservative translation (stated with `sorry`).
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u v w x

namespace FirstOrderLogic

/-- The sorts of phrases of first-order logic. -/
inductive PhraseSort where
  /-- Terms. -/
  | term
  /-- Formulas. -/
  | formula
  /-- Axioms: a formula asserted as a sentence of a theory. -/
  | «axiom»

/-- The constructors of first-order logic over `L` with variable names `Var`. -/
inductive Constructor (L : Language.{u, v}) (Var : Type w) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The relation symbol `R` applied to `n` terms. -/
  | rel {n : ℕ} (R : L.Relations n)
  /-- Equality of two terms. -/
  | equal
  /-- Falsity. -/
  | falsum
  /-- Implication of two formulas. -/
  | imp
  /-- Universal quantification over the name `x`. -/
  | all (x : Var)
  /-- The axiom asserting a formula. -/
  | «axiom»

/-- The syntax of first-order logic. The positions of an equality are its two sides; those of an implication are its premise (`false`) and conclusion (`true`); a quantifier has one position, its body. -/
def signature (L : Language.{u, v}) (Var : Type w) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor L Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .rel (n := n) _ => Fin n
    | .equal => Bool
    | .falsum => PEmpty
    | .imp => Bool
    | .all _ => Unit
    | .«axiom» => Unit
  argSort
    | .var _, _ => .term
    | .func _, _ => .term
    | .rel _, _ => .term
    | .equal, _ => .term
    | .falsum, _ => .formula
    | .imp, _ => .formula
    | .all _, _ => .formula
    | .«axiom», _ => .formula
  result
    | .var _ => .term
    | .func _ => .term
    | .rel _ => .formula
    | .equal => .formula
    | .falsum => .formula
    | .imp => .formula
    | .all _ => .formula
    | .«axiom» => .«axiom»

/-- What a phrase of each sort denotes in a structure `M`: a term is a function from assignments to elements, a formula is a predicate on assignments. -/
def Denotation (Var : Type w) (M : Type x) : PhraseSort → Type (max w x)
  | .term => (Var → M) → M
  | .formula => (Var → M) → Prop
  | .«axiom» => (Var → M) → Prop

open Classical in
/-- Evaluate a closed phrase in `M`, updating assignments classically. The quantifier `all x` ranges over the assignments that differ from the current one at most at `x`. -/
def denote {L : Language.{u, v}} {Var : Type w} (M : Type x) [L.Structure M]
    {s : PhraseSort} (φ : Closed (signature L Var) s) : Denotation Var M s :=
  Phrase.fold (S := signature L Var) (X := Denotation Var M)
    (fun c => match c with
      | .var x => fun _ v => v x
      | .func f => fun args v => Structure.funMap f fun i => args i v
      | .rel R => fun args v => Structure.RelMap R fun i => args i v
      | .equal => fun args v => args false v = args true v
      | .falsum => fun _ _ => False
      | .imp => fun args v => args false v → args true v
      | .all x => fun args v => ∀ a : M, args () (Function.update v x a)
      | .«axiom» => fun args => args ()) φ

/-- First-order logic as a syntactic logic: every set of axioms is a theory, and a set of axioms entails a formula if the formula holds under every assignment in every nonempty `L`-structure in which all the asserted formulas hold under every assignment. -/
def syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} where
  signature := signature L Var
  sentence := .«axiom»
  query := .formula
  IsTheory _ := True
  Entails T q := ∀ (M : Type u) [L.Structure M] [Nonempty M],
    (∀ φ ∈ T, ∀ v, denote M φ v) → ∀ v, denote M q v

/-- First-order logic over `L` is related to its presentation by named variables: a sentence with de Bruijn bound variables is quoted with names, and the two entailments agree. -/
def ofFirstOrder (L : Language.{u, u}) (Var : Type u) :
    (firstOrderEntailmentSystem L).ConservativeTranslation
      (syntacticLogic L Var).toEntailmentSystem :=
  sorry

end FirstOrderLogic

namespace Modulo

open FirstOrderLogic

/-- First-order logic modulo theories: the syntax of `FirstOrderLogic.syntacticLogic` over `L.sum L'`, with entailment over the nonempty structures for both languages whose `L`-part is in the class `K`. -/
def syntacticLogic (L : Language.{v, w}) (L' : Language.{x, u})
    (K : ∀ (M : Type (max v w x u)) [L.Structure M], Prop) (Var : Type u) :
    SyntacticLogic.{0, max u v w x} where
  signature := FirstOrderLogic.signature (L.sum L') Var
  sentence := .«axiom»
  query := .formula
  IsTheory _ := True
  Entails T q := ∀ (M : Type (max v w x u)) [L.Structure M] [L'.Structure M] [Nonempty M], K M →
    letI : (L.sum L').Structure M := Language.sumStructure L L' M
    (∀ φ ∈ T, ∀ v, denote M φ v) → ∀ v, denote M q v

/-- First-order logic modulo theories over `L.sum L'` is related to its presentation by named variables, as `FirstOrderLogic.ofFirstOrder`. -/
def ofModulo (L : Language.{v, w}) (L' : Language.{x, u})
    (K : ∀ (M : Type (max v w x u)) [L.Structure M], Prop) (Var : Type u) :
    (moduloEntailmentSystem L L' K).ConservativeTranslation
      (syntacticLogic L L' K Var).toEntailmentSystem :=
  sorry

end Modulo

end Cslib.Logic
