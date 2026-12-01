/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.Equational.Basic

/-! # Equational theories as a syntactic logic; ground equations embed locally

The syntax of equational logic over a first-order language `L` has two sorts, terms and equations.
Its constructors are the variables, the function symbols of `L`, and the equation of two terms.
Sentences and queries are both equations.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `groundTranslation` : every constructor of the syntax without variables is translated to the
  same constructor of the syntax with variables in `Var`.
- `localOfGround` : this translation is a local embedding.
-/

@[expose] public section

namespace Cslib.Logic.Equational

open FirstOrder FirstOrder.Language

universe u v w

/-- The sorts of phrases of equational logic. -/
inductive PhraseSort where
  /-- Terms. -/
  | term
  /-- Equations. -/
  | equation

/-- The constructors of equational logic over `L` with variables in `Var`. -/
inductive Constructor (L : Language.{u, v}) (Var : Type w) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The equation of two terms. -/
  | equation

/-- The syntax of equational logic. The positions of an equation are its left-hand side (`false`)
and its right-hand side (`true`). -/
def signature (L : Language.{u, v}) (Var : Type w) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor L Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .equation => Bool
  argSort _ _ := .term
  result
    | .var _ => .term
    | .func _ => .term
    | .equation => .equation

/-- What a closed phrase of each sort denotes. -/
def Denotation (L : Language.{u, v}) (Var : Type w) : PhraseSort → Type (max u w)
  | .term => L.Term Var
  | .equation => Equation L Var

/-- The term or equation a closed phrase denotes. -/
def denote {L : Language.{u, v}} {Var : Type w} {s : PhraseSort}
    (φ : Closed (signature L Var) s) : Denotation L Var s :=
  Phrase.fold (S := signature L Var) (X := Denotation L Var)
    (fun c => match c with
      | .var x => fun _ => Language.Term.var x
      | .func f => fun args => Language.Term.func f args
      | .equation => fun args => ⟨args false, args true⟩) φ

/-- Equational logic as a syntactic logic: sentences and queries are equations, and entailment is
that of `Equational.consequenceSystem` on the denoted equations. -/
def syntacticLogic (L : Language.{u, v}) (Var : Type w) : SyntacticLogic where
  signature := signature L Var
  sentence := .equation
  query := .equation
  IsTheory _ := True
  Entails T q := (consequenceSystem L Var).Entails (denote '' T) (denote q)

/-- Each constructor of the syntax without variables becomes the same constructor of the syntax
with variables in `Var`, applied to its arguments. -/
def groundTranslation (L : Language.{u, v}) (Var : Type w) :
    Translation (signature L Empty) (signature L Var) where
  onSort := id
  template
    | .var x => x.elim
    | .func f => Phrase.con (S := signature L Var) (Constructor.func f) fun i => .hole ⟨i, rfl⟩
    | .equation => Phrase.con (S := signature L Var) Constructor.equation fun b => .hole ⟨b, rfl⟩

/-- Ground equations embed locally in equations with variables. -/
def localOfGround (L : Language.{u, v}) (Var : Type w) :
    LocalEmbedding (syntacticLogic L Empty) (syntacticLogic L Var) where
  translation := groundTranslation L Var
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    sorry

end Cslib.Logic.Equational
