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

/-- Rename the variables of a denotation by the empty map. -/
def relabelDenotation (L : Language.{u, v}) (Var : Type w) :
    (s : PhraseSort) → Denotation L Empty s → Denotation L Var s
  | .term, t => t.relabel Empty.elim
  | .equation, e => e.relabel Empty.elim

theorem denote_apply {L : Language.{u, v}} (Var : Type w) :
    ∀ {s : PhraseSort} (φ : Closed (signature L Empty) s),
      denote ((groundTranslation L Var).apply φ) = relabelDenotation L Var s (denote φ)
  | _, .hole h => h.elim
  | _, .con (Constructor.var x) _ => x.elim
  | _, .con (Constructor.func f) args => by
    change Language.Term.func f _ = Language.Term.relabel Empty.elim (Language.Term.func f _)
    simp only [Language.Term.relabel]
    congr 1
    funext i
    exact denote_apply Var (args i)
  | _, .con Constructor.equation args => by
    change (⟨_, _⟩ : Equation L Var) = Equation.relabel Empty.elim ⟨_, _⟩
    simp only [Equation.relabel]
    have h0 := denote_apply Var (args false)
    have h1 := denote_apply Var (args true)
    simp only [relabelDenotation] at h0 h1
    exact congrArg₂ Equation.mk h0 h1

/-- Ground equations embed locally in equations with variables. -/
def localOfGround (L : Language.{u, v}) (Var : Type w) :
    LocalEmbedding (syntacticLogic L Empty) (syntacticLogic L Var) where
  translation := groundTranslation L Var
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    have himage : denote '' ((fun φ => ((groundTranslation L Var).apply φ).castSort rfl) '' T) =
        Equation.relabel Empty.elim '' (denote '' T) := by
      ext e
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨denote φ, ⟨φ, hφ, rfl⟩, (denote_apply Var φ).symm⟩
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨_, ⟨φ, hφ, rfl⟩, denote_apply Var φ⟩
    have hq : denote (((groundTranslation L Var).apply q).castSort rfl) =
        Equation.relabel Empty.elim (denote q) := denote_apply Var q
    exact (Iff.of_eq (congrArg₂ (consequenceSystem L Var).Entails himage hq)).trans
      ((ofGround L Var).entails_iff (denote (s := .equation) '' T) (denote (s := .equation) q))

end Cslib.Logic.Equational
