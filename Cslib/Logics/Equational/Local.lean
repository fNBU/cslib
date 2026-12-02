/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.Equational.Basic

/-! # Equational theories as a syntactic logic; ground equations embed locally

The syntax of equational logic over a first-order language `L` has three sorts: terms, equations and axioms. Its constructors are the variables, the function symbols of `L`, the equation of two terms, and the axiom asserting an equation. Sentences are axioms and queries are equations.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `quote`, `denoteEquiv` : closed phrases correspond one-to-one to terms and equations, and axioms to equations.
- `isomorphism` : the presentation is isomorphic to `Equational.entailmentSystem`.
- `groundTranslation` : every constructor of the syntax without variables is translated to the same constructor of the syntax with variables in `Var`.
- `localOfGround` : this translation is a local embedding.

## Main statements

- `isomorphism_trans_ofGround_agrees` : under the isomorphisms, `localOfGround` is `ofGround`.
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
  /-- Axioms. -/
  | axiom

/-- The constructors of equational logic over `L` with variables in `Var`. -/
inductive Constructor (L : Language.{u, v}) (Var : Type w) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The equation of two terms. -/
  | equation
  /-- The axiom asserting one equation. -/
  | axiom

/-- The syntax of equational logic. The positions of an equation are its left-hand side (`false`) and its right-hand side (`true`). An axiom has one position, holding its equation. -/
def signature (L : Language.{u, v}) (Var : Type w) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor L Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .equation => Bool
    | .axiom => Fin 1
  argSort
    | .var _, _ => .term
    | .func _, _ => .term
    | .equation, _ => .term
    | .axiom, _ => .equation
  result
    | .var _ => .term
    | .func _ => .term
    | .equation => .equation
    | .axiom => .axiom

/-- What a closed phrase of each sort denotes. -/
def Denotation (L : Language.{u, v}) (Var : Type w) : PhraseSort → Type (max u w)
  | .term => L.Term Var
  | .equation => Equation L Var
  | .axiom => Equation L Var

/-- The term or equation a closed phrase denotes. -/
def denote {L : Language.{u, v}} {Var : Type w} {s : PhraseSort}
    (φ : Closed (signature L Var) s) : Denotation L Var s :=
  Phrase.fold (S := signature L Var) (X := Denotation L Var)
    (fun c => match c with
      | .var x => fun _ => Language.Term.var x
      | .func f => fun args => Language.Term.func f args
      | .equation => fun args => ⟨args false, args true⟩
      | .axiom => fun args => args (show Fin 1 from 0)) φ

/-- Equational logic as a syntactic logic: sentences are axioms and queries are equations, and entailment is that of `Equational.entailmentSystem` on the denoted equations. -/
def syntacticLogic (L : Language.{u, v}) (Var : Type w) : SyntacticLogic where
  signature := signature L Var
  sentence := .axiom
  query := .equation
  IsTheory _ := True
  Entails T q := (entailmentSystem L Var).Entails (denote '' T) (denote q)

/-- The closed phrase for a term. -/
def quoteTerm {L : Language.{u, v}} {Var : Type w} :
    L.Term Var → Closed (signature L Var) .term
  | .var x => Phrase.con (S := signature L Var) (Constructor.var x) fun p => p.elim
  | .func f ts => Phrase.con (S := signature L Var) (Constructor.func f) fun i => quoteTerm (ts i)

/-- The closed phrase for an equation. -/
def quoteEquation {L : Language.{u, v}} {Var : Type w} (e : Equation L Var) :
    Closed (signature L Var) .equation :=
  Phrase.con (S := signature L Var) Constructor.equation fun b =>
    match b with
    | false => quoteTerm e.lhs
    | true => quoteTerm e.rhs

/-- The closed phrase for a term, an equation or an axiom. -/
def quote {L : Language.{u, v}} {Var : Type w} :
    (s : PhraseSort) → Denotation L Var s → Closed (signature L Var) s
  | .term, t => quoteTerm t
  | .equation, e => quoteEquation e
  | .axiom, e => Phrase.con (S := signature L Var) Constructor.axiom fun _ => quoteEquation e

theorem denote_quoteTerm {L : Language.{u, v}} {Var : Type w} :
    ∀ t : L.Term Var, denote (quoteTerm t) = t
  | .var _ => rfl
  | .func f ts => by
    change Language.Term.func f _ = _
    congr 1
    funext i
    exact denote_quoteTerm (ts i)

theorem quote_denote_aux {L : Language.{u, v}} {Var : Type w} :
    ∀ {s : PhraseSort} (φ : Closed (signature L Var) s), quote s (denote φ) = φ
  | _, .hole h => h.elim
  | _, .con (Constructor.var x) args => by
    change Phrase.con (S := signature L Var) (Constructor.var x) _ = _
    congr 1
    funext p
    exact p.elim
  | _, .con (Constructor.func f) args => by
    change Phrase.con (S := signature L Var) (Constructor.func f) _ = _
    congr 1
    funext i
    exact quote_denote_aux (args i)
  | _, .con Constructor.equation args => by
    change Phrase.con (S := signature L Var) Constructor.equation _ = _
    congr 1
    funext b
    cases b
    · exact quote_denote_aux (args false)
    · exact quote_denote_aux (args true)
  | _, .con Constructor.axiom args => by
    change Phrase.con (S := signature L Var) Constructor.axiom _ = _
    congr 1
    funext i
    obtain rfl : i = (show Fin 1 from 0) := Subsingleton.elim (α := Fin 1) _ _
    exact quote_denote_aux (args (show Fin 1 from 0))

/-- Quoting and then denoting gives back the term, equation or axiom. -/
theorem denote_quote {L : Language.{u, v}} {Var : Type w} (s : PhraseSort)
    (d : Denotation L Var s) : denote (quote s d) = d := by
  cases s with
  | term => exact denote_quoteTerm d
  | equation =>
    obtain ⟨l, r⟩ := d
    change (⟨denote (quoteTerm l), denote (quoteTerm r)⟩ : Equation L Var) = _
    rw [denote_quoteTerm, denote_quoteTerm]
  | «axiom» =>
    obtain ⟨l, r⟩ := d
    change (⟨denote (quoteTerm l), denote (quoteTerm r)⟩ : Equation L Var) = _
    rw [denote_quoteTerm, denote_quoteTerm]

/-- Denoting and then quoting gives back the phrase. -/
theorem quote_denote {L : Language.{u, v}} {Var : Type w} {s : PhraseSort}
    (φ : Closed (signature L Var) s) : quote s (denote φ) = φ :=
  quote_denote_aux φ

/-- Closed phrases of each sort correspond one-to-one to terms, equations and axioms (an axiom to the equation it asserts). -/
def denoteEquiv (L : Language.{u, v}) (Var : Type w) (s : PhraseSort) :
    Closed (signature L Var) s ≃ Denotation L Var s where
  toFun := denote
  invFun := quote s
  left_inv := quote_denote
  right_inv := denote_quote s

/-- The syntactic presentation of equational logic is isomorphic to `entailmentSystem`: theories correspond through the image under `denote` of their axioms, and queries through `denote`. -/
def isomorphism (L : Language.{u, v}) (Var : Type w) :
    (syntacticLogic L Var).toEntailmentSystem.Isomorphism (entailmentSystem L Var) where
  onTheory :=
    { toFun := fun T => denote '' T.1
      invFun := fun E => ⟨quote .axiom '' E, trivial⟩
      left_inv := fun T => by
        apply Subtype.ext
        change quote .axiom '' (denote '' T.1) = T.1
        ext φ
        constructor
        · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
          exact (congrArg (· ∈ T.1) (quote_denote ψ)).mpr hψ
        · intro h
          exact ⟨denote φ, ⟨φ, h, rfl⟩, quote_denote φ⟩
      right_inv := fun E => by
        change denote '' (quote .axiom '' E) = E
        ext e
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact (congrArg (fun x : Equation L Var => x ∈ (show Set (Equation L Var) from E))
            (denote_quote .axiom d)).mpr hd
        · intro h
          exact ⟨quote .axiom e, ⟨e, h, rfl⟩, denote_quote .axiom e⟩ }
  onQuery := denoteEquiv L Var .equation
  entails_iff _ _ := Iff.rfl

/-- Each constructor of the syntax without variables becomes the same constructor of the syntax with variables in `Var`, applied to its arguments. -/
def groundTranslation (L : Language.{u, v}) (Var : Type w) :
    Translation (signature L Empty) (signature L Var) where
  onSort := id
  template
    | .var x => x.elim
    | .func f => Phrase.con (S := signature L Var) (Constructor.func f) fun i => .hole ⟨i, rfl⟩
    | .equation => Phrase.con (S := signature L Var) Constructor.equation fun b => .hole ⟨b, rfl⟩
    | .axiom => Phrase.con (S := signature L Var) Constructor.axiom fun i => .hole ⟨i, rfl⟩

/-- Rename the variables of a denotation by the empty map. -/
def relabelDenotation (L : Language.{u, v}) (Var : Type w) :
    (s : PhraseSort) → Denotation L Empty s → Denotation L Var s
  | .term, t => t.relabel Empty.elim
  | .equation, e => e.relabel Empty.elim
  | .axiom, e => e.relabel Empty.elim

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
  | _, .con Constructor.axiom args => by
    have h0 := denote_apply Var (args (show Fin 1 from 0))
    exact h0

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
    exact (Iff.of_eq (congrArg₂ (entailmentSystem L Var).Entails himage hq)).trans
      ((ofGround L Var).entails_iff (denote (s := .axiom) '' T) (denote (s := .equation) q))

/-- The local embedding of ground equations corresponds to `ofGround` under the isomorphisms of the two presentations: the square of embeddings commutes. -/
theorem isomorphism_trans_ofGround_agrees (L : Language.{u, v}) (Var : Type w) :
    ((isomorphism L Empty).toConservativeTranslation.trans (ofGround L Var)).Agrees
      ((localOfGround L Var).toConservativeTranslation.trans
        (isomorphism L Var).toConservativeTranslation) := by
  have himage : ∀ T : (syntacticLogic L Empty).toEntailmentSystem.Theory,
      Equation.relabel Empty.elim '' (denote '' T.1) =
        denote '' ((fun φ => ((groundTranslation L Var).apply φ).castSort rfl) '' T.1) := by
    intro T
    ext e
    constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨_, ⟨φ, hφ, rfl⟩, denote_apply Var φ⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨denote φ, ⟨φ, hφ, rfl⟩, (denote_apply Var φ).symm⟩
  refine ⟨fun T q => ?_, fun T q => ?_⟩
  · change (entailmentSystem L Var).Entails (Equation.relabel Empty.elim '' (denote '' T.1)) q ↔
      (entailmentSystem L Var).Entails
        (denote '' ((fun φ => ((groundTranslation L Var).apply φ).castSort rfl) '' T.1)) q
    rw [himage T]
    exact Iff.rfl
  · change (entailmentSystem L Var).Entails T
        (Equation.relabel Empty.elim (denote (s := .equation) q)) ↔
      (entailmentSystem L Var).Entails T
        (denote (((groundTranslation L Var).apply q).castSort rfl))
    have hq : denote (((groundTranslation L Var).apply q).castSort rfl) =
        Equation.relabel Empty.elim (denote (s := .equation) q) := denote_apply Var q
    rw [hq]

end Cslib.Logic.Equational
