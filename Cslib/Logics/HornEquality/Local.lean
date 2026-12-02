/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.HornEquality.Basic

/-! # Horn clauses with equality as a syntactic logic

The syntax has three sorts: terms, atoms and rules. Its constructors are the variables, the function symbols of `L`, the relation symbols of `L`, the equation of two terms, and the rule with a head atom and `n` body atoms. Sentences are rules and queries are atoms. Every set of rules is a theory. Variables in a rule and in a query are read as universally quantified, as in `entailmentSystem`.

## Main definitions

- `signature`, `Denotation`, `denote`, `syntacticLogic` : the presentation.
- `quote` : the closed phrase for a term, atom or rule.
- `conservativeTranslation` : `entailmentSystem` translates conservatively into the presentation.

## Main statements

- `denote_quote` : denoting a quoted term, atom or rule gives it back.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder FirstOrder.Language

universe u

/-- The sorts of phrases of Horn logic with equality. -/
inductive PhraseSort where
  /-- Terms. -/
  | term
  /-- Atoms. -/
  | atom
  /-- Rules. -/
  | rule

/-- The constructors of Horn logic with equality over `L` with variables in `Var`. -/
inductive Constructor (L : Language.{u, u}) (Var : Type u) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The relation symbol `R` applied to `n` terms. -/
  | rel {n : ℕ} (R : L.Relations n)
  /-- The equation of two terms. -/
  | equal
  /-- A rule with a head atom and `n` body atoms. -/
  | rule (n : ℕ)

/-- The syntax of Horn logic with equality. The positions of an equation are its left-hand side (`false`) and its right-hand side (`true`). The positions of a rule are its head (`none`) and its body atoms (`some i`). -/
def signature (L : Language.{u, u}) (Var : Type u) : Signature.{0, u} where
  Sorts := PhraseSort
  Constructor := Constructor L Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .rel (n := n) _ => Fin n
    | .equal => Bool
    | .rule n => Option (Fin n)
  argSort c _ :=
    match c with
    | .var _ => .term
    | .func _ => .term
    | .rel _ => .term
    | .equal => .term
    | .rule _ => .atom
  result
    | .var _ => .term
    | .func _ => .term
    | .rel _ => .atom
    | .equal => .atom
    | .rule _ => .rule

/-- What a closed phrase of each sort denotes. -/
def Denotation (L : Language.{u, u}) (Var : Type u) : PhraseSort → Type u
  | .term => L.Term Var
  | .atom => Atom L Var
  | .rule => Rule L Var

/-- The term, atom or rule a closed phrase denotes. -/
def denote {L : Language.{u, u}} {Var : Type u} {s : PhraseSort}
    (φ : Closed (signature L Var) s) : Denotation L Var s :=
  Phrase.fold (S := signature L Var) (X := Denotation L Var)
    (fun c => match c with
      | .var x => fun _ => Language.Term.var x
      | .func f => fun args => Language.Term.func f args
      | .rel R => fun args => Atom.rel R args
      | .equal => fun args => Atom.eq (args false) (args true)
      | .rule _ => fun args => ⟨args none, List.ofFn fun i => args (some i)⟩) φ

/-- Horn logic with equality as a syntactic logic: sentences are rules, queries are atoms, and entailment is that of `entailmentSystem` on the denoted rules and atom. -/
def syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} where
  signature := signature L Var
  sentence := .rule
  query := .atom
  IsTheory _ := True
  Entails T q := (entailmentSystem L Var).Entails (denote '' T) (denote q)

/-- The closed phrase for a term. -/
def quoteTerm {L : Language.{u, u}} {Var : Type u} :
    L.Term Var → Closed (signature L Var) .term
  | .var x => Phrase.con (S := signature L Var) (Constructor.var x) fun p => p.elim
  | .func f ts => Phrase.con (S := signature L Var) (Constructor.func f) fun i => quoteTerm (ts i)

/-- The closed phrase for an atom. -/
def quoteAtom {L : Language.{u, u}} {Var : Type u} :
    Atom L Var → Closed (signature L Var) .atom
  | .rel R args => Phrase.con (S := signature L Var) (Constructor.rel R) fun i => quoteTerm (args i)
  | .eq l r => Phrase.con (S := signature L Var) Constructor.equal fun b =>
      match b with
      | false => quoteTerm l
      | true => quoteTerm r

/-- The closed phrase for a rule. -/
def quoteRule {L : Language.{u, u}} {Var : Type u} (r : Rule L Var) :
    Closed (signature L Var) .rule :=
  Phrase.con (S := signature L Var) (Constructor.rule r.body.length) fun p =>
    match p with
    | none => quoteAtom r.head
    | some i => quoteAtom (r.body.get i)

/-- The closed phrase for a term, an atom or a rule. -/
def quote {L : Language.{u, u}} {Var : Type u} :
    (s : PhraseSort) → Denotation L Var s → Closed (signature L Var) s
  | .term, t => quoteTerm t
  | .atom, a => quoteAtom a
  | .rule, r => quoteRule r

theorem denote_quoteTerm {L : Language.{u, u}} {Var : Type u} :
    ∀ t : L.Term Var, denote (quoteTerm t) = t
  | .var _ => rfl
  | .func f ts => by
    change Language.Term.func f _ = _
    congr 1
    funext i
    exact denote_quoteTerm (ts i)

theorem denote_quoteAtom {L : Language.{u, u}} {Var : Type u} :
    ∀ a : Atom L Var, denote (quoteAtom a) = a
  | .rel R args => by
    change Atom.rel R _ = _
    congr 1
    funext i
    exact denote_quoteTerm (args i)
  | .eq l r => by
    change Atom.eq (denote (quoteTerm l)) (denote (quoteTerm r)) = _
    rw [denote_quoteTerm, denote_quoteTerm]

/-- Quoting and then denoting gives back the term, atom or rule. -/
theorem denote_quote {L : Language.{u, u}} {Var : Type u} (s : PhraseSort)
    (d : Denotation L Var s) : denote (quote s d) = d := by
  cases s with
  | term => exact denote_quoteTerm d
  | atom => exact denote_quoteAtom d
  | rule =>
    obtain ⟨h, b⟩ := d
    change (⟨denote (quoteAtom h), List.ofFn fun i : Fin b.length => denote (quoteAtom (b.get i))⟩ :
      Rule L Var) = _
    simp only [denote_quoteAtom, List.ofFn_get]

/-- `entailmentSystem` translates conservatively into the presentation: a theory is quoted rule by rule, and a query is quoted. -/
def conservativeTranslation (L : Language.{u, u}) (Var : Type u) :
    (entailmentSystem L Var).ConservativeTranslation (syntacticLogic L Var).toEntailmentSystem where
  onTheory T := ⟨quote .rule '' T, trivial⟩
  onQuery q := quote .atom q
  entails_iff T q := by
    have himage : denote '' (quote .rule '' (show Set (Rule L Var) from T)) = T := by
      ext r
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact (congrArg (· ∈ (show Set (Rule L Var) from T)) (denote_quote .rule d)).mpr hd
      · intro h
        exact ⟨quote .rule r, ⟨r, h, rfl⟩, denote_quote .rule r⟩
    exact Iff.of_eq (congrArg₂ (entailmentSystem L Var).Entails himage (denote_quote .atom q))

end Cslib.Logic.HornEquality
