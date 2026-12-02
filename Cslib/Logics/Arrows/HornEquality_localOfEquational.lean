/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings
public import Cslib.Logics.HornEquality.Equational

/-! # HornEquality.localOfEquational -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- The translation of each sort: terms to terms, equations to atoms, axioms to rules. -/
def HornEquality.sortOfEquational : Equational.PhraseSort → HornEquality.PhraseSort
  | .term => .term
  | .equation => .atom
  | .axiom => .rule

/-- Variables, function symbols and terms are kept; an equation becomes an equation atom; an axiom becomes a rule with no body whose head is the translated equation. -/
def HornEquality.translationOfEquational (L : Language.{u, u}) (Var : Type u) :
    Translation (Equational.signature L Var) (HornEquality.signature L Var) where
  onSort := HornEquality.sortOfEquational
  template
    | .var x => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.var x) fun p => p.elim
    | .func f => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.func f)
        fun i => .hole ⟨i, rfl⟩
    | .equation => Phrase.con (S := HornEquality.signature L Var) HornEquality.Constructor.equal
        fun b => .hole ⟨b, rfl⟩
    | .axiom => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.rule 0)
        fun p => match p with
          | none => .hole ⟨(0 : Fin 1), rfl⟩
          | some i => i.elim0

/-- What the translation of a denotation denotes. -/
def HornEquality.denotationOfEquational (L : Language.{u, u}) (Var : Type u) :
    (s : Equational.PhraseSort) → Equational.Denotation L Var s →
      HornEquality.Denotation L Var (HornEquality.sortOfEquational s)
  | .term, t => t
  | .equation, e => Atom.eq e.lhs e.rhs
  | .axiom, e => ⟨Atom.eq e.lhs e.rhs, []⟩

theorem HornEquality.denote_translationOfEquational (L : Language.{u, u}) (Var : Type u) :
    ∀ {s : Equational.PhraseSort} (φ : Closed (Equational.signature L Var) s),
      HornEquality.denote ((HornEquality.translationOfEquational L Var).apply φ) =
        HornEquality.denotationOfEquational L Var s (Equational.denote φ)
  | _, .hole h => h.elim
  | _, .con (Equational.Constructor.var x) _ => rfl
  | _, .con (Equational.Constructor.func f) args => by
    change Language.Term.func f _ = Language.Term.func f _
    congr 1
    funext i
    exact HornEquality.denote_translationOfEquational L Var (args i)
  | _, .con Equational.Constructor.equation args => by
    change Atom.eq _ _ = Atom.eq _ _
    exact congrArg₂ Atom.eq (HornEquality.denote_translationOfEquational L Var (args false))
      (HornEquality.denote_translationOfEquational L Var (args true))
  | _, .con Equational.Constructor.axiom args => by
    have h0 := HornEquality.denote_translationOfEquational L Var (args (show Fin 1 from 0))
    change (⟨_, List.ofFn _⟩ : Rule L Var) = _
    simp only
    exact congrArg (fun a => (⟨a, []⟩ : Rule L Var)) h0

/-- An equation becomes an equation atom, and an axiom becomes a rule with no body. -/
def HornEquality.localOfEquational (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (Equational.syntacticLogic L Var) (HornEquality.syntacticLogic L Var) where
  translation := HornEquality.translationOfEquational L Var
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    have himage : HornEquality.denote ''
        ((fun φ => ((HornEquality.translationOfEquational L Var).apply φ).castSort rfl) '' T) =
        (fun e : Equational.Equation L Var => (⟨Atom.eq e.lhs e.rhs, []⟩ : Rule L Var)) ''
          (Equational.denote '' T) := by
      ext e
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨Equational.denote φ, ⟨φ, hφ, rfl⟩,
          (HornEquality.denote_translationOfEquational L Var φ).symm⟩
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨_, ⟨φ, hφ, rfl⟩, HornEquality.denote_translationOfEquational L Var φ⟩
    have hq : HornEquality.denote (((HornEquality.translationOfEquational L Var).apply q).castSort rfl) =
        Atom.eq (Equational.denote q).lhs (Equational.denote q).rhs :=
      HornEquality.denote_translationOfEquational L Var q
    exact (Iff.of_eq (congrArg₂ (HornEquality.entailmentSystem L Var).Entails himage hq)).trans
      ((HornEquality.ofEquational L Var).entails_iff (Equational.denote (s := .axiom) '' T)
        (Equational.denote (s := .equation) q))

end Cslib.Logic
