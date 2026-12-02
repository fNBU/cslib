/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.HigherOrder.Basic

/-! # Higher-order logic as a syntactic logic

The syntax of higher-order logic over a signature `C` of typed constants has one sort for each simple type, and a sort of axioms. Its constructors are those of `HigherOrder.Term` and `axiom`, which makes an axiom from a proposition. Sentences are axioms and queries are propositions.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `quote`, `denoteEquiv` : closed phrases of each sort correspond one-to-one to terms, axioms corresponding to propositions.
- `isomorphism` : the presentation is isomorphic to `HigherOrder.entailmentSystem`.
-/

@[expose] public section

namespace Cslib.Logic.HigherOrder

universe u

/-- The sorts of phrases of higher-order logic. -/
inductive PhraseSort where
  /-- Terms of type `a`. -/
  | ty (a : Ty)
  /-- Axioms. -/
  | «axiom»

/-- The constructors of higher-order logic over the constants `C`. -/
inductive Constructor (C : Ty → Type u) where
  /-- The variable named `x` at type `a`. -/
  | var (a : Ty) (x : ℕ)
  /-- A constant of type `a`. -/
  | const (a : Ty) (c : C a)
  /-- Application of a function of type `a → b` to an argument of type `a`. -/
  | app (a b : Ty)
  /-- Abstraction of the variable named `x` at type `a` over a body of type `b`. -/
  | lam (a b : Ty) (x : ℕ)
  /-- Falsity. -/
  | bot
  /-- Implication. -/
  | imp
  /-- Universal quantification over the variable named `x` at type `a`. -/
  | all (a : Ty) (x : ℕ)
  /-- Equality at type `a`. -/
  | eq (a : Ty)
  /-- The axiom stating a proposition. -/
  | «axiom»

/-- The syntax of higher-order logic. The positions of an application are the function (`false`) and the argument (`true`), those of an implication its premise (`false`) and conclusion (`true`), and those of an equality its left-hand side (`false`) and right-hand side (`true`). -/
def signature (C : Ty → Type u) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor C
  Position
    | .var _ _ => PEmpty
    | .const _ _ => PEmpty
    | .app _ _ => Bool
    | .lam _ _ _ => PUnit
    | .bot => PEmpty
    | .imp => Bool
    | .all _ _ => PUnit
    | .eq _ => Bool
    | .«axiom» => PUnit
  argSort
    | .app a b, p => bif p then .ty a else .ty (.arrow a b)
    | .lam _ b _, _ => .ty b
    | .imp, _ => .ty .prop
    | .all _ _, _ => .ty .prop
    | .eq a, _ => .ty a
    | .«axiom», _ => .ty .prop
    | .var _ _, p => p.elim
    | .const _ _, p => p.elim
    | .bot, p => p.elim
  result
    | .var a _ => .ty a
    | .const a _ => .ty a
    | .app _ b => .ty b
    | .lam a b _ => .ty (.arrow a b)
    | .bot => .ty .prop
    | .imp => .ty .prop
    | .all _ _ => .ty .prop
    | .eq _ => .ty .prop
    | .«axiom» => .«axiom»

/-- What a closed phrase of each sort denotes: a term, or for an axiom the proposition it states. -/
def Denotation (C : Ty → Type u) : PhraseSort → Type u
  | .ty a => Term C a
  | .«axiom» => Term C .prop

/-- The term or proposition a closed phrase denotes. -/
def denote {C : Ty → Type u} {s : PhraseSort} (φ : Closed (signature C) s) : Denotation C s :=
  Phrase.fold (S := signature C) (X := Denotation C)
    (fun c => match c with
      | .var _ x => fun _ => Term.var x
      | .const _ c => fun _ => Term.const c
      | .app _ _ => fun args => Term.app (args false) (args true)
      | .lam a _ x => fun args => Term.lam a x (args PUnit.unit)
      | .bot => fun _ => Term.bot
      | .imp => fun args => Term.imp (args false) (args true)
      | .all a x => fun args => Term.all a x (args PUnit.unit)
      | .eq _ => fun args => Term.eq (args false) (args true)
      | .«axiom» => fun args => args PUnit.unit) φ

/-- Higher-order logic as a syntactic logic: sentences and queries are propositions, and entailment is that of `entailmentSystem` on the denoted terms. -/
def syntacticLogic (C : Ty → Type u) : SyntacticLogic.{0, u} where
  signature := signature C
  sentence := .«axiom»
  query := .ty .prop
  IsTheory _ := True
  Entails T q := (entailmentSystem.{u, 0} C).Entails (denote '' T) (denote (s := .ty .prop) q)

/-- The closed phrase for a term. -/
def quoteTy {C : Ty → Type u} : {a : Ty} → Term C a → Closed (signature C) (.ty a)
  | _, .var x => Phrase.con (S := signature C) (Constructor.var _ x) fun p => p.elim
  | _, .const c => Phrase.con (S := signature C) (Constructor.const _ c) fun p => p.elim
  | _, .app f t => Phrase.con (S := signature C) (Constructor.app _ _) fun p =>
      match p with
      | false => quoteTy f
      | true => quoteTy t
  | _, .lam a x t => Phrase.con (S := signature C) (Constructor.lam a _ x) fun _ => quoteTy t
  | _, .bot => Phrase.con (S := signature C) Constructor.bot fun p => p.elim
  | _, .imp p q => Phrase.con (S := signature C) Constructor.imp fun b =>
      match b with
      | false => quoteTy p
      | true => quoteTy q
  | _, .all a x p => Phrase.con (S := signature C) (Constructor.all a x) fun _ => quoteTy p
  | _, .eq s t => Phrase.con (S := signature C) (Constructor.eq _) fun b =>
      match b with
      | false => quoteTy s
      | true => quoteTy t


/-- The closed phrase for a term or an axiom. -/
def quote {C : Ty → Type u} : (s : PhraseSort) → Denotation C s → Closed (signature C) s
  | .ty _, t => quoteTy t
  | .«axiom», p => Phrase.con (S := signature C) Constructor.«axiom» fun _ => quoteTy p

/-- Quoting and then denoting gives back the term. -/
theorem denote_quoteTy {C : Ty → Type u} : ∀ {a : Ty} (t : Term C a), denote (quoteTy t) = t
  | _, .var _ => rfl
  | _, .const _ => rfl
  | _, .app f t => by
    change Term.app (denote (quoteTy f)) (denote (quoteTy t)) = _
    rw [denote_quoteTy f, denote_quoteTy t]
  | _, .lam a x t => by
    change Term.lam a x (denote (quoteTy t)) = _
    rw [denote_quoteTy t]
  | _, .bot => rfl
  | _, .imp p q => by
    change Term.imp (denote (quoteTy p)) (denote (quoteTy q)) = _
    rw [denote_quoteTy p, denote_quoteTy q]
  | _, .all a x p => by
    change Term.all a x (denote (quoteTy p)) = _
    rw [denote_quoteTy p]
  | _, .eq s t => by
    change Term.eq (denote (quoteTy s)) (denote (quoteTy t)) = _
    rw [denote_quoteTy s, denote_quoteTy t]

/-- Quoting and then denoting gives back the term or proposition. -/
theorem denote_quote {C : Ty → Type u} (s : PhraseSort) (d : Denotation C s) :
    denote (quote s d) = d := by
  cases s with
  | ty a => exact denote_quoteTy d
  | «axiom» => exact denote_quoteTy (C := C) (a := .prop) d

/-- Denoting and then quoting gives back the phrase. -/
theorem quote_denote {C : Ty → Type u} :
    ∀ {s : PhraseSort} (φ : Closed (signature C) s), quote s (denote φ) = φ
  | _, .hole h => h.elim
  | _, .con (Constructor.var a x) args => by
    change Phrase.con (S := signature C) (Constructor.var a x) _ = _
    congr 1
    funext p
    exact p.elim
  | _, .con (Constructor.const a c) args => by
    change Phrase.con (S := signature C) (Constructor.const a c) _ = _
    congr 1
    funext p
    exact p.elim
  | _, .con (Constructor.app a b) args => by
    change Phrase.con (S := signature C) (Constructor.app a b) _ = _
    congr 1
    funext p
    cases p
    · exact quote_denote (args false)
    · exact quote_denote (args true)
  | _, .con (Constructor.lam a b x) args => by
    change Phrase.con (S := signature C) (Constructor.lam a b x) _ = _
    congr 1
    funext p
    exact quote_denote (args PUnit.unit)
  | _, .con Constructor.bot args => by
    change Phrase.con (S := signature C) Constructor.bot _ = _
    congr 1
    funext p
    exact p.elim
  | _, .con Constructor.imp args => by
    change Phrase.con (S := signature C) Constructor.imp _ = _
    congr 1
    funext p
    cases p
    · exact quote_denote (args false)
    · exact quote_denote (args true)
  | _, .con (Constructor.all a x) args => by
    change Phrase.con (S := signature C) (Constructor.all a x) _ = _
    congr 1
    funext p
    exact quote_denote (args PUnit.unit)
  | _, .con (Constructor.eq a) args => by
    change Phrase.con (S := signature C) (Constructor.eq a) _ = _
    congr 1
    funext p
    cases p
    · exact quote_denote (args false)
    · exact quote_denote (args true)
  | _, .con Constructor.«axiom» args => by
    change Phrase.con (S := signature C) Constructor.«axiom» _ = _
    congr 1
    funext p
    exact quote_denote (args PUnit.unit)

/-- Closed phrases of each sort correspond one-to-one to terms of that type. -/
def denoteEquiv (C : Ty → Type u) (s : PhraseSort) : Closed (signature C) s ≃ Denotation C s where
  toFun := denote
  invFun := quote s
  left_inv := quote_denote
  right_inv := denote_quote s

/-- The syntactic presentation of higher-order logic is isomorphic to `entailmentSystem`: theories correspond through the image under `denote`, and queries through `denote`. -/
def isomorphism (C : Ty → Type u) :
    (syntacticLogic C).toEntailmentSystem.Isomorphism (entailmentSystem.{u, 0} C) where
  onTheory :=
    { toFun := fun T => denote '' T.1
      invFun := fun E => ⟨quote .«axiom» '' E, trivial⟩
      left_inv := fun T => by
        apply Subtype.ext
        change quote .«axiom» '' (denote '' T.1) = T.1
        ext φ
        constructor
        · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
          exact (congrArg (· ∈ T.1) (quote_denote ψ)).mpr hψ
        · intro h
          exact ⟨denote φ, ⟨φ, h, rfl⟩, quote_denote φ⟩
      right_inv := fun E => by
        change denote '' (quote .«axiom» '' E) = E
        ext e
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact (congrArg (fun x : Term C .prop => x ∈ (show Set (Term C .prop) from E)) (denote_quote .«axiom» d)).mpr hd
        · intro h
          exact ⟨quote .«axiom» e, ⟨e, h, rfl⟩, denote_quote .«axiom» e⟩ }
  onQuery := denoteEquiv C (.ty .prop)
  entails_iff _ _ := Iff.rfl

end Cslib.Logic.HigherOrder
