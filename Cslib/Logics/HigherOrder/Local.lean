/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.HigherOrder.Basic

/-! # Higher-order logic as a syntactic logic

The syntax of higher-order logic over a signature `C` of typed constants has one sort for each simple type. Its constructors are those of `HigherOrder.Term`. Sentences and queries both have sort `prop`.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `quote`, `denoteEquiv` : closed phrases of each sort correspond one-to-one to terms of that type.
- `isomorphism` : the presentation is isomorphic to `HigherOrder.entailmentSystem`.
-/

@[expose] public section

namespace Cslib.Logic.HigherOrder

universe u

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

/-- The syntax of higher-order logic. The positions of an application are the function (`false`) and the argument (`true`), those of an implication its premise (`false`) and conclusion (`true`), and those of an equality its left-hand side (`false`) and right-hand side (`true`). -/
def signature (C : Ty → Type u) : Signature where
  Sorts := Ty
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
  argSort
    | .app a b, p => bif p then a else .arrow a b
    | .lam _ b _, _ => b
    | .imp, _ => .prop
    | .all _ _, _ => .prop
    | .eq a, _ => a
    | .var _ _, p => p.elim
    | .const _ _, p => p.elim
    | .bot, p => p.elim
  result
    | .var a _ => a
    | .const a _ => a
    | .app _ b => b
    | .lam a b _ => .arrow a b
    | .bot => .prop
    | .imp => .prop
    | .all _ _ => .prop
    | .eq _ => .prop

/-- The term a closed phrase denotes. -/
def denote {C : Ty → Type u} {a : Ty} (φ : Closed (signature C) a) : Term C a :=
  Phrase.fold (S := signature C) (X := Term C)
    (fun c => match c with
      | .var _ x => fun _ => Term.var x
      | .const _ c => fun _ => Term.const c
      | .app _ _ => fun args => Term.app (args false) (args true)
      | .lam a _ x => fun args => Term.lam a x (args PUnit.unit)
      | .bot => fun _ => Term.bot
      | .imp => fun args => Term.imp (args false) (args true)
      | .all a x => fun args => Term.all a x (args PUnit.unit)
      | .eq _ => fun args => Term.eq (args false) (args true)) φ

/-- Higher-order logic as a syntactic logic: sentences and queries are propositions, and entailment is that of `entailmentSystem` on the denoted terms. -/
def syntacticLogic (C : Ty → Type u) : SyntacticLogic.{0, u} where
  signature := signature C
  sentence := .prop
  query := .prop
  IsTheory _ := True
  Entails T q := (entailmentSystem.{u, 0} C).Entails (denote '' T) (denote q)

/-- The closed phrase for a term. -/
def quote {C : Ty → Type u} : {a : Ty} → Term C a → Closed (signature C) a
  | _, .var x => Phrase.con (S := signature C) (Constructor.var _ x) fun p => p.elim
  | _, .const c => Phrase.con (S := signature C) (Constructor.const _ c) fun p => p.elim
  | _, .app f t => Phrase.con (S := signature C) (Constructor.app _ _) fun p =>
      match p with
      | false => quote f
      | true => quote t
  | _, .lam a x t => Phrase.con (S := signature C) (Constructor.lam a _ x) fun _ => quote t
  | _, .bot => Phrase.con (S := signature C) Constructor.bot fun p => p.elim
  | _, .imp p q => Phrase.con (S := signature C) Constructor.imp fun b =>
      match b with
      | false => quote p
      | true => quote q
  | _, .all a x p => Phrase.con (S := signature C) (Constructor.all a x) fun _ => quote p
  | _, .eq s t => Phrase.con (S := signature C) (Constructor.eq _) fun b =>
      match b with
      | false => quote s
      | true => quote t

/-- Quoting and then denoting gives back the term. -/
theorem denote_quote {C : Ty → Type u} : ∀ {a : Ty} (t : Term C a), denote (quote t) = t
  | _, .var _ => rfl
  | _, .const _ => rfl
  | _, .app f t => by
    change Term.app (denote (quote f)) (denote (quote t)) = _
    rw [denote_quote f, denote_quote t]
  | _, .lam a x t => by
    change Term.lam a x (denote (quote t)) = _
    rw [denote_quote t]
  | _, .bot => rfl
  | _, .imp p q => by
    change Term.imp (denote (quote p)) (denote (quote q)) = _
    rw [denote_quote p, denote_quote q]
  | _, .all a x p => by
    change Term.all a x (denote (quote p)) = _
    rw [denote_quote p]
  | _, .eq s t => by
    change Term.eq (denote (quote s)) (denote (quote t)) = _
    rw [denote_quote s, denote_quote t]

/-- Denoting and then quoting gives back the phrase. -/
theorem quote_denote {C : Ty → Type u} :
    ∀ {a : Ty} (φ : Closed (signature C) a), quote (denote φ) = φ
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

/-- Closed phrases of each sort correspond one-to-one to terms of that type. -/
def denoteEquiv (C : Ty → Type u) (a : Ty) : Closed (signature C) a ≃ Term C a where
  toFun := denote
  invFun := quote
  left_inv := quote_denote
  right_inv := denote_quote

/-- The syntactic presentation of higher-order logic is isomorphic to `entailmentSystem`: theories correspond through the image under `denote`, and queries through `denote`. -/
def isomorphism (C : Ty → Type u) :
    (syntacticLogic C).toEntailmentSystem.Isomorphism (entailmentSystem.{u, 0} C) where
  onTheory :=
    { toFun := fun T => denote '' T.1
      invFun := fun E => ⟨quote '' E, trivial⟩
      left_inv := fun T => by
        apply Subtype.ext
        change quote '' (denote '' T.1) = T.1
        ext φ
        constructor
        · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
          exact (congrArg (· ∈ T.1) (quote_denote ψ)).mpr hψ
        · intro h
          exact ⟨denote φ, ⟨φ, h, rfl⟩, quote_denote φ⟩
      right_inv := fun E => by
        change denote '' (quote '' E) = E
        ext e
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact (congrArg (fun x : Term C .prop => x ∈ (show Set (Term C .prop) from E)) (denote_quote d)).mpr hd
        · intro h
          exact ⟨quote e, ⟨e, h, rfl⟩, denote_quote e⟩ }
  onQuery := denoteEquiv C .prop
  entails_iff _ _ := Iff.rfl

end Cslib.Logic.HigherOrder
