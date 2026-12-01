/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Mathlib.Data.Set.Basic

/-! # Higher-order logic with standard semantics

Simple type theory: types are built from individuals `ind` and propositions `prop` by function
types. Terms are variables, constants of a signature, application, abstraction, `⊥`, implication,
quantification at every type, and equality at every type. Variables are named by natural numbers,
and a name can be used at every type.

In the standard semantics a function type denotes the set of all functions. A domain `D` for the
individuals and an interpretation of the constants give every term a value under every
environment. A set of formulas entails a formula if, for every nonempty domain and interpretation
under which the set is true in every environment, the formula is true in every environment.

## Main definitions

- `Ty`, `Term` : syntax.
- `Ty.Sem`, `Env`, `Term.eval` : standard semantics.
- `consequenceSystem` : sets of formulas, formulas, and truth under every interpretation.
-/

@[expose] public section

namespace Cslib.Logic.HigherOrder

universe u w

/-- Simple types. -/
inductive Ty where
  /-- Individuals. -/
  | ind
  /-- Propositions. -/
  | prop
  /-- Functions from `a` to `b`. -/
  | arrow (a b : Ty)
deriving DecidableEq

/-- The type `ind → … → ind → b` with `n` arguments. -/
def Ty.arrows : ℕ → Ty → Ty
  | 0, b => b
  | n + 1, b => .arrow .ind (arrows n b)

/-- Terms over a signature `C` of typed constants. -/
inductive Term (C : Ty → Type u) : Ty → Type u where
  /-- The variable named `x`, at type `a`. -/
  | var {a : Ty} (x : ℕ) : Term C a
  /-- A constant. -/
  | const {a : Ty} (c : C a) : Term C a
  /-- Application. -/
  | app {a b : Ty} (f : Term C (.arrow a b)) (t : Term C a) : Term C b
  /-- Abstraction of the variable named `x` at type `a`. -/
  | lam {b : Ty} (a : Ty) (x : ℕ) (t : Term C b) : Term C (.arrow a b)
  /-- Falsity. -/
  | bot : Term C .prop
  /-- Implication. -/
  | imp (p q : Term C .prop) : Term C .prop
  /-- Universal quantification over the variable named `x` at type `a`. -/
  | all (a : Ty) (x : ℕ) (p : Term C .prop) : Term C .prop
  /-- Equality at type `a`. -/
  | eq {a : Ty} (s t : Term C a) : Term C .prop

/-- The denotation of a type over the domain `D`: function types denote all functions. -/
def Ty.Sem (D : Type w) : Ty → Type w
  | .ind => D
  | .prop => ULift.{w} Prop
  | .arrow a b => a.Sem D → b.Sem D

/-- An environment gives every variable name a value at every type. -/
abbrev Env (D : Type w) : Type w := ∀ a : Ty, ℕ → a.Sem D

/-- Change the value of the variable named `x` at type `a`. -/
def Env.update {D : Type w} (env : Env D) (a : Ty) (x : ℕ) (d : a.Sem D) : Env D :=
  fun b y => if h : a = b ∧ x = y then h.1 ▸ d else env b y

variable {C : Ty → Type u} {D : Type w}

/-- The value of a term under an interpretation of the constants and an environment. -/
def Term.eval (I : ∀ a, C a → a.Sem D) : {a : Ty} → Env D → Term C a → a.Sem D
  | _, env, .var x => env _ x
  | _, _, .const c => I _ c
  | _, env, .app f t => (f.eval I env) (t.eval I env)
  | _, env, .lam a x t => fun d => t.eval I (env.update a x d)
  | _, _, .bot => ⟨False⟩
  | _, env, .imp p q => ⟨(p.eval I env).down → (q.eval I env).down⟩
  | _, env, .all a x p => ⟨∀ d : a.Sem D, (p.eval I (env.update a x d)).down⟩
  | _, env, .eq s t => ⟨s.eval I env = t.eval I env⟩

/-- Higher-order logic over the signature `C`, with domains in universe `w`: a set of formulas
entails a formula if the formula is true in every environment under every interpretation, over a
nonempty domain, in which every formula of the set is true in every environment. -/
def consequenceSystem (C : Ty → Type u) : ConsequenceSystem where
  Theory := Set (Term C .prop)
  Query := Term C .prop
  Entails T φ := ∀ (D : Type w) [Nonempty D] (I : ∀ a, C a → a.Sem D),
    (∀ ψ ∈ T, ∀ env : Env D, (ψ.eval I env).down) → ∀ env : Env D, (φ.eval I env).down

end Cslib.Logic.HigherOrder
