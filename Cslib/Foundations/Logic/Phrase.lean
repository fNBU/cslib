/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Init
public import Mathlib.Data.Set.Basic

/-! # Signatures of syntax and their phrases

## Main definitions

- `Signature` : sorts, and constructors with argument positions, argument sorts and a result sort.
- `Phrase` : the phrases of a signature, with holes; `Closed` : phrases without holes.
- `Phrase.bind` : fill the holes with phrases; `Phrase.mapHoles` : rename the holes.
- `Phrase.foldWith` : evaluate a phrase in an algebra of the signature, given values for the
  holes; `Phrase.fold` : the case of a closed phrase.
- `Phrase.castSort` : read a phrase at an equal sort.
- `Context`, `Context.fill` : phrases with holes of one sort, and filling them.

## Main statements

- `Closed.induction` : induction on closed phrases.
- `Phrase.foldWith_bind` : evaluating after filling holes is evaluating with the values of the
  fillers.
-/

@[expose] public section

namespace Cslib.Logic

universe u v w w' w''

/-- A many-sorted signature of syntax: sorts, and constructors, each with its argument positions,
the sort of the argument at each position, and the sort of its result. A constructor may be one of
a family indexed by symbols. -/
structure Signature where
  /-- The sorts of phrases (term, atom, rule, formula, …). -/
  Sorts : Type u
  /-- The constructors. -/
  Constructor : Type v
  /-- The argument positions of a constructor. -/
  Position : Constructor → Type
  /-- The sort of the argument at a position. -/
  argSort : (c : Constructor) → Position c → Sorts
  /-- The sort of the phrase a constructor builds. -/
  result : Constructor → Sorts

/-- Phrases of sort `s` over the signature `S`, with holes of sort `t` drawn from `H t`. -/
inductive Phrase (S : Signature.{u, v}) (H : S.Sorts → Type w) : S.Sorts → Type (max u v w) where
  /-- A hole. -/
  | hole {s : S.Sorts} (h : H s) : Phrase S H s
  /-- A constructor applied to phrases of its argument sorts. -/
  | con (c : S.Constructor) (args : ∀ p : S.Position c, Phrase S H (S.argSort c p)) :
      Phrase S H (S.result c)

/-- Phrases without holes. -/
abbrev Closed (S : Signature.{u, v}) (s : S.Sorts) : Type (max u v) :=
  Phrase S (fun _ => PEmpty.{1}) s

variable {S : Signature.{u, v}} {H : S.Sorts → Type w} {H' : S.Sorts → Type w'}

namespace Phrase

/-! ### Reading a phrase at an equal sort -/

/-- Read a phrase of sort `s` as a phrase of the equal sort `t`. -/
def castSort {s t : S.Sorts} (h : s = t) (p : Phrase S H s) : Phrase S H t :=
  h ▸ p

@[simp]
theorem castSort_rfl {s : S.Sorts} (p : Phrase S H s) : p.castSort rfl = p :=
  rfl

@[simp]
theorem castSort_castSort {s t r : S.Sorts} (h₁ : s = t) (h₂ : t = r) (p : Phrase S H s) :
    (p.castSort h₁).castSort h₂ = p.castSort (h₁.trans h₂) := by
  subst h₁ h₂
  rfl

/-! ### Filling holes -/

/-- Fill every hole with a phrase. -/
def bind : {s : S.Sorts} → Phrase S H s → (∀ t, H t → Phrase S H' t) → Phrase S H' s
  | _, .hole h, f => f _ h
  | _, .con c args, f => .con c fun p => (args p).bind f

@[simp]
theorem bind_hole {s : S.Sorts} (h : H s) (f : ∀ t, H t → Phrase S H' t) :
    (hole h : Phrase S H s).bind f = f s h := by
  rfl

@[simp]
theorem bind_con (c : S.Constructor) (args : ∀ p : S.Position c, Phrase S H (S.argSort c p))
    (f : ∀ t, H t → Phrase S H' t) :
    (con c args).bind f = con c fun p => (args p).bind f := by
  rfl

theorem bind_castSort {s t : S.Sorts} (h : s = t) (p : Phrase S H s)
    (f : ∀ t, H t → Phrase S H' t) : (p.castSort h).bind f = (p.bind f).castSort h := by
  subst h
  rfl

@[simp]
theorem bind_hole_right {s : S.Sorts} (p : Phrase S H s) : (p.bind fun _ h => hole h) = p := by
  match p with
  | .hole h => rfl
  | .con c args =>
    simp only [bind_con]
    congr 1
    funext q
    exact bind_hole_right (args q)

theorem bind_bind {H'' : S.Sorts → Type w''} {s : S.Sorts} (p : Phrase S H s)
    (f : ∀ t, H t → Phrase S H' t) (g : ∀ t, H' t → Phrase S H'' t) :
    (p.bind f).bind g = p.bind fun t h => (f t h).bind g := by
  match p with
  | .hole h => rfl
  | .con c args =>
    simp only [bind_con]
    congr 1
    funext q
    exact bind_bind (args q) f g

/-- Rename the holes. -/
def mapHoles {s : S.Sorts} (f : ∀ t, H t → H' t) (p : Phrase S H s) : Phrase S H' s :=
  p.bind fun t h => hole (f t h)

/-! ### Evaluation in an algebra -/

section Fold

variable {X : S.Sorts → Sort w''}

/-- Evaluate a phrase in an algebra of the signature (a carrier for each sort and an operation
for each constructor), given a value for each hole. -/
def foldWith (alg : ∀ c : S.Constructor, (∀ p : S.Position c, X (S.argSort c p)) → X (S.result c))
    (env : ∀ t, H t → X t) : {s : S.Sorts} → Phrase S H s → X s
  | _, .hole h => env _ h
  | _, .con c args => alg c fun p => (args p).foldWith alg env

/-- Evaluate a closed phrase in an algebra of the signature. -/
def fold (alg : ∀ c : S.Constructor, (∀ p : S.Position c, X (S.argSort c p)) → X (S.result c))
    {s : S.Sorts} (φ : Phrase S (fun _ => PEmpty.{1}) s) : X s :=
  φ.foldWith alg fun _ h => h.elim

variable (alg : ∀ c : S.Constructor, (∀ p : S.Position c, X (S.argSort c p)) → X (S.result c))

@[simp]
theorem foldWith_hole (env : ∀ t, H t → X t) {s : S.Sorts} (h : H s) :
    (hole h : Phrase S H s).foldWith alg env = env s h := by
  rfl

@[simp]
theorem foldWith_con (env : ∀ t, H t → X t) (c : S.Constructor)
    (args : ∀ p : S.Position c, Phrase S H (S.argSort c p)) :
    (con c args).foldWith alg env = alg c fun p => (args p).foldWith alg env := by
  rfl

@[simp]
theorem fold_con (c : S.Constructor)
    (args : ∀ p : S.Position c, Phrase S (fun _ => PEmpty.{1}) (S.argSort c p)) :
    (con c args).fold alg = alg c fun p => (args p).fold alg := by
  rfl

theorem foldWith_castSort (env : ∀ t, H t → X t) {s t : S.Sorts} (h : s = t)
    (p : Phrase S H s) :
    (p.castSort h).foldWith alg env = cast (congrArg X h) (p.foldWith alg env) := by
  subst h
  rfl

/-- Evaluating after filling the holes is evaluating with the values of the fillers. -/
theorem foldWith_bind (env : ∀ t, H' t → X t) {s : S.Sorts} (p : Phrase S H s)
    (f : ∀ t, H t → Phrase S H' t) :
    (p.bind f).foldWith alg env = p.foldWith alg fun t h => (f t h).foldWith alg env := by
  match p with
  | .hole h => rfl
  | .con c args =>
    simp only [bind_con, foldWith_con]
    congr 1
    funext q
    exact foldWith_bind env (args q) f

end Fold

end Phrase

/-- Induction on closed phrases: a property holds of every closed phrase if it holds of a
constructor applied to arguments of which it holds. -/
theorem Closed.induction {motive : ∀ s : S.Sorts, Closed S s → Prop}
    (con : ∀ (c : S.Constructor) (args : ∀ p : S.Position c, Closed S (S.argSort c p)),
      (∀ p, motive _ (args p)) → motive _ (Phrase.con c args))
    {s : S.Sorts} (φ : Closed S s) : motive s φ := by
  match φ with
  | .con c args => exact con c args (fun p => Closed.induction con (args p))

/-- A context: a phrase of sort `r` with holes of sort `s`. -/
abbrev Context (S : Signature.{u, v}) (s r : S.Sorts) : Type (max u v) :=
  Phrase S (fun t => PLift (t = s)) r

/-- Put a closed phrase in every hole of a context. -/
def Context.fill {s r : S.Sorts} (C : Context S s r) (φ : Closed S s) : Closed S r :=
  C.bind fun _ h => φ.castSort h.down.symm

end Cslib.Logic
