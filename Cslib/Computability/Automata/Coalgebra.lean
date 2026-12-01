/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Init
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.MyhillNerode

/-! # Deterministic automata as coalgebras

A deterministic automaton over alphabet `α` with state set `X` is a coalgebra
`X → Prop × (α → X)` of the endofunctor `F X = Prop × (α → X)` on `Type`: each state says whether
it accepts and where each letter leads. Languages over `α` form the final `F`-coalgebra: a
language `L` accepts iff `[] ∈ L`, and letter `a` leads to the left quotient of `L` by `[a]`
(the Brzozowski derivative). The unique coalgebra morphism into it sends a state to the language
it accepts.

## Main definitions

- `automatonFunctor α` : the endofunctor `X ↦ Prop × (α → X)`.
- `languageCoalgebra α` : `Language α` with acceptance of `[]` and left quotients.
- `behaviour A` : the language accepted from each state of a coalgebra `A`.
- `_root_.DFA.toCoalgebra` : a Mathlib DFA as a coalgebra, forgetting its start state.

## Main statements

- `languageCoalgebraIsTerminal` : `languageCoalgebra α` is a final coalgebra.
- `behaviour_comp` : coalgebra morphisms preserve behaviour.
- `behaviour_toCoalgebra_start` : the behaviour of a DFA's start state is the language it accepts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Endofunctor CategoryTheory.Limits

namespace Cslib.Automata.Coalgebra

universe u

variable (α : Type u)

/-- The endofunctor `X ↦ Prop × (α → X)` of deterministic automata over `α`. -/
def automatonFunctor : Type u ⥤ Type u where
  obj X := ULift.{u} Prop × (α → X)
  map f := TypeCat.ofHom fun p => (p.1, f ∘ p.2)

/-- Languages over `α`: `L` accepts iff `[] ∈ L`; letter `a` leads to `{w | a :: w ∈ L}`. -/
def languageCoalgebra : Coalgebra (automatonFunctor α) where
  V := Language α
  str := TypeCat.ofHom fun (L : Language α) => (ULift.up ([] ∈ L), fun a => L.leftQuotient [a])

variable {α}

@[simp]
theorem languageCoalgebra_str_apply (L : Language α) :
    (languageCoalgebra α).str L = (ULift.up ([] ∈ L), fun a => L.leftQuotient [a]) :=
  rfl

@[simp]
theorem automatonFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (p : (automatonFunctor α).obj X) :
    (automatonFunctor α).map f p = (p.1, fun a => f (p.2 a)) :=
  rfl

/-- The state reached from `x` after reading `w`. -/
def run (A : Coalgebra (automatonFunctor α)) (x : A.V) : List α → A.V
  | [] => x
  | a :: w => run A ((A.str x).2 a) w

/-- State `x` accepts. -/
def Accepts (A : Coalgebra (automatonFunctor α)) (x : A.V) : Prop := (A.str x).1.down

/-- The language accepted from each state. -/
def behaviour (A : Coalgebra (automatonFunctor α)) (x : A.V) : Language α :=
  {w | Accepts A (run A x w)}

theorem str_apply_of_hom {A B : Coalgebra (automatonFunctor α)} (f : A ⟶ B) (x : A.V) :
    B.str (f.f x) = (ULift.up (A.str x).1.down, fun a => f.f ((A.str x).2 a)) :=
  (types_congr_hom f.h x).symm

theorem run_comp {A B : Coalgebra (automatonFunctor α)} (f : A ⟶ B) :
    ∀ (x : A.V) (w : List α), run B (f.f x) w = f.f (run A x w)
  | _, [] => rfl
  | x, a :: w => by
    simp only [run, str_apply_of_hom f x]
    exact run_comp f _ w

/-- Coalgebra morphisms preserve behaviour. -/
theorem behaviour_comp {A B : Coalgebra (automatonFunctor α)} (f : A ⟶ B) (x : A.V) :
    behaviour B (f.f x) = behaviour A x := by
  ext w
  simp only [behaviour, run_comp, Accepts, str_apply_of_hom]

theorem run_languageCoalgebra (L : Language α) (w : List α) :
    run (languageCoalgebra α) L w = L.leftQuotient w := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    change run _ (((languageCoalgebra α).str L).2 a) w = _
    rw [languageCoalgebra_str_apply, ih]
    exact (Language.leftQuotient_append L [a] w).symm

/-- The behaviour of a language, as a state of the final coalgebra, is itself. -/
theorem behaviour_languageCoalgebra (L : Language α) : behaviour (languageCoalgebra α) L = L := by
  ext w
  change Accepts _ _ ↔ _
  simp [Accepts, run_languageCoalgebra]

/-- `behaviour A` as a coalgebra morphism into `languageCoalgebra α`. -/
def behaviourHom (A : Coalgebra (automatonFunctor α)) : A ⟶ languageCoalgebra α where
  f := TypeCat.ofHom (behaviour A)
  h := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    simp only [types_comp_apply, automatonFunctor_map_apply]
    refine Prod.ext ?_ (funext fun a => ?_)
    · change _ = ULift.up (Accepts A (run A x []))
      rfl
    · rfl

/-- Languages form a final coalgebra of `automatonFunctor α`. -/
def languageCoalgebraIsTerminal : IsTerminal (languageCoalgebra α) :=
  IsTerminal.ofUniqueHom behaviourHom fun A f => by
    ext x
    change f.f x = behaviour A x
    exact (behaviour_languageCoalgebra (α := α) (f.f x)).symm.trans (behaviour_comp f x)

end Cslib.Automata.Coalgebra

namespace DFA

open Cslib.Automata.Coalgebra

variable {α σ : Type*}

/-- A DFA as a coalgebra of `automatonFunctor α`, forgetting the start state. -/
def toCoalgebra {α σ : Type u} (M : DFA α σ) : Coalgebra (automatonFunctor α) where
  V := σ
  str := TypeCat.ofHom fun q => (ULift.up (q ∈ M.accept), M.step q)

theorem run_toCoalgebra {α σ : Type u} (M : DFA α σ) (q : σ) (w : List α) :
    run M.toCoalgebra q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- The behaviour of a DFA's start state is the language the DFA accepts. -/
theorem behaviour_toCoalgebra_start {α σ : Type u} (M : DFA α σ) :
    behaviour M.toCoalgebra M.start = M.accepts := by
  ext w
  change Accepts _ (run _ _ w) ↔ _
  rw [run_toCoalgebra]
  rfl

end DFA
