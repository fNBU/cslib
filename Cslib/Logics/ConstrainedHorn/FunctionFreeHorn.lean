/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.ConstrainedHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in constrained Horn clauses

The background structure is the set of constants, each constant symbol denoting itself. Rules
become clauses with the constraint `⊤`, and input facts become clauses with an empty body.

`Const` must be nonempty: with variables and no constants there are no assignments, so a clause
for an input fact with no arguments constrains nothing.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder

universe u

variable {Pred Var Const : Type u}

/-- The constants as a structure for `language Pred Const`: each constant denotes itself. No
relation holds; constrained Horn clauses read only the terms. -/
@[instance_reducible]
def constantsStructure (Pred Const : Type u) : (language Pred Const).Structure Const where
  funMap := fun {n} => match n with
    | 0 => fun c _ => c
    | _ + 1 => fun f _ => PEmpty.elim f
  RelMap := fun _ _ => False

/-- An atom as a constrained-Horn atom. -/
def Atom.toConstrainedHorn (a : Atom Pred Var Const) :
    ConstrainedHorn.Atom (language Pred Const) Pred Var :=
  ⟨a.pred, a.args.map (Term.toFOTerm Pred)⟩

/-- A ground atom as a constrained-Horn atom with variables in `α`. -/
def GroundAtom.toConstrainedHorn {α : Type*} (g : GroundAtom Pred Const) :
    ConstrainedHorn.Atom (language Pred Const) Pred α :=
  ⟨g.pred, g.args.map constTerm⟩

/-- A rule as a clause with the constraint `⊤`. -/
noncomputable def Rule.toConstrainedHorn (r : Rule Pred Var Const) :
    ConstrainedHorn.Clause (language Pred Const) Pred Var :=
  ⟨r.head.toConstrainedHorn, r.body.toList.map Atom.toConstrainedHorn, ⊤⟩


attribute [local instance] constantsStructure

private theorem realize_constTerm {α : Type*} (v : α → Const) (c : Const) :
    (constTerm (Pred := Pred) (α := α) c).realize (M := Const) v = c := rfl

private theorem realize_toFOTerm_constants (σ : Var → Const) (t : Term Var Const) :
    (t.toFOTerm Pred).realize (M := Const) σ =
      t.subst σ := by
  cases t <;> rfl

private theorem atom_eval (σ : Var → Const) (a : Atom Pred Var Const) :
    (a.toConstrainedHorn).eval σ =
      ((a.subst σ).pred, (a.subst σ).args) := by
  simp only [Atom.toConstrainedHorn, ConstrainedHorn.Atom.eval, Atom.subst, List.map_map]
  refine Prod.ext rfl (List.map_congr_left fun t _ => ?_)
  exact realize_toFOTerm_constants σ t

private theorem ground_eval {α : Type*} (v : α → Const) (g : GroundAtom Pred Const) :
    (g.toConstrainedHorn (α := α)).eval v =
      (g.pred, g.args) := by
  simp only [GroundAtom.toConstrainedHorn, ConstrainedHorn.Atom.eval, List.map_map]
  refine Prod.ext rfl ?_
  exact (List.map_congr_left fun c _ => realize_constTerm v c).trans (List.map_id _)

/-- Function-free Horn logic embeds in constrained Horn clauses over the structure of
constants. -/
noncomputable def toConstrainedHorn (Pred Var Const : Type u) [DecidableEq Var]
    [DecidableEq Const] [Nonempty Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (@ConstrainedHorn.entailmentSystem (language Pred Const) Const
        (constantsStructure Pred Const) Pred Var) where
  onTheory T :=
    (Rule.toConstrainedHorn '' ↑T.program.rules ∪
      (fun g => ⟨g.toConstrainedHorn, [], ⊤⟩) '' (↑T.facts : Set (GroundAtom Pred Const)) :
      Set (ConstrainedHorn.Clause (language Pred Const) Pred Var))
  onQuery := GroundAtom.toConstrainedHorn
  entails_iff T g := by
    sorry

end Cslib.Logic.FunctionFreeHorn
