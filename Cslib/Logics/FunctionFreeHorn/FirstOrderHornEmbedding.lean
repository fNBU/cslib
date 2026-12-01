/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrderHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in Horn programs with function symbols

A function-free program over predicates `Pred` and constants `Const` is a Horn program over
`language Pred Const`, whose only function symbols are the constants. Input facts become rules
with an empty body.

## Main definitions

- `Atom.toFirstOrderHorn`, `GroundAtom.toFirstOrderHorn`, `Rule.toFirstOrderHorn` : the
  translation of syntax.
- `toFirstOrderHorn` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u

variable {Pred Var Const : Type u}

/-- An atom as an atom over `language Pred Const`. -/
def Atom.toFirstOrderHorn (a : Atom Pred Var Const) :
    FirstOrderHorn.Atom (language Pred Const) Var :=
  ⟨a.args.length, a.pred, fun i => a.args[i].toFOTerm Pred⟩

/-- A ground atom as an atom over `language Pred Const` with variables in `α`. -/
def GroundAtom.toFirstOrderHorn {α : Type*} (g : GroundAtom Pred Const) :
    FirstOrderHorn.Atom (language Pred Const) α :=
  ⟨g.args.length, g.pred, fun i => constTerm g.args[i]⟩

/-- A rule as a rule over `language Pred Const`. -/
noncomputable def Rule.toFirstOrderHorn (r : Rule Pred Var Const) :
    FirstOrderHorn.Rule (language Pred Const) Var :=
  ⟨r.head.toFirstOrderHorn, r.body.toList.map Atom.toFirstOrderHorn⟩

/-- Function-free Horn programs embed in Horn programs over `language Pred Const`. `Const` must be
nonempty: a fact becomes a rule with an empty body, and with variables and no constants there are
no substitutions, so that rule has no instance. -/
noncomputable def toFirstOrderHorn (Pred Var Const : Type u) [Nonempty Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (FirstOrderHorn.entailmentSystem (language Pred Const) Var) where
  onTheory T :=
    ⟨Rule.toFirstOrderHorn '' ↑T.1.rules ∪
      (fun g => ⟨g.toFirstOrderHorn, []⟩) '' (↑T.2 : Set (GroundAtom Pred Const))⟩
  onQuery := GroundAtom.toFirstOrderHorn
  entails_iff T g := by
    sorry

end Cslib.Logic.FunctionFreeHorn
