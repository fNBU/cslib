/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Consequence

/-! # The two embeddings of finite propositional Horn programs in propositional Horn programs agree

A finite propositional Horn program over `Atom` reaches propositional Horn programs over
`GroundAtom Atom Const` in two ways: as a program over `Atom` whose atoms are then renamed to
predicates applied to no arguments, or as a function-free Horn program that is then grounded.

## Main statements

- `finEmbedding_trans_mapEmbedding_agrees` : the two composite embeddings agree.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

/-- An atom as the ground atom applying it to no arguments. -/
def nullary {Atom : Type u} (Const : Type w) (a : Atom) : GroundAtom Atom Const :=
  ⟨a, []⟩

theorem nullary_injective {Atom : Type u} (Const : Type w) :
    Function.Injective (nullary (Atom := Atom) Const) := by
  intro a b h
  exact congrArg GroundAtom.pred h

set_option linter.flexible false in
/-- Finite Horn → Horn, then renaming atoms to nullary ground atoms, agrees with
finite Horn → function-free Horn → Horn by grounding. -/
theorem finEmbedding_trans_mapEmbedding_agrees (Atom : Type u) (Var : Type v) (Const : Type w)
    [DecidableEq Atom] [DecidableEq Var] [DecidableEq Const] :
    ((Horn.finEmbedding Atom).trans
      (Horn.mapEmbedding (nullary Const) (nullary_injective Const))).Agrees
      ((ofFinHorn Atom Var Const).trans (toHorn Atom Var Const)) := by
  sorry

end Cslib.Logic.FunctionFreeHorn
