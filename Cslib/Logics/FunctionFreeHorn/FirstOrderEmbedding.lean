/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in first-order logic

## Main definitions

- `toFirstOrder` : rules become universally closed implications and facts become atomic
  sentences; a ground atom is entailed by the program exactly when its sentence is a first-order
  consequence of the translated theory.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u

/-- Function-free Horn programs embed in first-order logic over `language Pred Const`. -/
noncomputable def toFirstOrder (Pred Var Const : Type u) [DecidableEq Var] [DecidableEq Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (firstOrderEntailmentSystem (language Pred Const)) where
  onTheory T := T.program.theory T.facts
  onQuery := GroundAtom.toSentence
  entails_iff T g := by
    sorry

end Cslib.Logic.FunctionFreeHorn
