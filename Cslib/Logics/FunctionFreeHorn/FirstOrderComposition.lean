/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrderHorn.FirstOrder
public import Cslib.Logics.FunctionFreeHorn.FirstOrderEmbedding
public import Cslib.Logics.FunctionFreeHorn.FirstOrderHornEmbedding

/-! # The two embeddings of function-free Horn programs in first-order logic agree

Translating a function-free Horn program to a Horn program with function symbols and then to
first-order logic gives a theory with the same first-order consequences as translating it to
first-order logic directly.

## Main statements

- `toFirstOrderHorn_trans_toFirstOrder_agrees` : the composite embedding agrees with
  `toFirstOrder`.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder

universe u

/-- Function-free Horn → Horn with function symbols → first-order logic agrees with the direct
embedding function-free Horn → first-order logic. -/
theorem toFirstOrderHorn_trans_toFirstOrder_agrees (Pred Var Const : Type u) [DecidableEq Var]
    [Nonempty Const] :
    ((toFirstOrderHorn Pred Var Const).trans
      (FirstOrderHorn.toFirstOrder (language Pred Const) Var)).Agrees
      (toFirstOrder Pred Var Const) := by
  sorry

end Cslib.Logic.FunctionFreeHorn
