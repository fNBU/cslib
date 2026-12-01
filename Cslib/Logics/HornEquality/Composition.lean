/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.HornEquality.FirstOrder
public import Cslib.Logics.HornEquality.FirstOrderHorn

/-! # The two embeddings of Horn programs with function symbols in first-order logic agree

Reading a program as Horn clauses with equality and then translating to first-order logic gives a
theory with the same consequences as `FirstOrderHorn.toFirstOrder`.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder

universe u v w

/-- Horn with function symbols → Horn with equality → first-order logic agrees with the direct
embedding Horn with function symbols → first-order logic. -/
theorem ofFirstOrderHorn_trans_toFirstOrder_agrees (L : Language.{u, v}) (Var : Type w)
    [DecidableEq Var] :
    ((ofFirstOrderHorn L Var).trans (toFirstOrder L Var)).Agrees
      (FirstOrderHorn.toFirstOrder L Var) := by
  sorry

end Cslib.Logic.HornEquality
