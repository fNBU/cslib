/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderHorn.localOfFunctionFree -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- A constant becomes a function symbol applied to no terms. -/
noncomputable def FirstOrderHorn.localOfFunctionFree (Pred Var Const : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (FirstOrderHorn.syntacticLogic (FunctionFreeHorn.language arity Const) Var) :=
  sorry

end Cslib.Logic
