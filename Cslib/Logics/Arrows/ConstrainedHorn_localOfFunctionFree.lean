/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # ConstrainedHorn.localOfFunctionFree -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- A rule becomes a clause with the constraint `⊤`. -/
noncomputable def ConstrainedHorn.localOfFunctionFree (Pred Var Const : Type u) [Nonempty Const] (arity : Pred → ℕ) :
    letI := FunctionFreeHorn.constantsStructure arity Const
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (ConstrainedHorn.syntacticLogic (FunctionFreeHorn.language arity Const) Const Pred Var arity) :=
  sorry

end Cslib.Logic
