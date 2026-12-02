/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FunctionFreeHorn.isEmpty_localEmbedding_firstOrderHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from Horn programs with function symbols over `language arity Const` extended by a unary function symbol to function-free Horn programs: function-free terms have no constructor with arguments, so the template of a function symbol ignores its argument. State the language with a function symbol of positive arity. -/
theorem FunctionFreeHorn.isEmpty_localEmbedding_firstOrderHorn (L : Language.{u, u}) (Var Pred Const : Type u)
    (arity : Pred → ℕ) :
    IsEmpty (LocalEmbedding (FirstOrderHorn.syntacticLogic L Var) (FunctionFreeHorn.syntacticLogic Pred Var Const arity)) := by
  sorry

end Cslib.Logic
