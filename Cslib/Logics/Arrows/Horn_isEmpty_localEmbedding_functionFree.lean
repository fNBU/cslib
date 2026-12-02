/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Horn.isEmpty_localEmbedding_functionFree -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Grounding is not local: with two constants and a variable, the fact `p(x)` entails `p(c)` for both constants, and no single propositional clause does that for two distinct query atoms. -/
theorem Horn.isEmpty_localEmbedding_functionFree (Pred Var Const Atom : Type u) (arity : Pred → ℕ)
    [DecidableEq Atom]
    [Nonempty Pred] [Nonempty Var] [Nontrivial Const] :
    IsEmpty (LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (Horn.syntacticLogic Atom)) := by
  sorry

end Cslib.Logic
