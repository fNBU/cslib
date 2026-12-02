/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Horn.isEmpty_localEmbedding_functionFree_fin -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from function-free Horn programs to finite propositional Horn programs: a rule with variables has one clause as its translation, but stands for all its instances. Needs two constants, a variable and a predicate of positive arity. -/
theorem Horn.isEmpty_localEmbedding_functionFree_fin (Pred Var Const Atom : Type u) (arity : Pred → ℕ)
    [DecidableEq Atom] :
    IsEmpty (LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity) (Horn.finSyntacticLogic Atom)) := by
  sorry

end Cslib.Logic
