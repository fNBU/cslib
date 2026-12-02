/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FunctionFreeHorn.isEmpty_localEmbedding_constrainedHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from constrained Horn clauses to function-free Horn programs: constraints are formulas over the background (implication, `⊥`, quantifiers), and function-free Horn programs have no template for them. Add the weakest hypotheses the proof needs. -/
theorem FunctionFreeHorn.isEmpty_localEmbedding_constrainedHorn (L : Language.{u, u}) (D : Type u) [L.Structure D]
    [Nonempty D] (Pred Var Const : Type u) (arity : Pred → ℕ) :
    IsEmpty (LocalEmbedding (ConstrainedHorn.syntacticLogic L D Pred Var arity)
      (FunctionFreeHorn.syntacticLogic Pred Var Const arity)) := by
  sorry

end Cslib.Logic
