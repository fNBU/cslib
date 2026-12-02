/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderHorn.isEmpty_localEmbedding_firstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Negation and disjunction have no template in Horn clauses. Needs two relation symbols. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_firstOrder (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (FirstOrderHorn.syntacticLogic L Var)) := by
  sorry

end Cslib.Logic
