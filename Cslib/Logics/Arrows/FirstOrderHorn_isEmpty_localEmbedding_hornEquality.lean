/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderHorn.isEmpty_localEmbedding_hornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Equality is not locally eliminable from Horn clauses. Needs a relation symbol and two closed terms. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_hornEquality (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic L Var)
      (FirstOrderHorn.syntacticLogic L Var)) := by
  sorry

end Cslib.Logic
