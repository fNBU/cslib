/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderLogic.isEmpty_localEmbedding_higherOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Higher-order logic with standard semantics is not compact, and first-order logic is. Needs constants for zero and successor. -/
theorem FirstOrderLogic.isEmpty_localEmbedding_higherOrder (L : Language.{u, u}) (Var : Type u)
    (C : HigherOrder.Ty → Type u) :
    IsEmpty (LocalEmbedding (HigherOrder.syntacticLogic C)
      (FirstOrderLogic.syntacticLogic L Var)) := by
  sorry

end Cslib.Logic
