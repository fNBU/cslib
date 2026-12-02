/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderLogic.localOfHornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- A rule becomes the implication from the conjunction of its body to its head. -/
def FirstOrderLogic.localOfHornEquality (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (HornEquality.syntacticLogic L Var) (FirstOrderLogic.syntacticLogic L Var) :=
  sorry

end Cslib.Logic
