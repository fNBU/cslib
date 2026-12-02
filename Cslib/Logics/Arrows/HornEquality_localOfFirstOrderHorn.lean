/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HornEquality.localOfFirstOrderHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Every constructor is translated to itself. -/
def HornEquality.localOfFirstOrderHorn (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderHorn.syntacticLogic L Var) (HornEquality.syntacticLogic L Var) :=
  sorry

end Cslib.Logic
