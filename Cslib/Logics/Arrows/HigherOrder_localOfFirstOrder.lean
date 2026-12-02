/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HigherOrder.localOfFirstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- A function or relation symbol applied to `n` terms becomes `n` applications of a constant. -/
def HigherOrder.localOfFirstOrder (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (HigherOrder.syntacticLogic (HigherOrder.FirstOrderConstant L)) :=
  sorry

end Cslib.Logic
