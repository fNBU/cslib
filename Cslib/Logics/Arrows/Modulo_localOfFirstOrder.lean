/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Modulo.localOfFirstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Every constructor is translated to itself; no symbol is fixed. -/
def Modulo.localOfFirstOrder (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (Modulo.syntacticLogic Language.empty L (fun _ _ => True) Var) :=
  sorry

end Cslib.Logic
