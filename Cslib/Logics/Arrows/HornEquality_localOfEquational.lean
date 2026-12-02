/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HornEquality.localOfEquational -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- An equation becomes an equation atom, and an axiom becomes a rule with no body. -/
def HornEquality.localOfEquational (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (Equational.syntacticLogic L Var) (HornEquality.syntacticLogic L Var) :=
  sorry

end Cslib.Logic
