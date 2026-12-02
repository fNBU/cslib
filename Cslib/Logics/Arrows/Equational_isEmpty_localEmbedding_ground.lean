/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Equational.isEmpty_localEmbedding_ground -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from equational theories to ground equations. Needs at least three variables and a function symbol of positive arity, or whatever the proof requires; the hypotheses are part of the statement. -/
theorem Equational.isEmpty_localEmbedding_ground (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (Equational.syntacticLogic L Var) (Equational.syntacticLogic L Empty)) := by
  sorry

end Cslib.Logic
