/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Equational.isEmpty_localEmbedding_hornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from Horn clauses with equality to equational theories: a rule with a body is conditional, and an equational theory has no template for a condition. Add the weakest hypotheses the proof needs (relation symbols, variables, closed terms). -/
theorem Equational.isEmpty_localEmbedding_hornEquality (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic L Var) (Equational.syntacticLogic L Var)) := by
  sorry

end Cslib.Logic
