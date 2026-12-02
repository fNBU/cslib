/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # ConstrainedHorn.isEmpty_localEmbedding_modulo -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from first-order logic modulo the structures isomorphic to `D` to constrained Horn clauses over `D`: constrained Horn queries are atoms, and an atom has no template for implication. Add the weakest hypotheses the proof needs. -/
theorem ConstrainedHorn.isEmpty_localEmbedding_modulo (L : Language.{u, u}) (D : Type u) [L.Structure D] [Nonempty D]
    (Pred Var : Type u) (arity : Pred → ℕ) :
    IsEmpty (LocalEmbedding
      (Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) (fun M _ => Nonempty (M ≃[L] D)) Var)
      (ConstrainedHorn.syntacticLogic L D Pred Var arity)) := by
  sorry

end Cslib.Logic
