/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Modulo.localOfConstrainedHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- A clause becomes the implication from its constraint and body to its head. -/
noncomputable def Modulo.localOfConstrainedHorn (L : Language.{u, u}) (D : Type u) [L.Structure D] [Nonempty D]
    (Pred Var : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (ConstrainedHorn.syntacticLogic L D Pred Var arity)
      (Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) (fun M _ => Nonempty (M ≃[L] D)) Var) :=
  sorry

end Cslib.Logic
