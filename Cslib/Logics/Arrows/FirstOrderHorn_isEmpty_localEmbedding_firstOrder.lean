/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.Arrows.HornEquality_isEmpty_localEmbedding_firstOrder
public import Cslib.Logics.Arrows.HornEquality_localOfFirstOrderHorn

/-! # FirstOrderHorn.isEmpty_localEmbedding_firstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from first-order logic to Horn programs with function symbols: composed with the local embedding of Horn programs in Horn clauses with equality it would give one into Horn clauses with equality, which `HornEquality.isEmpty_localEmbedding_firstOrder` excludes. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_firstOrder (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (FirstOrderHorn.syntacticLogic L Var)) :=
  ⟨fun e => (HornEquality.isEmpty_localEmbedding_firstOrder L Var).false
    (e.trans (HornEquality.localOfFirstOrderHorn L Var))⟩

end Cslib.Logic
