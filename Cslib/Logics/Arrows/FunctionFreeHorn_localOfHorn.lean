/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FunctionFreeHorn.localOfHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- An atom becomes a predicate applied to no terms; a clause becomes a rule. -/
noncomputable def FunctionFreeHorn.localOfHorn (Atom Var Const : Type u) [DecidableEq Atom] :
    LocalEmbedding (Horn.finSyntacticLogic Atom)
      (FunctionFreeHorn.syntacticLogic Atom Var Const fun _ => 0) :=
  sorry

end Cslib.Logic
