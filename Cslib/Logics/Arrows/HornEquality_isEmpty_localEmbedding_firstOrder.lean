/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HornEquality.isEmpty_localEmbedding_firstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- No local embedding goes from first-order logic to Horn clauses with equality: sentences and queries of first-order logic have the same sort, while those of Horn clauses with equality (rules and atoms) have different sorts, so no translation sends both to the right sort. -/
theorem HornEquality.isEmpty_localEmbedding_firstOrder (L : Language.{u, u}) (Var : Type u) :
    IsEmpty (LocalEmbedding (FirstOrderLogic.syntacticLogic L Var) (HornEquality.syntacticLogic L Var)) := by
  refine ⟨fun e => ?_⟩
  have h : (HornEquality.PhraseSort.rule) = HornEquality.PhraseSort.atom :=
    e.onSort_sentence.symm.trans e.onSort_query
  cases h

end Cslib.Logic
