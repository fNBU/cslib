/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.Arrows.Horn_isEmpty_localEmbedding_functionFree_fin

/-! # Horn.isEmpty_localEmbedding_functionFree -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Grounding is not local: with two constants and a variable, the fact `p(x)` entails `p(c)` for both constants, and no single propositional clause does that for two distinct query atoms. Needs a predicate of positive arity. -/
theorem Horn.isEmpty_localEmbedding_functionFree (Pred Var Const Atom : Type u) (arity : Pred → ℕ)
    [DecidableEq Atom]
    (hPred : ∃ p, 0 < arity p) [Nonempty Var] [Nontrivial Const] :
    IsEmpty (LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (Horn.syntacticLogic Atom)) := by
  obtain ⟨p, hp⟩ := hPred
  obtain ⟨a, b, hab⟩ := exists_pair_ne Const
  obtain ⟨x⟩ := ‹Nonempty Var›
  refine ⟨fun e => Horn.NonLocal.false_of_localEmbedding
    (⟨e.translation, e.onSort_sentence, e.onSort_query, fun T hT => ?_, e.entails_iff⟩ :
      LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity) (Horn.finSyntacticLogic Atom))
    p hp x hab⟩
  exact (hT.1.image _)

end Cslib.Logic
