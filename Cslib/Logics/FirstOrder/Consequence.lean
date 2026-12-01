/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Mathlib.ModelTheory.Satisfiability

/-! # First-order logic as a consequence system

Theories are sets of sentences of a first-order language, queries are sentences, and entailment
is truth in every model of the theory (`FirstOrder.Language.Theory.ModelsBoundedFormula`).
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder

universe u v

/-- First-order logic over the language `L`: a theory entails a sentence if the sentence is true
in every model of the theory. -/
def firstOrderConsequenceSystem (L : Language.{u, v}) : ConsequenceSystem where
  Theory := L.Theory
  Query := L.Sentence
  Entails T φ := T ⊨ᵇ φ

end Cslib.Logic
