/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Mathlib.ModelTheory.LanguageMap

/-! # First-order logic modulo background structures

The symbols are split in two languages: `L`, whose symbols have a meaning fixed in advance, and
`L'`, whose symbols are free. A class `K` of `L`-structures gives the allowed meanings of `L` (one
structure up to isomorphism for a theory such as integer arithmetic). A theory entails a sentence
if the sentence is true in every nonempty structure for both languages whose `L`-part is in `K`
and in which the theory is true. This is the consequence relation of satisfiability modulo
theories (SMT) solvers.

## Main definitions

- `moduloEntailmentSystem` : first-order logic over `L.sum L'` modulo the class `K`.
- `ofFirstOrder` : first-order logic over `L'` is the case of an empty background language.
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u v u' v'

/-- First-order logic over `L.sum L'` modulo the class `K` of `L`-structures. -/
def moduloEntailmentSystem (L : Language.{u, v}) (L' : Language.{u', v'})
    (K : ∀ (M : Type (max u v u' v')) [L.Structure M], Prop) : EntailmentSystem where
  Theory := (L.sum L').Theory
  Query := (L.sum L').Sentence
  Entails T φ := ∀ (M : Type (max u v u' v')) [L.Structure M] [L'.Structure M] [Nonempty M],
    K M → M ⊨ T → M ⊨ φ

/-- First-order logic over `L'` embeds in first-order logic modulo the empty background language
with no restriction on structures. -/
def ofFirstOrder (L' : Language.{u', v'}) :
    (firstOrderEntailmentSystem L').ConservativeTranslation
      (moduloEntailmentSystem Language.empty L' fun _ _ => True) where
  onTheory := LHom.sumInr.onTheory
  onQuery := LHom.sumInr.onSentence
  entails_iff T φ := by
    constructor
    · intro h N v xs
      let : L'.Structure N.Carrier := N.struc
      have : Nonempty N.Carrier := N.nonempty'
      let : Language.empty.Structure N.Carrier := Language.emptyStructure
      let : (Language.empty.sum L').Structure N.Carrier :=
        Language.sumStructure Language.empty L' N.Carrier
      have hT : N.Carrier ⊨ (T : L'.Theory) := N.is_model
      have hN : N.Carrier ⊨ (LHom.sumInr : L' →ᴸ Language.empty.sum L').onTheory T :=
        (LHom.onTheory_model _ _).2 hT
      have key := (LHom.realize_onSentence N.Carrier
        (LHom.sumInr : L' →ᴸ Language.empty.sum L') φ).1 (h N.Carrier trivial hN)
      rw [Subsingleton.elim xs default, Subsingleton.elim v default]
      exact key
    · intro h N _ _ _ _ hN
      let : (Language.empty.sum L').Structure N := Language.sumStructure Language.empty L' N
      have hT : N ⊨ (T : L'.Theory) := (LHom.onTheory_model _ _).1 hN
      exact (LHom.realize_onSentence N (LHom.sumInr : L' →ᴸ Language.empty.sum L') φ).2
        (h.realize_sentence N)

end Cslib.Logic
