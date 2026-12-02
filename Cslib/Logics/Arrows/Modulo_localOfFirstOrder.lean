/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Modulo.localOfFirstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace Modulo

open FirstOrderLogic

/-- Every constructor is translated to itself, a function or relation symbol of `L` to the same symbol in the right summand. -/
def localOfFirstOrderConstructor (L : Language.{u, u}) (Var : Type u) :
    Constructor L Var → Constructor (Language.empty.sum L) Var
  | .var x => .var x
  | .func f => .func (Sum.inr f)
  | .rel R => .rel (Sum.inr R)
  | .equal => .equal
  | .falsum => .falsum
  | .imp => .imp
  | .all x => .all x
  | .axiom => .axiom

/-- The translation of syntax that renames each constructor. -/
def localOfFirstOrderTranslation (L : Language.{u, u}) (Var : Type u) :
    Translation (FirstOrderLogic.signature L Var) (FirstOrderLogic.signature (Language.empty.sum L) Var) where
  onSort s := s
  template c := by
    let S := FirstOrderLogic.signature (Language.empty.sum L) Var
    cases c with
    | var x => exact Phrase.con (S := S) (Constructor.var x) fun p => p.elim
    | func f => exact Phrase.con (S := S) (Constructor.func (Sum.inr f)) fun i => .hole ⟨i, rfl⟩
    | rel R => exact Phrase.con (S := S) (Constructor.rel (Sum.inr R)) fun i => .hole ⟨i, rfl⟩
    | equal => exact Phrase.con (S := S) Constructor.equal fun i => .hole ⟨i, rfl⟩
    | falsum => exact Phrase.con (S := S) Constructor.falsum fun p => p.elim
    | imp => exact Phrase.con (S := S) Constructor.imp fun i => .hole ⟨i, rfl⟩
    | all x => exact Phrase.con (S := S) (Constructor.all x) fun i => .hole ⟨i, rfl⟩
    | «axiom» => exact Phrase.con (S := S) Constructor.axiom fun i => .hole ⟨i, rfl⟩

/-- Evaluating the translation of a phrase in the structure on the sum with the empty language is evaluating the phrase. -/
theorem denote_localOfFirstOrderTranslation (L : Language.{u, u}) (Var : Type u) (M : Type u) [Language.empty.Structure M]
    [L.Structure M] {s : PhraseSort} (φ : Closed (FirstOrderLogic.signature L Var) s) :
    letI : (Language.empty.sum L).Structure M := Language.sumStructure Language.empty L M
    denote (Var := Var) M ((localOfFirstOrderTranslation L Var).apply φ) = denote (Var := Var) M φ := by
  exact (localOfFirstOrderTranslation L Var).fold_apply (X := Denotation Var M) (Y := Denotation Var M)
    _ _ (fun _ x => x) (fun c args => by cases c <;> rfl) φ

end Modulo

/-- Every constructor is translated to itself; no symbol is fixed. -/
def Modulo.localOfFirstOrder (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (Modulo.syntacticLogic Language.empty L (fun _ _ => True) Var) where
  translation := Modulo.localOfFirstOrderTranslation L Var
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    have key : ∀ (M : Type u) [Language.empty.Structure M] [L.Structure M] {s : FirstOrderLogic.PhraseSort}
        (φ : Closed (FirstOrderLogic.signature L Var) s),
        letI : (Language.empty.sum L).Structure M := Language.sumStructure Language.empty L M
        FirstOrderLogic.denote (Var := Var) M ((Modulo.localOfFirstOrderTranslation L Var).apply φ) =
          FirstOrderLogic.denote (Var := Var) M φ :=
      fun M _ _ _ φ => Modulo.denote_localOfFirstOrderTranslation L Var M φ
    constructor
    · intro h M _ _ hT v
      let : Language.empty.Structure M := Language.emptyStructure
      exact (Iff.of_eq (congrFun (key M q) v)).1 (h M trivial (fun ψ hψ w => by
        obtain ⟨φ, hφ, rfl⟩ := hψ
        exact (Iff.of_eq (congrFun (key M φ) w)).2 (hT φ hφ w)) v)
    · intro h M _ _ _ _ hT v
      exact (Iff.of_eq (congrFun (key M q) v)).2 (h M (fun φ hφ w =>
        (Iff.of_eq (congrFun (key M φ) w)).1 (hT _ ⟨φ, hφ, rfl⟩ w)) v)

end Cslib.Logic
