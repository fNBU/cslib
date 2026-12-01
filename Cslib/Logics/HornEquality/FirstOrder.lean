/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder
public import Cslib.Logics.HornEquality.Basic

/-! # Horn clauses with equality embed in first-order logic with equality

A rule becomes the universal closure of `body₁ ⊓ … ⊓ bodyₙ ⟹ head`, and a query atom becomes its
universal closure.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {Var : Type w}

/-- A rule as the universal closure of `body → head`. -/
noncomputable def Rule.toSentence [DecidableEq Var] (r : Rule L Var) : L.Sentence :=
  FunctionFreeHorn.forallClosure
    (((r.body.map Atom.toFormula).foldr (· ⊓ ·) ⊤).imp r.head.toFormula)

private theorem realize_foldr_inf {M : Type*} [L.Structure M] (v : Var → M)
    (l : List (Atom L Var)) :
    ((l.map Atom.toFormula).foldr (· ⊓ ·) ⊤ : L.Formula Var).Realize v ↔ ∀ b ∈ l, b.Holds M v := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons, Formula.realize_inf, ih, List.mem_cons,
      forall_eq_or_imp]
    rfl

private theorem realize_rule_toSentence [DecidableEq Var] {M : Type*} [L.Structure M] [Nonempty M]
    (r : Rule L Var) : M ⊨ r.toSentence ↔ r.Holds M := by
  rw [Rule.toSentence, FunctionFreeHorn.realize_forallClosure]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, realize_foldr_inf]
  rfl

/-- Horn clauses with equality over `L` embed in first-order logic over `L`. -/
noncomputable def toFirstOrder (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] :
    (entailmentSystem L Var).ConservativeTranslation (firstOrderEntailmentSystem L) where
  onTheory T := Rule.toSentence '' T
  onQuery a := FunctionFreeHorn.forallClosure a.toFormula
  entails_iff T a := by
    change (Rule.toSentence '' T) ⊨ᵇ FunctionFreeHorn.forallClosure a.toFormula ↔ _
    rw [Theory.models_sentence_iff]
    constructor
    · intro h M _ _ hT v
      have hM : M ⊨ (Rule.toSentence '' T : L.Theory) :=
        ⟨fun φ hφ => by
          obtain ⟨r, hr, rfl⟩ := hφ
          exact (realize_rule_toSentence r).2 (hT r hr)⟩
      have := h (Theory.ModelType.of _ M)
      exact (FunctionFreeHorn.realize_forallClosure _).1 this v
    · intro h M
      refine (FunctionFreeHorn.realize_forallClosure _).2 (h M ?_)
      intro r hr
      exact (realize_rule_toSentence r).1
        (Theory.realize_sentence_of_mem _ (Set.mem_image_of_mem _ hr))

end Cslib.Logic.HornEquality
