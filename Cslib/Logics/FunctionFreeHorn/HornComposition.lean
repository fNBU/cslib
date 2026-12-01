/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Consequence

/-! # The two embeddings of finite propositional Horn programs in propositional Horn programs agree

A finite propositional Horn program over `Atom` reaches propositional Horn programs over
`GroundAtom Atom Const` in two ways: as a program over `Atom` whose atoms are then renamed to
predicates applied to no arguments, or as a function-free Horn program that is then grounded.

## Main statements

- `finEmbedding_trans_mapEmbedding_agrees` : the two composite embeddings agree.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

/-- An atom as the ground atom applying it to no arguments. -/
def nullary {Atom : Type u} (Const : Type w) (a : Atom) : GroundAtom Atom Const :=
  ⟨a, []⟩

theorem nullary_injective {Atom : Type u} (Const : Type w) :
    Function.Injective (nullary (Atom := Atom) Const) := by
  intro a b h
  exact congrArg GroundAtom.pred h

set_option linter.flexible false in
/-- Finite Horn → Horn, then renaming atoms to nullary ground atoms, agrees with
finite Horn → function-free Horn → Horn by grounding. -/
theorem finEmbedding_trans_mapEmbedding_agrees (Atom : Type u) (Var : Type v) (Const : Type w)
    [DecidableEq Atom] [DecidableEq Var] [DecidableEq Const] [Nonempty Const] :
    ((Horn.finEmbedding Atom).trans
      (Horn.mapEmbedding (nullary Const) (nullary_injective Const))).Agrees
      ((ofFinHorn Atom Var Const).trans (toHorn Atom Var Const)) := by
  have key : ∀ P : Horn.FinProgram Atom,
      Horn.Program.map (nullary Const) P.toProgram =
        (ofFinProgram Var Const P).groundAll (∅ : Finset (GroundAtom Atom Const)) := by
    intro P
    cases P with
    | mk cl =>
    suffices h : ∀ c,
        c ∈ (Horn.Program.map (nullary Const) (Horn.FinProgram.mk cl).toProgram).clauses ↔
        c ∈ ((ofFinProgram Var Const (Horn.FinProgram.mk cl)).groundAll
          (∅ : Finset (GroundAtom Atom Const))).clauses by
      have := Set.ext h
      cases hl : Horn.Program.map (nullary Const) (Horn.FinProgram.mk cl).toProgram
      cases hr : (ofFinProgram Var Const (Horn.FinProgram.mk cl)).groundAll
          (∅ : Finset (GroundAtom Atom Const))
      rw [hl, hr] at this
      simp only at this
      rw [this]
    intro c
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine Or.inr ⟨⟨⟨d.head, []⟩, d.body.image fun a => ⟨a, []⟩⟩,
        Finset.mem_image.2 ⟨d, hd, rfl⟩, fun _ => Classical.arbitrary Const, ?_, ?_⟩
      · simp [Finset.image_image, FunctionFreeHorn.Atom.subst, Function.comp_def]
        rfl
      · simp [FunctionFreeHorn.Atom.subst, nullary]
    · rintro (⟨_, h⟩ | ⟨r, hr, σ, hb, hh⟩)
      · exact absurd h (Finset.notMem_empty _)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hr
        refine ⟨d, hd, ?_⟩
        cases c
        simp_all [FunctionFreeHorn.Atom.subst, Finset.image_image, Function.comp_def]
        exact ⟨rfl, rfl⟩
  refine ⟨fun T q => ?_, fun T q => Iff.rfl⟩
  exact (by simp only [EntailmentSystem.ConservativeTranslation.trans, Function.comp,
      Horn.finEmbedding,
    Horn.mapEmbedding, ofFinHorn, toHorn, ofFinProgram]; rw [key T]; rfl)

end Cslib.Logic.FunctionFreeHorn
