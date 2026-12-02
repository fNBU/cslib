/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Consequence

/-! # The two embeddings of finite propositional Horn programs in propositional Horn programs agree

A finite propositional Horn program over `Atom` reaches propositional Horn programs over `GroundAtom Atom Const` in two ways: as a program over `Atom` whose atoms are then renamed to predicates applied to no arguments, or as a function-free Horn program that is then grounded.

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
/-- Finite Horn → Horn, then renaming atoms to nullary ground atoms, agrees with finite Horn → function-free Horn → Horn by grounding. -/
theorem finEmbedding_trans_mapEmbedding_agrees (Atom : Type u) (Var : Type v) (Const : Type w)
    [DecidableEq Atom] [DecidableEq Var] [DecidableEq Const] :
    ((Horn.finEmbedding Atom).trans
      (Horn.mapEmbedding (nullary Const) (nullary_injective Const))).Agrees
      ((ofFinHorn Atom Var Const).trans (toHorn (fun _ : Atom => 0) Var Const)) := by
  have key : ∀ P : Horn.FinProgram Atom,
      Horn.Program.map (nullary Const) P.toProgram =
        (ofFinProgram Var Const P).matchGroundAll (∅ : Finset (GroundAtom Atom Const)) := by
    intro P
    cases P with
    | mk cl =>
    suffices h : ∀ c,
        c ∈ (Horn.Program.map (nullary Const) (Horn.FinProgram.mk cl).toProgram).clauses ↔
        c ∈ ((ofFinProgram Var Const (Horn.FinProgram.mk cl)).matchGroundAll
          (∅ : Finset (GroundAtom Atom Const))).clauses by
      have := Set.ext h
      cases hl : Horn.Program.map (nullary Const) (Horn.FinProgram.mk cl).toProgram
      cases hr : (ofFinProgram Var Const (Horn.FinProgram.mk cl)).matchGroundAll
          (∅ : Finset (GroundAtom Atom Const))
      rw [hl, hr] at this
      simp only at this
      rw [this]
    intro c
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine Or.inr ⟨⟨⟨d.head, []⟩, d.body.image fun a => ⟨a, []⟩⟩,
        Finset.mem_image.2 ⟨d, hd, rfl⟩, fun _ => none, ?_, ?_, ?_⟩
      · simp [FunctionFreeHorn.Atom.Matches, nullary]
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨⟨a, []⟩, by simpa [Horn.Program.map] using ⟨a, ha, rfl⟩,
          by simp [FunctionFreeHorn.Atom.Matches]⟩
      · intro g hg
        obtain ⟨a, ha, rfl⟩ := by simpa [Horn.Program.map] using hg
        exact ⟨⟨a, []⟩, Finset.mem_image.2 ⟨a, ha, rfl⟩,
          by simp [FunctionFreeHorn.Atom.Matches, nullary]⟩
    · rintro (⟨_, h⟩ | ⟨r, hr, σ, hh, hb, hb'⟩)
      · exact absurd h (Finset.notMem_empty _)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hr
        refine ⟨d, hd, ?_⟩
        have m : ∀ (a : Atom) (g : GroundAtom Atom Const),
            FunctionFreeHorn.Atom.Matches σ (⟨a, []⟩ : FunctionFreeHorn.Atom Atom Var Const) g →
              g = nullary Const a := by
          rintro a ⟨p, as⟩ ⟨h1, h2⟩
          cases h2
          simp_all [nullary]
        obtain ⟨cb, ch⟩ := c
        have h1 : ch = nullary Const d.head := m _ _ hh
        subst h1
        have h2 : cb = d.body.image (nullary Const) := by
          ext g
          constructor
          · intro hg
            obtain ⟨b, hb2, hm⟩ := hb' g hg
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb2
            exact Finset.mem_image.2 ⟨a, ha, (m _ _ hm).symm⟩
          · intro hg
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
            obtain ⟨g', hg', hm⟩ := hb ⟨a, []⟩ (Finset.mem_image.2 ⟨a, ha, rfl⟩)
            rwa [m _ _ hm] at hg'
        subst h2
        rfl
  refine ⟨fun T q => ?_, fun T q => Iff.rfl⟩
  exact (by simp only [EntailmentSystem.ConservativeTranslation.trans, Function.comp,
      Horn.finEmbedding,
    Horn.mapEmbedding, ofFinHorn, toHorn, ofFinProgram]; rw [key T]; rfl)

end Cslib.Logic.FunctionFreeHorn
