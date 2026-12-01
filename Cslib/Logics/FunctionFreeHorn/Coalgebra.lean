/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Basic
public import Cslib.Logics.Propositional.Horn.Coalgebra

/-! # Function-free Horn programs as coalgebras, by grounding

A function-free Horn program `P` with input facts `X` determines a propositional definite Horn
program on ground atoms, `P.groundAll X`: one clause `⊤ → g` per fact `g ∈ X`, and one clause per
rule instance under every substitution `Var → Const`. Its coalgebra of `hornFunctor`, on carrier
`GroundAtom Pred Const`, has derivability equal to `P.Derives X`. No safety condition is needed:
the substitutions range over all of `Const`, not over an active domain.

## Main definitions

- `Program.groundAll` : the propositional program of all fact clauses and rule instances.

## Main statements

- `Program.groundAll_derives_iff` : propositional derivability in `P.groundAll X` from no
  hypotheses is `P.Derives X`.
- `Program.derivable_toCoalgebra_groundAll_iff` : derivability in the coalgebra of
  `P.groundAll X` is `P.Derives X`.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open Cslib.Logic.Horn (DefiniteClause Derivable)

variable {Pred Var Const : Type*} [DecidableEq Pred] [DecidableEq Const]

namespace Program

/-- The propositional program on ground atoms: a fact clause for each `g ∈ X` and the instance of
each rule under each substitution. -/
def groundAll (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    Horn.Program (GroundAtom Pred Const) where
  clauses := {c | (c.body = ∅ ∧ c.head ∈ X) ∨
    ∃ r ∈ P.rules, ∃ σ : Var → Const,
      c.body = r.body.image (Atom.subst σ) ∧ c.head = r.head.subst σ}

/-- Propositional derivability in `P.groundAll X` from no hypotheses is `P.Derives X`. -/
theorem groundAll_derives_iff (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const))
    (g : GroundAtom Pred Const) : (P.groundAll X).Derives ∅ g ↔ P.Derives X g := by
  constructor
  · intro h
    induction h with
    | hyp hg => exact absurd hg (Set.notMem_empty _)
    | @rule c hc _ ih =>
      rcases hc with ⟨_, hX⟩ | ⟨r, hr, σ, hbody, hhead⟩
      · exact .fact hX
      · rw [hhead]
        refine .rule hr σ fun b hb => ih _ ?_
        rw [hbody]
        exact Finset.mem_image_of_mem _ hb
  · intro h
    induction h with
    | fact hg => exact .rule (c := ⟨∅, _⟩) (Or.inl ⟨rfl, hg⟩) fun _ hb => absurd hb (by simp)
    | @rule r hr σ _ ih =>
      refine .rule (c := ⟨r.body.image (Atom.subst σ), r.head.subst σ⟩)
        (Or.inr ⟨r, hr, σ, rfl, rfl⟩) fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact ih a ha

/-- Derivability in the coalgebra of `P.groundAll X` is `P.Derives X`. -/
theorem derivable_toCoalgebra_groundAll_iff (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    Derivable (P.groundAll X).toCoalgebra g ↔ P.Derives X g :=
  ((P.groundAll X).derivable_toCoalgebra_iff g).trans (P.groundAll_derives_iff X g)

end Program

end Cslib.Logic.FunctionFreeHorn
