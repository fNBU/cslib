/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Computability.Automata.Coalgebra
public import Cslib.Logics.Propositional.Horn.Coalgebra

/-! # From automaton coalgebras to Horn coalgebras

The natural transformation `nonemptiness α : automatonFunctor α ⟶ hornFunctor` sends
`(o, δ)` to the bodies `{∅ | o} ∪ {{δ a} | a : α}`. As a program over the states of an automaton
it has the clauses `x.` for accepting `x` and `x :- δ x a` for every letter `a`. Applied to an
automaton coalgebra through `Coalgebra.functorOfNatTrans`, a state is derivable iff it accepts
some word.

## Main definitions

- `nonemptiness α` : the natural transformation.

## Main statements

- `derivable_nonemptiness_iff` : `x` is derivable in the image coalgebra iff
  `(behaviour A x).Nonempty`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Endofunctor Cslib.Automata.Coalgebra

namespace Cslib.Logic.Horn

universe u

variable (α : Type u)

/-- `(o, δ) ↦ {∅ | o} ∪ {{δ a} | a : α}`. -/
noncomputable def nonemptiness : automatonFunctor α ⟶ hornFunctor where
  app X := TypeCat.ofHom fun p =>
    {B : Finset X | (B = ∅ ∧ p.1.down) ∨ ∃ a, B = {p.2 a}}
  naturality X Y f := by
    classical
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    change {B : Finset Y | (B = ∅ ∧ p.1.down) ∨ ∃ a, B = {f (p.2 a)}} =
      Finset.image f '' {B : Finset X | (B = ∅ ∧ p.1.down) ∨ ∃ a, B = {p.2 a}}
    ext B
    constructor
    · rintro (⟨rfl, ho⟩ | ⟨a, rfl⟩)
      · exact ⟨∅, Or.inl ⟨rfl, ho⟩, Finset.image_empty _⟩
      · exact ⟨{p.2 a}, Or.inr ⟨a, rfl⟩, Finset.image_singleton _ _⟩
    · rintro ⟨D, ⟨rfl, ho⟩ | ⟨a, rfl⟩, rfl⟩
      · exact Or.inl ⟨Finset.image_empty _, ho⟩
      · exact Or.inr ⟨a, Finset.image_singleton _ _⟩

variable {α}

/-- A state is derivable in the image coalgebra iff it accepts some word. -/
theorem derivable_nonemptiness_iff (A : Coalgebra (automatonFunctor α))
    (x : ((Coalgebra.functorOfNatTrans (nonemptiness α)).obj A).V) :
    Derivable ((Coalgebra.functorOfNatTrans (nonemptiness α)).obj A) x ↔
      (behaviour A x).Nonempty := by
  constructor
  · intro h
    induction h with
    | intro B hB _ ih =>
      rcases hB with ⟨rfl, ho⟩ | ⟨a, rfl⟩
      · exact ⟨[], ho⟩
      · obtain ⟨w, hw⟩ := ih _ (Finset.mem_singleton_self _)
        exact ⟨a :: w, hw⟩
  · rintro ⟨w, hw⟩
    induction w generalizing x with
    | nil => exact .intro ∅ (Or.inl ⟨rfl, hw⟩) fun _ hb => absurd hb (Finset.notMem_empty _)
    | cons a w ih =>
      refine .intro {(A.str x).2 a} (Or.inr ⟨a, rfl⟩) fun b hb => ?_
      rw [Finset.mem_singleton.1 hb]
      exact ih _ hw

end Cslib.Logic.Horn
