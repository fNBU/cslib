/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Mathlib.Order.Closure
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Bounded

/-! # Propositional definite Horn programs and closure operators

A definite Horn clause `b₁ ∧ … ∧ bₙ → h` is a finite body and a head atom. An interpretation is the
set of atoms that are true. A program is a set of clauses.

## Main definitions

- `DefiniteClause` : a finite body and a head.
- `Program` : a set of definite clauses.
- `Program.models` : the interpretations satisfying every clause of a program.
- `Program.closure` : the closure operator whose closed sets are the models of a program.
- `Program.Derives` : forward-chaining derivability from a set of hypotheses.
- `theoryOf` : all clauses true in every member of a family of interpretations.

## Main statements

- `Program.sInter_mem_models` : models of a program are closed under arbitrary intersection.
- `Program.closure_eq_setOf_derives` : the closure of `X` is the set of atoms derivable from `X`;
  for `X = ∅` this is the least model.
- `exists_program_iff` : over a finite set of atoms, a family of interpretations is the model set
  of some program iff it is closed under arbitrary intersection (McKinsey 1943; Horn 1951).
- `exists_program_closure_eq` : over a finite set of atoms, every closure operator on
  `Set Atom` is the closure operator of some program.
-/

@[expose] public section

namespace Cslib.Logic.Horn

variable {Atom : Type*}

/-- A definite Horn clause `b₁ ∧ … ∧ bₙ → head`. -/
structure DefiniteClause (Atom : Type*) where
  /-- The atoms of the premise. -/
  body : Finset Atom
  /-- The conclusion. -/
  head : Atom
deriving DecidableEq

/-- Clause `c` is true in interpretation `I`. -/
def DefiniteClause.Holds (c : DefiniteClause Atom) (I : Set Atom) : Prop :=
  (↑c.body : Set Atom) ⊆ I → c.head ∈ I

/-- A propositional definite Horn program. -/
structure Program (Atom : Type*) where
  /-- The clauses of the program. -/
  clauses : Set (DefiniteClause Atom)

namespace Program

/-- The interpretations in which every clause of `P` is true. -/
def models (P : Program Atom) : Set (Set Atom) :=
  {I | ∀ c ∈ P.clauses, c.Holds I}

theorem sInter_mem_models (P : Program Atom) {F : Set (Set Atom)} (hF : F ⊆ P.models) :
    ⋂₀ F ∈ P.models := by
  intro c hc hbody
  refine Set.mem_sInter.2 fun I hI => hF hI c hc ?_
  exact hbody.trans (Set.sInter_subset_of_mem hI)

/-- The closure operator of `P`: `P.closure X` is the least model of `P` containing `X`. -/
def closure (P : Program Atom) : ClosureOperator (Set Atom) :=
  ClosureOperator.ofCompletePred (· ∈ P.models) fun _ hs => P.sInter_mem_models hs

theorem isClosed_closure_iff (P : Program Atom) {I : Set Atom} :
    P.closure.IsClosed I ↔ I ∈ P.models :=
  Iff.rfl

/-- Forward-chaining derivability from hypotheses `X`. -/
inductive Derives (P : Program Atom) (X : Set Atom) : Atom → Prop
  | hyp {a : Atom} : a ∈ X → Derives P X a
  | rule {c : DefiniteClause Atom} : c ∈ P.clauses → (∀ b ∈ c.body, Derives P X b) →
      Derives P X c.head

theorem setOf_derives_mem_models (P : Program Atom) (X : Set Atom) :
    {a | P.Derives X a} ∈ P.models :=
  fun _ hc hbody => Derives.rule hc fun _ hb => hbody hb

theorem derives_subset_of_mem_models (P : Program Atom) {X I : Set Atom}
    (hI : I ∈ P.models) (hXI : X ⊆ I) {a : Atom} (h : P.Derives X a) : a ∈ I := by
  induction h with
  | hyp ha => exact hXI ha
  | rule hc _ ih => exact hI _ hc fun b hb => ih b hb

/-- Operational (derivability) and model-theoretic (least model) semantics coincide. -/
theorem closure_eq_setOf_derives (P : Program Atom) (X : Set Atom) :
    P.closure X = {a | P.Derives X a} := by
  apply le_antisymm
  · exact ClosureOperator.closure_min (fun _ ha => Derives.hyp ha)
      ((P.isClosed_closure_iff).2 (P.setOf_derives_mem_models X))
  · intro a ha
    exact P.derives_subset_of_mem_models
      ((P.isClosed_closure_iff).1 (P.closure.isClosed_closure X)) (P.closure.le_closure X) ha

end Program

/-- All definite clauses true in every member of `F`. -/
def theoryOf (F : Set (Set Atom)) : Program Atom :=
  ⟨{c | ∀ I ∈ F, c.Holds I}⟩

theorem subset_models_theoryOf (F : Set (Set Atom)) : F ⊆ (theoryOf F).models :=
  fun _ hI _ hc => hc _ hI

/-- Over finitely many atoms, an intersection-closed family is the model set of its theory. -/
theorem models_theoryOf [Finite Atom] {F : Set (Set Atom)} (hF : ∀ G ⊆ F, ⋂₀ G ∈ F) :
    (theoryOf F).models = F := by
  refine le_antisymm (fun I hI => ?_) (subset_models_theoryOf F)
  set C := ⋂₀ {J | J ∈ F ∧ I ⊆ J} with hCdef
  have hCF : C ∈ F := hF _ fun _ hJ => hJ.1
  have hIC : I ⊆ C := Set.subset_sInter fun _ hJ => hJ.2
  have hCI : C ⊆ I := by
    intro a ha
    let c : DefiniteClause Atom := ⟨(Set.toFinite I).toFinset, a⟩
    have hc : c ∈ (theoryOf F).clauses := by
      intro J hJ hbody
      have hIJ : I ⊆ J := by simpa [c] using hbody
      exact Set.mem_sInter.1 ha J ⟨hJ, hIJ⟩
    exact hI c hc (by simp [c])
  exact (Set.Subset.antisymm hCI hIC) ▸ hCF

/-- **Horn-definability (McKinsey 1943; Horn 1951)**, propositional, finitely many atoms:
a family of interpretations is the model set of a definite Horn program iff it is closed under
arbitrary intersection. -/
theorem exists_program_iff [Finite Atom] (F : Set (Set Atom)) :
    (∃ P : Program Atom, P.models = F) ↔ ∀ G ⊆ F, ⋂₀ G ∈ F := by
  constructor
  · rintro ⟨P, rfl⟩ G hG
    exact P.sInter_mem_models hG
  · exact fun hF => ⟨theoryOf F, models_theoryOf hF⟩

/-- Over finitely many atoms, every closure operator on `Set Atom` is the closure operator of a
definite Horn program. -/
theorem exists_program_closure_eq [Finite Atom] (c : ClosureOperator (Set Atom)) :
    ∃ P : Program Atom, P.closure = c := by
  let F : Set (Set Atom) := {I | c.IsClosed I}
  have hF : ∀ G ⊆ F, ⋂₀ G ∈ F := fun G hG => ClosureOperator.sInf_isClosed hG
  refine ⟨theoryOf F, ClosureOperator.ext_isClosed _ _ fun I => ?_⟩
  rw [Program.isClosed_closure_iff, models_theoryOf hF]
  rfl

end Cslib.Logic.Horn
