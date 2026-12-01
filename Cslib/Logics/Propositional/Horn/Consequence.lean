/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.EntailmentSystem
public import Cslib.Logics.Propositional.Horn.NaiveEvaluation

/-! # Propositional definite Horn programs as consequence systems

A program entails an atom if the atom belongs to every model of the program.

## Main definitions

- `entailmentSystem` : programs with any set of clauses.
- `finEntailmentSystem` : programs with finitely many clauses.
- `finEmbedding` : the embedding of finite programs into all programs.
- `Program.map`, `mapEmbedding` : renaming atoms along an injective function is an embedding.

## Main statements

- `entails_iff_derives` : entailment is derivability from no hypotheses.
-/

@[expose] public section

namespace Cslib.Logic.Horn

universe u v

/-- Propositional definite Horn programs over `Atom`: a program entails an atom if the atom belongs to every model of the program. -/
def entailmentSystem (Atom : Type u) : EntailmentSystem where
  Theory := Program Atom
  Query := Atom
  Entails P a := ∀ I ∈ P.models, a ∈ I

/-- Entailment is derivability from no hypotheses. -/
theorem entails_iff_derives {Atom : Type u} (P : Program Atom) (a : Atom) :
    (entailmentSystem Atom).Entails P a ↔ P.Derives ∅ a := by
  constructor
  · intro h
    exact h _ (P.setOf_derives_mem_models ∅)
  · intro h I hI
    exact P.derives_subset_of_mem_models hI (Set.empty_subset _) h

/-- Finite propositional definite Horn programs over `Atom`, with entailment as in `entailmentSystem`. -/
def finEntailmentSystem (Atom : Type u) : EntailmentSystem where
  Theory := FinProgram Atom
  Query := Atom
  Entails P a := ∀ I ∈ P.toProgram.models, a ∈ I

/-- Finite programs embed in all programs. -/
def finEmbedding (Atom : Type u) :
    (finEntailmentSystem Atom).ConservativeTranslation (entailmentSystem Atom) where
  onTheory := FinProgram.toProgram
  onQuery := id
  entails_iff _ _ := Iff.rfl

/-- Rename the atoms of a program along `f`. -/
def Program.map {Atom Atom' : Type*} [DecidableEq Atom'] (f : Atom → Atom') (P : Program Atom) :
    Program Atom' where
  clauses := (fun c => ⟨c.body.image f, f c.head⟩) '' P.clauses

/-- Renaming atoms along an injective function embeds programs over `Atom` in programs over `Atom'`. -/
def mapEmbedding {Atom : Type u} {Atom' : Type v} [DecidableEq Atom'] (f : Atom → Atom')
    (hf : Function.Injective f) :
    (entailmentSystem Atom).ConservativeTranslation (entailmentSystem Atom') where
  onTheory := Program.map f
  onQuery := f
  entails_iff P a := by
    constructor
    · intro h I hI
      have hJ : f '' I ∈ (Program.map f P).models := by
        rintro _ ⟨c, hc, rfl⟩ hsub
        refine ⟨c.head, hI c hc fun x hx => ?_, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hsub (by simpa using Finset.mem_image_of_mem f hx)
        exact hf hyx ▸ hy
      obtain ⟨y, hy, hya⟩ := h _ hJ
      exact hf hya ▸ hy
    · intro h J hJ
      exact h (f ⁻¹' J) fun c hc hsub =>
        hJ _ ⟨c, hc, rfl⟩ (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          exact hsub hy)

end Cslib.Logic.Horn
