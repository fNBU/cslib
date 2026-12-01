/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Coalgebra
public import Cslib.Logics.FunctionFreeHorn.LeastModel
public import Cslib.Logics.Propositional.Horn.Consequence

/-! # Function-free Horn programs as a consequence system

A theory is a program with a finite set of input facts. It entails a ground atom if the atom
belongs to every model of the program that contains the input facts.

## Main definitions

- `entailmentSystem` : function-free Horn programs with input facts.
- `toHorn` : the embedding into propositional Horn programs over ground atoms, by grounding.
- `ofFinHorn` : the embedding of finite propositional Horn programs, reading each atom as a
  predicate applied to no arguments.

## Main statements

- `entails_iff_derives` : entailment is derivability.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w}

/-- Function-free Horn programs with input facts: `(P, X)` entails a ground atom if the atom
belongs to every model of `P` containing `X`. -/
def entailmentSystem (Pred : Type u) (Var : Type v) (Const : Type w) : EntailmentSystem where
  Theory := Program Pred Var Const × Finset (GroundAtom Pred Const)
  Query := GroundAtom Pred Const
  Entails T g := ∀ M ∈ T.1.models, ↑T.2 ⊆ M → g ∈ M

/-- Entailment is derivability. -/
theorem entails_iff_derives (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const))
    (g : GroundAtom Pred Const) :
    (entailmentSystem Pred Var Const).Entails (P, X) g ↔ P.Derives X g := by
  refine ⟨fun h => h _ (P.setOf_derives_mem_models X) fun g hg => Program.Derives.fact hg,
    fun h M hM hXM => P.derives_mem_of_mem_models hM hXM h⟩

/-- Grounding embeds function-free Horn programs in propositional Horn programs over ground
atoms. -/
def toHorn (Pred : Type u) (Var : Type v) (Const : Type w) [DecidableEq Pred]
    [DecidableEq Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (Horn.entailmentSystem (GroundAtom Pred Const)) where
  onTheory T := T.1.groundAll T.2
  onQuery := id
  entails_iff T g := by
    obtain ⟨P, X⟩ := T
    exact (Horn.entails_iff_derives (P.groundAll X) g).trans
      ((P.groundAll_derives_iff X g).trans (entails_iff_derives P X g).symm)

/-- A finite propositional Horn program as a function-free Horn program: each atom is a predicate
applied to no arguments. -/
def ofFinProgram {Atom : Type u} (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] (P : Horn.FinProgram Atom) : Program Atom Var Const where
  rules := P.clauses.image fun c => ⟨⟨c.head, []⟩, c.body.image fun a => ⟨a, []⟩⟩

/-- Finite propositional Horn programs embed in function-free Horn programs. `Const` must be
nonempty: with variables and no constants there are no substitutions, so no rule has an
instance. -/
def ofFinHorn (Atom : Type u) (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] [Nonempty Const] :
    (Horn.finEntailmentSystem Atom).ConservativeTranslation (entailmentSystem Atom Var Const) where
  onTheory P := (ofFinProgram Var Const P, ∅)
  onQuery a := ⟨a, []⟩
  entails_iff P a := by
    change (∀ M ∈ (ofFinProgram Var Const P).models, ↑(∅ : Finset (GroundAtom Atom Const)) ⊆ M →
      (⟨a, []⟩ : GroundAtom Atom Const) ∈ M) ↔ ∀ I ∈ P.toProgram.models, a ∈ I
    constructor
    · intro h I hI
      have := h {g | g.args = [] ∧ g.pred ∈ I} ?_ (by simp)
      · exact this.2
      · intro r hr σ hbody
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
        refine ⟨rfl, hI c hc fun b hb => ?_⟩
        exact (hbody ⟨b, []⟩ (Finset.mem_image_of_mem _ hb)).2
    · intro h M hM _
      have hI : {a | (⟨a, []⟩ : GroundAtom Atom Const) ∈ M} ∈ P.toProgram.models := by
        intro c hc hbody
        obtain ⟨σ⟩ := (inferInstance : Nonempty Const)
        exact hM _ (Finset.mem_image_of_mem _ hc) (fun _ => σ) fun b hb => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
          exact hbody hx
      exact h _ hI

end Cslib.Logic.FunctionFreeHorn
