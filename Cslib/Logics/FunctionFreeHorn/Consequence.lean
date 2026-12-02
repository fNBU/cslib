/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Coalgebra
public import Cslib.Logics.FunctionFreeHorn.Match
public import Cslib.Logics.Propositional.Horn.Consequence

/-! # Function-free Horn programs as an entailment system

Each predicate has a fixed arity, given by `arity : Pred → ℕ`. A theory is a safe program together with a finite set of input facts whose predicates do not occur in rule heads (the input, or extensional, predicates); every atom of the program and every input fact has as many arguments as the arity of its predicate. A query is a ground atom of the right arity. A theory entails a ground atom if the atom belongs to every Herbrand model of the program that contains the input facts, where Herbrand models are closed under matches of rules (`Program.matchModels`).

Safety (every head variable occurs in the body) is part of the theory, so the entailed atoms use only constants that occur in the program or the input, and do not depend on which other constants exist. A query is one ground atom, not the whole output relation of a program.

## Main definitions

- `Theory` : a safe, well-formed program with well-formed input facts over predicates that are not rule heads.
- `entailmentSystem` : theories, ground atoms, and membership in every Herbrand model.
- `Program.matchGroundAll`, `toHorn` : the embedding into propositional Horn programs over ground atoms, by taking all matches of all rules.
- `ofFinProgram`, `ofFinHorn` : the embedding of finite propositional Horn programs, reading each atom as a predicate applied to no arguments.

## Main statements

- `entails_iff_matchDerives` : entailment is derivability by matches.
- `entails_iff_derives` : when there is a constant, entailment is derivability by total assignments.

## References

* Markus Krötzsch, *Knowledge Graphs*, lecture 7 (Datalog), TU Dresden, 2025, Definitions 7.1 (a signature gives each predicate an arity), 7.2, 7.4, 7.6 and 7.7. Safety (range restriction) and the split into input and derived predicates are as in Abiteboul, Hull and Vianu, *Foundations of Databases*, chapter 12, which was not consulted.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w}

/-- A theory of function-free Horn logic over predicates of arity `arity`: a safe, well-formed program and a finite set of well-formed input facts whose predicates do not occur in the head of any rule. -/
structure Theory (arity : Pred → ℕ) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] where
  /-- The rules. -/
  program : Program Pred Var Const
  /-- The input facts. -/
  facts : Finset (GroundAtom Pred Const)
  /-- Every head variable of every rule occurs in the body of the rule. -/
  safe : program.Safe
  /-- No rule derives an atom of an input predicate. -/
  extensional : ∀ g ∈ facts, ∀ r ∈ program.rules, r.head.pred ≠ g.pred
  /-- Every atom of every rule has the arity of its predicate. -/
  wellFormed : program.WellFormed arity
  /-- Every input fact has the arity of its predicate. -/
  factsWellFormed : ∀ g ∈ facts, g.WellFormed arity

/-- A query: a ground atom with the arity of its predicate. -/
abbrev Query (arity : Pred → ℕ) (Const : Type w) : Type (max u w) :=
  {g : GroundAtom Pred Const // g.WellFormed arity}

/-- Function-free Horn logic over predicates of arity `arity`: a theory entails a ground atom if the atom belongs to every Herbrand model of the program that contains the input facts. -/
def entailmentSystem (arity : Pred → ℕ) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] : EntailmentSystem where
  Theory := Theory arity Var Const
  Query := Query arity Const
  Entails T g := ∀ M ∈ T.program.matchModels, ↑T.facts ⊆ M → g.1 ∈ M

section

variable [DecidableEq Var] [DecidableEq Const] {arity : Pred → ℕ}

/-- Entailment is derivability by matches. -/
theorem entails_iff_matchDerives (T : Theory arity Var Const) (g : Query arity Const) :
    (entailmentSystem arity Var Const).Entails T g ↔ T.program.MatchDerives T.facts g.1 :=
  (T.program.matchDerives_iff_forall_mem_matchModels T.facts g.1).symm

/-- When there is a constant, entailment is derivability by total assignments. -/
theorem entails_iff_derives [Nonempty Const] (T : Theory arity Var Const)
    (g : Query arity Const) :
    (entailmentSystem arity Var Const).Entails T g ↔ T.program.Derives T.facts g.1 :=
  (entails_iff_matchDerives T g).trans (T.program.matchDerives_iff_derives T.facts g.1)

/-- The propositional program on ground atoms: a fact clause for each input fact, and for each match of each rule the clause from the matched body atoms to the matched head atom. -/
def Program.matchGroundAll (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    Horn.Program (GroundAtom Pred Const) where
  clauses := {c | (c.body = ∅ ∧ c.head ∈ X) ∨
    ∃ r ∈ P.rules, ∃ σ : Var → Option Const, r.head.Matches σ c.head ∧
      (∀ b ∈ r.body, ∃ g ∈ c.body, b.Matches σ g) ∧ ∀ g ∈ c.body, ∃ b ∈ r.body, b.Matches σ g}

/-- Taking all matches embeds function-free Horn logic in propositional Horn programs over ground atoms. -/
def toHorn (arity : Pred → ℕ) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] :
    (entailmentSystem arity Var Const).ConservativeTranslation
      (Horn.entailmentSystem (GroundAtom Pred Const)) where
  onTheory T := T.program.matchGroundAll T.facts
  onQuery := Subtype.val
  entails_iff T g := by
    classical
    have key : ∀ I : Set (GroundAtom Pred Const),
        I ∈ (T.program.matchGroundAll T.facts).models ↔
          I ∈ T.program.matchModels ∧ ↑T.facts ⊆ I := by
      intro I
      constructor
      · intro h
        refine ⟨fun r hr σ hbody g hg => ?_, fun x hx => ?_⟩
        · choose w hwI hwm using hbody
          let c : Horn.DefiniteClause (GroundAtom Pred Const) :=
            ⟨r.body.attach.image fun b => w b.1 b.2, g⟩
          refine h c (Or.inr ⟨r, hr, σ, hg, fun b hb => ⟨w b hb, ?_, hwm b hb⟩, ?_⟩) ?_
          · exact Finset.mem_image.2 ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
          · intro g' hg'
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hg'
            exact ⟨b.1, b.2, hwm b.1 b.2⟩
          · intro g' hg'
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg')
            exact hwI b.1 b.2
        · exact h ⟨∅, x⟩ (Or.inl ⟨rfl, hx⟩) (by simp)
      · rintro ⟨hM, hX⟩ c hc hsub
        rcases hc with ⟨hb, hh⟩ | ⟨r, hr, σ, hhead, hall, hex⟩
        · exact hX hh
        · exact hM r hr σ (fun b hb => by
            obtain ⟨g, hg, hm⟩ := hall b hb
            exact ⟨g, hsub hg, hm⟩) c.head hhead
    change (∀ I ∈ (T.program.matchGroundAll T.facts).models, g.1 ∈ I) ↔ _
    exact ⟨fun h M hM hX => h M ((key M).2 ⟨hM, hX⟩),
      fun h I hI => h I ((key I).1 hI).1 ((key I).1 hI).2⟩

end

/-- A finite propositional Horn program as a function-free Horn program: each atom is a predicate applied to no arguments. -/
def ofFinProgram {Atom : Type u} (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] (P : Horn.FinProgram Atom) : Program Atom Var Const where
  rules := P.clauses.image fun c => ⟨⟨c.head, []⟩, c.body.image fun a => ⟨a, []⟩⟩

/-- The program of a propositional program has no variables, so it is safe. -/
theorem ofFinProgram_safe {Atom : Type u} (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] (P : Horn.FinProgram Atom) :
    (ofFinProgram Var Const P).Safe := by
  intro r hr
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
  intro x hx
  simp [Cslib.Logic.FunctionFreeHorn.Atom.vars] at hx

/-- Finite propositional Horn programs embed in function-free Horn logic with every predicate of arity zero, with no input facts. -/
def ofFinHorn (Atom : Type u) (Var : Type v) (Const : Type w) [DecidableEq Atom]
    [DecidableEq Var] [DecidableEq Const] :
    (Horn.finEntailmentSystem Atom).ConservativeTranslation
      (entailmentSystem (fun _ : Atom => 0) Var Const) where
  onTheory P :=
    { program := ofFinProgram Var Const P
      facts := ∅
      safe := ofFinProgram_safe Var Const P
      extensional := fun _ hg => absurd hg (Finset.notMem_empty _)
      wellFormed := by
        intro r hr
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
        refine ⟨rfl, fun b hb => ?_⟩
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
        rfl
      factsWellFormed := fun _ hg => absurd hg (Finset.notMem_empty _) }
  onQuery a := ⟨⟨a, []⟩, rfl⟩
  entails_iff P a := by
    change (∀ M ∈ (ofFinProgram Var Const P).matchModels,
        ↑(∅ : Finset (GroundAtom Atom Const)) ⊆ M →
      (⟨a, []⟩ : GroundAtom Atom Const) ∈ M) ↔ ∀ I ∈ P.toProgram.models, a ∈ I
    constructor
    · intro h I hI
      have := h {g | g.args = [] ∧ g.pred ∈ I} ?_ (by simp)
      · exact this.2
      · intro r hr σ hbody g hg
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hp, ha⟩ := hg
        have hargs : g.args = [] := (List.forall₂_nil_left_iff.1 ha)
        refine ⟨hargs, ?_⟩
        rw [← hp]
        refine hI c hc fun b hb => ?_
        obtain ⟨g', hg', hm⟩ := hbody ⟨b, []⟩ (Finset.mem_image_of_mem _ hb)
        have := hm.1
        simpa [← this] using hg'.2
    · intro h M hM _
      have hI : {a | (⟨a, []⟩ : GroundAtom Atom Const) ∈ M} ∈ P.toProgram.models := by
        intro c hc hbody
        refine hM _ (Finset.mem_image_of_mem _ hc) (fun _ => none) ?_ ⟨c.head, []⟩ ⟨rfl, .nil⟩
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨⟨x, []⟩, hbody hx, rfl, .nil⟩
      exact h _ hI

end Cslib.Logic.FunctionFreeHorn
