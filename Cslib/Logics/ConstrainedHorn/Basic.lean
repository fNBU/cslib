/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.EntailmentSystem
public import Mathlib.ModelTheory.Semantics

/-! # Constrained Horn clauses

A constrained Horn clause `h :- b₁, …, bₙ, φ` has body atoms that apply an uninterpreted predicate to terms of a first-order language `L`, a constraint `φ` that is a formula of `L`, and a head that is either an atom or a formula of `L`. A clause whose head is the formula `⊥` is a goal (query) clause. Each predicate has a fixed arity, given by `arity : Pred → ℕ`. The terms and formulas are evaluated in a fixed nonempty `L`-structure `D` (e.g. the integers).

An interpretation is a set of facts: predicates applied to elements of `D`. It satisfies a clause if, under every assignment that makes the constraint true in `D` and puts the body atoms in the interpretation, the head holds: the head atom is in the interpretation, or the head formula is true in `D`. A set of clauses is satisfiable if some interpretation satisfies every clause.

A query is a closed atom over `L[[D]]`, the language `L` with a constant for each element of `D`, so a query can name every element of `D`. A set of clauses entails a query if the query's fact is in every interpretation satisfying the clauses; equivalently (`entails_iff_not_satisfiable`), adding the goal clause `⊥ :- q` makes the set unsatisfiable.

## Main definitions

- `Atom`, `Head`, `Clause` : syntax. `Atom.WellFormed`, `Clause.WellFormed` : every atom has the arity of its predicate.
- `Atom.eval`, `Clause.Holds` : evaluation in `D` and satisfaction by an interpretation.
- `Satisfiable` : some interpretation satisfies every clause.
- `entailmentSystem` : well-formed sets of clauses, well-formed closed atoms over `L[[D]]`, and membership in every satisfying interpretation.

## Main statements

- `entails_iff_not_satisfiable` : `T` entails `q` iff `T` with the goal clause `⊥ :- q` is unsatisfiable.

## References

* Nikolaj Bjørner, Arie Gurfinkel, Ken McMillan, Andrey Rybalchenko, *Horn Clause Solvers for Program Verification*, Fields of Logic and Computation II, 2015, section 2, Definition 1.
-/

@[expose] public section

namespace Cslib.Logic.ConstrainedHorn

open FirstOrder FirstOrder.Language

universe u v w x y u' v'

/-- An atom `p(t₁, …, tₙ)`: an uninterpreted predicate applied to terms of `L`. -/
structure Atom (L : Language.{u, v}) (Pred : Type w) (Var : Type x) where
  /-- The predicate symbol. -/
  pred : Pred
  /-- The arguments. -/
  args : List (L.Term Var)

/-- The head of a clause: an atom, or a formula of the background language (`⊥` for a goal clause). -/
inductive Head (L : Language.{u, v}) (Pred : Type w) (Var : Type x) where
  /-- An atom. -/
  | atom (a : Atom L Pred Var)
  /-- A formula of the background language. -/
  | constraint (φ : L.Formula Var)

/-- A clause `head :- body₁, …, bodyₙ, constraint`. -/
structure Clause (L : Language.{u, v}) (Pred : Type w) (Var : Type x) where
  /-- The conclusion. -/
  head : Head L Pred Var
  /-- The premises that are atoms. -/
  body : List (Atom L Pred Var)
  /-- The premise that is a formula of the background language. -/
  constraint : L.Formula Var

variable {L : Language.{u, v}} {Pred : Type w} {Var : Type x} {D : Type y} [L.Structure D]

/-- The atom has as many arguments as the arity of its predicate. -/
def Atom.WellFormed (arity : Pred → ℕ) (a : Atom L Pred Var) : Prop :=
  a.args.length = arity a.pred

/-- Every atom of the clause has the arity of its predicate. -/
def Clause.WellFormed (arity : Pred → ℕ) (c : Clause L Pred Var) : Prop :=
  (∀ a, c.head = .atom a → a.WellFormed arity) ∧ ∀ b ∈ c.body, b.WellFormed arity

/-- The fact denoted by an atom under an assignment: the predicate with the values of the arguments. -/
def Atom.eval (a : Atom L Pred Var) (v : Var → D) : Pred × List D :=
  (a.pred, a.args.map fun t => t.realize v)

/-- The head holds in the interpretation `I` under the assignment `v`. -/
def Head.Holds (h : Head L Pred Var) (I : Set (Pred × List D)) (v : Var → D) : Prop :=
  match h with
  | .atom a => a.eval v ∈ I
  | .constraint φ => φ.Realize v

/-- The interpretation `I` satisfies the clause. -/
def Clause.Holds (c : Clause L Pred Var) (I : Set (Pred × List D)) : Prop :=
  ∀ v : Var → D, c.constraint.Realize v → (∀ b ∈ c.body, b.eval v ∈ I) → c.head.Holds I v

variable (D) in
/-- Some interpretation in `D` satisfies every clause of `T`. -/
def Satisfiable (T : Set (Clause L Pred Var)) : Prop :=
  ∃ I : Set (Pred × List D), ∀ c ∈ T, c.Holds I

/-- A well-formed set of clauses. -/
abbrev Theory (L : Language.{u, v}) (arity : Pred → ℕ) (Var : Type x) : Type _ :=
  {T : Set (Clause L Pred Var) // ∀ c ∈ T, c.WellFormed arity}

/-- A query: a well-formed closed atom over `L` with a constant for each element of `D`. -/
abbrev Query (L : Language.{u, v}) (D : Type y) (arity : Pred → ℕ) : Type _ :=
  {q : Atom L[[D]] Pred Empty // q.WellFormed arity}

/-- The fact named by a query. -/
def Query.fact {arity : Pred → ℕ} (q : Query L D arity) : Pred × List D :=
  q.1.eval (L := L[[D]]) (default : Empty → D)

/-- Constrained Horn clauses over the nonempty background structure `D`: a set of clauses entails a closed atom if the atom's fact is in every interpretation satisfying the clauses. The background is required to be nonempty, as a first-order structure is; entailment does not otherwise use the hypothesis. -/
@[nolint unusedArguments]
def entailmentSystem (L : Language.{u, v}) (D : Type y) [L.Structure D] [Nonempty D] (arity : Pred → ℕ)
    (Var : Type x) : EntailmentSystem where
  Theory := Theory L arity Var
  Query := Query L D arity
  Entails T q := ∀ I : Set (Pred × List D), (∀ c ∈ T.1, c.Holds I) → q.fact ∈ I

/-- An atom with its terms mapped along the language map `φ`. -/
def Atom.onLanguage {L' : Language.{u', v'}} (φ : L →ᴸ L') (a : Atom L Pred Var) : Atom L' Pred Var :=
  ⟨a.pred, a.args.map φ.onTerm⟩

/-- A clause with its terms and formulas mapped along the language map `φ`. -/
def Clause.onLanguage {L' : Language.{u', v'}} (φ : L →ᴸ L') (c : Clause L Pred Var) : Clause L' Pred Var where
  head := match c.head with
    | .atom a => .atom (a.onLanguage φ)
    | .constraint ψ => .constraint (φ.onFormula ψ)
  body := c.body.map (Atom.onLanguage φ)
  constraint := φ.onFormula c.constraint

/-- The goal clause `⊥ :- q`, with the query's arguments as the elements they name, read as constants of `L[[D]]`; its variables are unused. -/
def goalClause {arity : Pred → ℕ} (q : Query L D arity) : Clause L[[D]] Pred Var :=
  ⟨.constraint ⊥, [⟨q.1.pred, q.1.args.map fun t => t.relabel Empty.elim⟩], ⊤⟩

theorem Clause.holds_onLanguage_withConstants (c : Clause L Pred Var) (I : Set (Pred × List D)) :
    (c.onLanguage (L.lhomWithConstants D)).Holds I ↔ c.Holds I := by
  have hterm : ∀ (a : Atom L Pred Var) (v : Var → D),
      (a.onLanguage (L.lhomWithConstants D)).eval (L := L[[D]]) v = a.eval v := by
    intro a v
    simp [Atom.onLanguage, Atom.eval, LHom.realize_onTerm]
  have hhead : ∀ v : Var → D, (c.onLanguage (L.lhomWithConstants D)).head.Holds I v ↔ c.head.Holds I v := by
    intro v
    cases h : c.head <;> simp [Clause.onLanguage, h, Head.Holds, hterm, LHom.realize_onFormula]
  unfold Clause.Holds
  refine forall_congr' fun v => ?_
  rw [hhead v]
  simp [Clause.onLanguage, LHom.realize_onFormula, hterm]

theorem goalClause_holds_iff [Nonempty D] {arity : Pred → ℕ} (q : Query L D arity) (I : Set (Pred × List D)) :
    (goalClause (Var := Var) q).Holds I ↔ q.fact ∉ I := by
  have hfact : ∀ v : Var → D, (⟨q.1.pred, q.1.args.map fun t => t.relabel Empty.elim⟩ :
      Atom L[[D]] Pred Var).eval (L := L[[D]]) v = q.fact := by
    intro v
    have : (v ∘ (Empty.elim : Empty → Var)) = default := Subsingleton.elim _ _
    simp [Atom.eval, Query.fact, Term.realize_relabel, this]
  unfold Clause.Holds goalClause
  simp [hfact, Head.Holds]

/-- Entailment is unsatisfiability of the clauses, read over `L[[D]]`, together with the goal clause of the query. -/
theorem entails_iff_not_satisfiable [Nonempty D] {arity : Pred → ℕ} (T : Theory L arity Var)
    (q : Query L D arity) :
    (entailmentSystem L D arity Var).Entails T q ↔
      ¬ Satisfiable D (insert (goalClause (Var := Var) q) (Clause.onLanguage (L.lhomWithConstants D) '' T.1)) := by
  unfold entailmentSystem Satisfiable
  simp only [Set.mem_insert_iff, Set.mem_image, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, goalClause_holds_iff, Clause.holds_onLanguage_withConstants]
  constructor
  · rintro h ⟨I, hq, hI⟩
    exact hq (h I hI)
  · intro h I hI
    by_contra hq
    exact h ⟨I, hq, hI⟩

end Cslib.Logic.ConstrainedHorn
