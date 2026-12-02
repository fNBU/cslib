/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.ConstrainedHorn.Basic

/-! # Constrained Horn clauses as a syntactic logic

The syntax of constrained Horn clauses over a background language `L` has five sorts: terms and atoms, formulas of `L`, heads, and clauses. Its constructors are the variables and function symbols of `L`, the atoms `p(t₁, …, tₙ)` of a predicate of arity `n`, the formula constructors of first-order logic over `L` (`rel`, `equal`, `falsum`, `imp`, `all`), the two kinds of head (`headAtom`, `headFormula`), and the clause with a head, `n` body atoms and a constraint. Sentences are clauses and queries are atoms. Every set of clauses is a theory.

Each phrase denotes the term, atom, formula, head or clause of `ConstrainedHorn.Basic`; an atom has as many arguments as the arity of its predicate by construction. Variables in a clause or a query are read as universally quantified: a set of clauses entails an atom if, in every interpretation satisfying the clauses, the fact of the atom under every assignment of the variables to `D` is present.

## Main definitions

- `signature`, `Denotation`, `denote`, `syntacticLogic` : the presentation.
- `Atom.instantiate` : the closed atom over `L[[D]]` that an atom names under an assignment.

## Main statements

- `entails_iff_forall_instantiate` : an atom is entailed iff every instance of it is entailed by `ConstrainedHorn.entailmentSystem`.
- `wellFormed_denote_clause` : the denoted clauses are well-formed.

## Design holes

- There is no conservative translation from `entailmentSystem` to the presentation: a query of `entailmentSystem` may name elements of `D` that are not denoted by any term of `L`.
- The presentation binds the name `x` in `all x φ`, so a formula with bound variables needs a variable name for each of them; with finitely many names it expresses fewer formulas than `L.Formula Var`.
-/

@[expose] public section

namespace Cslib.Logic.ConstrainedHorn

open FirstOrder FirstOrder.Language

universe u

/-- The sorts of phrases of constrained Horn clauses. -/
inductive PhraseSort where
  /-- Terms of `L`. -/
  | term
  /-- Atoms: a predicate applied to terms. -/
  | atom
  /-- Formulas of `L`. -/
  | formula
  /-- Heads of clauses. -/
  | head
  /-- Clauses. -/
  | clause

/-- The constructors of constrained Horn clauses over `L` with predicates `Pred` and variables `Var`. -/
inductive Constructor (L : Language.{u, u}) (Pred Var : Type u) : Type u where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The predicate `p` applied to `arity p` terms. -/
  | atom (p : Pred)
  /-- The relation symbol `R` applied to `n` terms. -/
  | rel {n : ℕ} (R : L.Relations n)
  /-- The equation of two terms. -/
  | equal
  /-- The false formula. -/
  | falsum
  /-- The implication between two formulas. -/
  | imp
  /-- The universal quantification of a formula over the name `x`. -/
  | all (x : Var)
  /-- An atom as a head. -/
  | headAtom
  /-- A formula as a head. -/
  | headFormula
  /-- A clause with `n` body atoms. -/
  | clause (n : ℕ)

/-- The syntax of constrained Horn clauses. The positions of an equation or an implication are its left (`false`) and right (`true`) side. The positions of a clause are its constraint (`none`), its head (`some none`) and its body atoms (`some (some i)`). -/
def signature (L : Language.{u, u}) (Pred Var : Type u) (arity : Pred → ℕ) : Signature.{0, u} where
  Sorts := PhraseSort
  Constructor := Constructor L Pred Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .atom p => Fin (arity p)
    | .rel (n := n) _ => Fin n
    | .equal => Bool
    | .falsum => PEmpty
    | .imp => Bool
    | .all _ => Unit
    | .headAtom => Unit
    | .headFormula => Unit
    | .clause n => Option (Option (Fin n))
  argSort
    | .var _, _ => .term
    | .func _, _ => .term
    | .atom _, _ => .term
    | .rel _, _ => .term
    | .equal, _ => .term
    | .falsum, p => p.elim
    | .imp, _ => .formula
    | .all _, _ => .formula
    | .headAtom, _ => .atom
    | .headFormula, _ => .formula
    | .clause _, none => .formula
    | .clause _, some none => .head
    | .clause _, some (some _) => .atom
  result
    | .var _ => .term
    | .func _ => .term
    | .atom _ => .atom
    | .rel _ => .formula
    | .equal => .formula
    | .falsum => .formula
    | .imp => .formula
    | .all _ => .formula
    | .headAtom => .head
    | .headFormula => .head
    | .clause _ => .clause

/-- What a closed phrase of each sort denotes. -/
def Denotation (L : Language.{u, u}) (Pred Var : Type u) : PhraseSort → Type u
  | .term => L.Term Var
  | .atom => Atom L Pred Var
  | .formula => L.Formula Var
  | .head => Head L Pred Var
  | .clause => Clause L Pred Var

open Classical in
/-- The term, atom, formula, head or clause a closed phrase denotes. The quantifier `all x` binds the free occurrences of `x`. -/
noncomputable def denote {L : Language.{u, u}} {Pred Var : Type u} {arity : Pred → ℕ} {s : PhraseSort}
    (φ : Closed (signature L Pred Var arity) s) : Denotation L Pred Var s :=
  Phrase.fold (S := signature L Pred Var arity) (X := Denotation L Pred Var)
    (fun c => match c with
      | .var x => fun _ => Language.Term.var x
      | .func f => fun args => Language.Term.func f args
      | .atom p => fun args => ⟨p, List.ofFn args⟩
      | .rel R => fun args => R.formula args
      | .equal => fun args => Term.equal (args false) (args true)
      | .falsum => fun _ => BoundedFormula.falsum
      | .imp => fun args => (args false).imp (args true)
      | .all x => fun args =>
          BoundedFormula.all
            (BoundedFormula.relabel (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) (args ()))
      | .headAtom => fun args => Head.atom (args ())
      | .headFormula => fun args => Head.constraint (args ())
      | .clause _ => fun args => ⟨args (some none), List.ofFn fun i => args (some (some i)), args none⟩) φ

/-- Constrained Horn clauses as a syntactic logic over the background structure `D`: a set of clauses entails an atom if the fact of the atom under every assignment of its variables is in every interpretation satisfying the clauses. The background is required to be nonempty, as in `entailmentSystem`. -/
@[nolint unusedArguments]
noncomputable def syntacticLogic (L : Language.{u, u}) (D : Type u) [L.Structure D] [Nonempty D]
    (Pred Var : Type u) (arity : Pred → ℕ) : SyntacticLogic.{0, u} where
  signature := signature L Pred Var arity
  sentence := .clause
  query := .atom
  IsTheory _ := True
  Entails T q := ∀ I : Set (Pred × List D), (∀ c ∈ T, (denote c : Clause L Pred Var).Holds I) →
    ∀ v : Var → D, (denote q : Atom L Pred Var).eval v ∈ I

section Relation

variable {L : Language.{u, u}} {D : Type u} [L.Structure D] {Pred Var : Type u} {arity : Pred → ℕ}

/-- The property of a denotation that makes it well-formed: atoms have the arity of their predicate. -/
def Denotation.WellFormed (arity : Pred → ℕ) : (s : PhraseSort) → Denotation L Pred Var s → Prop
  | .atom, a => ConstrainedHorn.Atom.WellFormed arity a
  | .head, h => ∀ a, (h : Head L Pred Var) = .atom a → ConstrainedHorn.Atom.WellFormed arity a
  | .clause, c => ConstrainedHorn.Clause.WellFormed arity c
  | .term, _ => True
  | .formula, _ => True

theorem wellFormed_denote : ∀ {s : PhraseSort} (φ : Closed (signature L Pred Var arity) s),
    Denotation.WellFormed arity s (denote φ)
  | _, .hole h => h.elim
  | _, .con (Constructor.var _) _ => trivial
  | _, .con (Constructor.func _) _ => trivial
  | _, .con (Constructor.atom _) _ => List.length_ofFn
  | _, .con (Constructor.rel _) _ => trivial
  | _, .con Constructor.equal _ => trivial
  | _, .con Constructor.falsum _ => trivial
  | _, .con Constructor.imp _ => trivial
  | _, .con (Constructor.all _) _ => trivial
  | _, .con Constructor.headAtom args => by
    intro a h
    have h' : (denote (args ()) : Atom L Pred Var) = a := Head.atom.inj h
    exact h' ▸ wellFormed_denote (args ())
  | _, .con Constructor.headFormula _ => by
    intro a h
    cases h
  | _, .con (Constructor.clause n) args => by
    refine ⟨wellFormed_denote (args (some none)), ?_⟩
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact wellFormed_denote (args (some (some i)))

theorem wellFormed_denote_atom (φ : Closed (signature L Pred Var arity) .atom) :
    (denote φ : Atom L Pred Var).WellFormed arity :=
  wellFormed_denote φ

/-- The denoted clauses are well-formed. -/
theorem wellFormed_denote_clause (φ : Closed (signature L Pred Var arity) .clause) :
    (denote φ : Clause L Pred Var).WellFormed arity :=
  wellFormed_denote φ

variable (D) in
/-- The closed atom over `L[[D]]` that an atom names under an assignment of its variables. -/
def Atom.instantiate (a : Atom L Pred Var) (v : Var → D) : Atom L[[D]] Pred Empty :=
  ⟨a.pred, a.args.map fun t => ((L.lhomWithConstants D).onTerm t).subst fun x => (L.con (v x)).term⟩

omit [L.Structure D] in
theorem Atom.wellFormed_instantiate (a : Atom L Pred Var) (v : Var → D) (h : a.WellFormed arity) :
    (a.instantiate D v).WellFormed arity := by
  simpa [Atom.instantiate, Atom.WellFormed] using h

theorem Atom.fact_instantiate (a : Atom L Pred Var) (v : Var → D) (h : (a.instantiate D v).WellFormed arity) :
    Query.fact (⟨a.instantiate D v, h⟩ : Query L D arity) = a.eval v := by
  have hcon : (fun x => ((L.con (v x) : L[[D]].Constants) : D)) = v := funext fun x => by
    exact rfl
  simp [Query.fact, Atom.instantiate, Atom.eval, Term.realize_subst, LHom.realize_onTerm, hcon]

variable [Nonempty D]

/-- An atom is entailed by the denotation of the clauses iff every instance of it is entailed by `entailmentSystem`. -/
theorem entails_iff_forall_instantiate (T : Set (Closed (signature L Pred Var arity) .clause))
    (q : Closed (signature L Pred Var arity) .atom) :
    (syntacticLogic L D Pred Var arity).Entails T q ↔
      ∀ v : Var → D, (entailmentSystem L D arity Var).Entails
        ⟨denote '' T, by
          rintro _ ⟨φ, -, rfl⟩
          exact wellFormed_denote_clause φ⟩
        ⟨(denote q : Atom L Pred Var).instantiate D v,
          Atom.wellFormed_instantiate _ v (wellFormed_denote_atom q)⟩ := by
  constructor
  · intro h v I hI
    rw [Atom.fact_instantiate (denote q : Atom L Pred Var) v]
    exact h I (fun c hc => hI _ ⟨c, hc, rfl⟩) v
  · intro h I hI v
    have := h v I (by rintro _ ⟨c, hc, rfl⟩; exact hI c hc)
    rwa [Atom.fact_instantiate (denote q : Atom L Pred Var) v] at this

end Relation

end Cslib.Logic.ConstrainedHorn
