/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Cslib.Logics.FirstOrderHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Definite Horn programs with function symbols embed in first-order logic

A rule becomes the universal closure of `body₁ ⊓ … ⊓ bodyₙ ⟹ head`, and a ground atom becomes an
atomic sentence. A ground atom belongs to every Herbrand model of the program exactly when its
sentence is true in every first-order model of the translated theory.

The language must have a closed term: with no closed terms there are no substitutions, so no
rule with a variable has an instance, while first-order models are nonempty.

## Main definitions

- `Atom.toFormula`, `Rule.toSentence`, `Program.theory` : the translation.
- `toFirstOrder` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.FirstOrderHorn

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {Var : Type w}

/-- An atom as a first-order formula. -/
def Atom.toFormula (a : Atom L Var) : L.Formula Var :=
  Relations.formula a.rel a.args

/-- A rule as the universal closure of `body → head`. -/
noncomputable def Rule.toSentence [DecidableEq Var] (r : Rule L Var) : L.Sentence :=
  FunctionFreeHorn.forallClosure
    (((r.body.map Atom.toFormula).foldr (· ⊓ ·) ⊤).imp r.head.toFormula)

/-- The first-order theory of a program. -/
noncomputable def Program.theory [DecidableEq Var] (P : Program L Var) : L.Theory :=
  Rule.toSentence '' P.rules


theorem Atom.realize_toFormula {M : Type*} [L.Structure M] {α : Type*} (a : Atom L α) (v : α → M) :
    a.toFormula.Realize v ↔ Structure.RelMap a.rel (fun i => (a.args i).realize v) := by
  simp [Atom.toFormula]

theorem realize_foldr_inf {M : Type*} [L.Structure M] {α : Type*} (l : List (L.Formula α))
    (v : α → M) :
    (l.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- The Herbrand structure: closed terms name themselves. -/
@[instance_reducible]
def HerbrandStructure (S : Set (GroundAtom L)) : L.Structure (L.Term Empty) where
  funMap f ts := Term.func f ts
  RelMap r ts := (⟨_, r, ts⟩ : GroundAtom L) ∈ S

theorem realize_term_herbrand (S : Set (GroundAtom L)) {α : Type*} (t : L.Term α)
    (σ : α → L.Term Empty) :
    @Term.realize L _ (HerbrandStructure S) α σ t = t.subst σ := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.realize, Term.subst]
    exact congrArg (Term.func f) (funext ih)

theorem realize_toSentence_iff [DecidableEq Var] {M : Type*} [L.Structure M] [Nonempty M]
    (r : Rule L Var) :
    M ⊨ r.toSentence ↔ ∀ v : Var → M,
      (∀ b ∈ r.body, b.toFormula.Realize v) → r.head.toFormula.Realize v := by
  rw [Rule.toSentence, FunctionFreeHorn.realize_forallClosure]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, realize_foldr_inf]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem subst_empty (t : L.Term Empty) (σ : Empty → L.Term Empty) : t.subst σ = t := by
  induction t with
  | var x => exact x.elim
  | func f ts ih => simp only [Term.subst]; exact congrArg (Term.func f) (funext ih)

theorem realize_of_derives [DecidableEq Var] {P : Program L Var} {M : Type*} [L.Structure M]
    [Nonempty M] (hM : M ⊨ P.theory) {g : GroundAtom L} (h : P.Derives g) :
    g.toFormula.Realize (default : Empty → M) := by
  induction h with
  | @rule r hr σ _ ih =>
    have hr' := Theory.realize_sentence_of_mem (M := M) P.theory ⟨r, hr, rfl⟩
    rw [realize_toSentence_iff] at hr'
    have key : ∀ a : Atom L Var, a.toFormula.Realize (fun x => (σ x).realize (default : Empty → M))
        ↔ (a.subst σ).toFormula.Realize (default : Empty → M) := fun a => by
      rw [Atom.realize_toFormula, Atom.realize_toFormula]
      simp only [Atom.subst, Term.realize_subst]
    exact (key r.head).1 (hr' _ fun b hb => (key b).2 (ih b hb))

/-- Definite Horn programs over `L` embed in first-order logic over `L`. -/
noncomputable def toFirstOrder (L : Language.{u, v}) (Var : Type w) [DecidableEq Var]
    [Nonempty (L.Term Empty)] :
    (entailmentSystem L Var).ConservativeTranslation (firstOrderEntailmentSystem L) where
  onTheory := Program.theory
  onQuery := Atom.toFormula
  entails_iff P g := by
    constructor
    · intro h
      refine (entails_iff_derives P g).2 ?_
      let _ : L.Structure (L.Term Empty) := HerbrandStructure {g | Program.Derives P g}
      have hmod : (L.Term Empty) ⊨ Program.theory P := by
        refine ⟨fun φ hφ => ?_⟩
        obtain ⟨r, hr, rfl⟩ := hφ
        rw [realize_toSentence_iff]
        intro v hv
        rw [Atom.realize_toFormula]
        change Program.Derives P ⟨_, r.head.rel, fun i => Term.realize v (r.head.args i)⟩
        simp only [realize_term_herbrand]
        refine Program.Derives.rule hr v fun b hb => ?_
        have := (Atom.realize_toFormula b v).1 (hv b hb)
        simp only [realize_term_herbrand] at this
        exact this
      have := Theory.ModelsBoundedFormula.realize_formula h (L.Term Empty) (v := default)
      have h2 := (Atom.realize_toFormula g default).1 this
      simp only [realize_term_herbrand, subst_empty] at h2
      exact h2
    · intro h M v xs
      rw [Subsingleton.elim v default, Subsingleton.elim xs default]
      exact realize_of_derives M.is_model ((entails_iff_derives P g).1 h)

end Cslib.Logic.FirstOrderHorn
