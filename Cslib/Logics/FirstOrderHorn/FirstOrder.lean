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

A rule becomes the universal closure of `body₁ ⊓ … ⊓ bodyₙ ⟹ head`, and a ground atom becomes an atomic sentence. A ground atom belongs to every Herbrand model of the program exactly when its sentence is true in every first-order model of the translated theory.

No condition on `L` is needed: the Herbrand universe is never empty, as first-order models are never empty.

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

theorem realize_toSentence_iff [DecidableEq Var] {M : Type*} [L.Structure M] [Nonempty M]
    (r : Rule L Var) :
    M ⊨ r.toSentence ↔ ∀ v : Var → M,
      (∀ b ∈ r.body, b.toFormula.Realize v) → r.head.toFormula.Realize v := by
  rw [Rule.toSentence, FunctionFreeHorn.realize_forallClosure]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, realize_foldr_inf]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The Herbrand structure: terms over the Herbrand universe name themselves. -/
@[instance_reducible]
def HerbrandStructure (S : Set (HerbrandAtom L)) : L.Structure (L.Term Unit) where
  funMap f ts := Term.func f ts
  RelMap r ts := (⟨_, r, ts⟩ : HerbrandAtom L) ∈ S

theorem realize_term_herbrand (S : Set (HerbrandAtom L)) {α : Type*} (t : L.Term α)
    (σ : α → L.Term Unit) :
    @Term.realize L _ (HerbrandStructure S) α σ t = t.subst σ := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.realize, Term.subst]
    exact congrArg (Term.func f) (funext ih)

theorem subst_empty_eq_relabel (t : L.Term Empty) (σ : Empty → L.Term Unit) :
    t.subst σ = t.relabel Empty.elim := by
  induction t with
  | var x => exact x.elim
  | func f ts ih => simp only [Term.subst, Term.relabel]; exact congrArg (Term.func f) (funext ih)

theorem realize_of_derives [DecidableEq Var] {P : Program L Var} {M : Type*} [L.Structure M]
    [Nonempty M] (hM : M ⊨ P.theory) {a : HerbrandAtom L} (h : P.Derives a)
    (w : Unit → M) : a.toFormula.Realize w := by
  induction h with
  | @rule r hr σ _ ih =>
    have hr' := Theory.realize_sentence_of_mem (M := M) P.theory ⟨r, hr, rfl⟩
    rw [realize_toSentence_iff] at hr'
    have key : ∀ a : Atom L Var, a.toFormula.Realize (fun x => (σ x).realize w)
        ↔ (a.subst σ).toFormula.Realize w := fun a => by
      rw [Atom.realize_toFormula, Atom.realize_toFormula]
      simp only [Atom.subst, Term.realize_subst]
    exact (key r.head).1 (hr' _ fun b hb => (key b).2 (ih b hb))

/-- Definite Horn programs over `L` embed in first-order logic over `L`. -/
noncomputable def toFirstOrder (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] :
    (entailmentSystem L Var).ConservativeTranslation (firstOrderEntailmentSystem L) where
  onTheory := Program.theory
  onQuery := Atom.toFormula
  entails_iff P g := by
    constructor
    · intro h
      refine (entails_iff_derives P g).2 ?_
      let _ : L.Structure (L.Term Unit) := HerbrandStructure {a | Program.Derives P a}
      have hmod : (L.Term Unit) ⊨ Program.theory P := by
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
      have := Theory.ModelsBoundedFormula.realize_formula h (L.Term Unit) (v := default)
      have h2 := (Atom.realize_toFormula g default).1 this
      simp only [realize_term_herbrand, subst_empty_eq_relabel] at h2
      exact h2
    · intro h M v xs
      rw [Subsingleton.elim xs default]
      have := realize_of_derives M.is_model ((entails_iff_derives P g).1 h)
        (fun _ => Classical.choice M.nonempty')
      have hg : g.toFormula.Realize v := by
        refine (Atom.realize_toFormula (M := M) (g : Atom L Empty) v).2 ?_
        have this := (Atom.realize_toFormula _ _).1 this
        simp only [GroundAtom.toHerbrand, Term.realize_relabel] at this
        convert this using 2
        exact congrArg (fun w => Term.realize w _) (funext fun x : Empty => x.elim)
      exact hg

end Cslib.Logic.FirstOrderHorn
