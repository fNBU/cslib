/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.LeastModel
public import Mathlib.ModelTheory.Satisfiability

/-! # Function-free Horn programs as first-order theories

A function-free Horn program and a set of input facts translate into a first-order theory over the language whose relation symbols of arity `n` are the predicates of arity `n`: each fact becomes an atomic sentence and each rule `h :- b₁, …, bₙ` becomes the universal closure of `b₁ ∧ … ∧ bₙ → h`. This file proves that a ground atom is a first-order logical consequence of that theory (true in every model, in Tarski's sense) iff it is derivable, hence iff it is in the least model (van Emden–Kowalski 1976, function-free case).

An atom whose argument count differs from the arity of its predicate translates to `⊥`; the theorems assume well-formed programs, facts and queries.

The proof of "consequence ⇒ derivable" uses the *Herbrand structure*: the constants as domain, each constant naming itself, and the derivable facts as the relations.

## Main definitions

- `language` : the first-order language with the constants as 0-ary function symbols and each predicate as a relation symbol of its arity.
- `Atom.toFormula`, `GroundAtom.toSentence`, `Rule.toSentence` : the translation.
- `Program.theory` : the theory of a program together with input facts.

## Main statements

- `Program.models_toSentence_iff_derives` : for well-formed `P`, `X` and `g`, `P.theory arity X ⊨ᵇ g.toSentence arity ↔ P.Derives X g`.
- `Program.models_toSentence_iff_mem_closure` : the same with the least model.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder FirstOrder.Language Structure

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w}

/-- The first-order language of function-free Horn programs with predicate arities `arity`: constants are 0-ary function symbols, and the relation symbols of arity `n` are the predicates of arity `n`. -/
def language (arity : Pred → ℕ) (Const : Type w) : FirstOrder.Language.{w, u} where
  Functions
    | 0 => Const
    | _ + 1 => PEmpty
  Relations n := {p // arity p = n}

/-- A constant as a first-order term. -/
def constTerm {arity : Pred → ℕ} {α : Type*} (c : Const) : (language arity Const).Term α :=
  Constants.term (L := language arity Const) c

/-- A term as a first-order term with free variables `Var`. -/
def Term.toFOTerm (arity : Pred → ℕ) : Term Var Const → (language arity Const).Term Var
  | .var x => .var x
  | .const c => constTerm c

/-- An atom as a first-order formula with free variables `Var`; `⊥` if the atom is not well-formed. -/
def Atom.toFormula (arity : Pred → ℕ) (a : Atom Pred Var Const) : (language arity Const).Formula Var :=
  if h : a.args.length = arity a.pred then
    Relations.formula (L := language arity Const) (n := a.args.length) ⟨a.pred, h.symm⟩
      fun i => a.args[i].toFOTerm arity
  else ⊥

/-- A ground atom as a first-order sentence; `⊥` if the atom is not well-formed. -/
def GroundAtom.toSentence (arity : Pred → ℕ) (g : GroundAtom Pred Const) :
    (language arity Const).Sentence :=
  if h : g.args.length = arity g.pred then
    Relations.formula (L := language arity Const) (n := g.args.length) ⟨g.pred, h.symm⟩
      fun i => constTerm g.args[i]
  else ⊥

/-- The universal closure of a formula, as `¬ ∃ ¬`. -/
noncomputable def forallClosure {L : Language} {α : Type*} [DecidableEq α] (φ : L.Formula α) :
    L.Sentence :=
  φ.not.exClosure.not

theorem realize_forallClosure {L : Language} {α : Type*} [DecidableEq α] {M : Type*}
    [L.Structure M] [Nonempty M] (φ : L.Formula α) :
    M ⊨ forallClosure φ ↔ ∀ v : α → M, φ.Realize v := by
  classical
  rw [forallClosure, Sentence.realize_not, Formula.realize_exClosure]
  constructor
  · intro h v
    by_contra hv
    exact h ⟨fun a => v a,
      by exact
        (BoundedFormula.realize_restrictFreeVar (φ := φ.not) (f := id) (xs := default) v
          fun _ => rfl).2 hv⟩
  · rintro h ⟨v, hv⟩
    let v' : α → M := fun a =>
      if ha : a ∈ φ.not.freeVarFinset then v ⟨a, ha⟩ else Classical.arbitrary M
    have hv' : ∀ a : φ.not.freeVarFinset, v (id a) = v' a := fun a => by
      change v a = (if ha : (a : α) ∈ φ.not.freeVarFinset then v ⟨a, ha⟩ else Classical.arbitrary M)
      split
      · rfl
      · rename_i ha
        exact absurd a.2 ha
    exact (BoundedFormula.realize_restrictFreeVar v' hv').1 hv (h v')

/-! ### Semantics of the translation -/

section Semantics

variable {arity : Pred → ℕ} {M : Type*} [(language arity Const).Structure M]

/-- The interpretation of a constant. -/
def interp (arity : Pred → ℕ) (M : Type*) [(language arity Const).Structure M] (c : Const) : M :=
  (constTerm (arity := arity) (α := Empty) c).realize default

/-- Relations depend on the tuple only through its entries, across equal arities. -/
private theorem relMap_congr' {n m : ℕ} (p : Pred) (h1 : arity p = n) (h2 : arity p = m) (h : n = m)
    {v : Fin n → M} {v' : Fin m → M} (hv : ∀ i, v i = v' (Fin.cast h i)) :
    RelMap (L := language arity Const) (n := n) ⟨p, h1⟩ v ↔
      RelMap (L := language arity Const) (n := m) ⟨p, h2⟩ v' := by
  subst h
  rw [show v = v' from funext hv]

theorem realize_toFOTerm (σ : Var → Const) (t : Term Var Const) :
    (t.toFOTerm arity).realize (fun x => interp arity M (σ x)) = interp arity M (t.subst σ) := by
  cases t with
  | var x => rfl
  | const c =>
    change funMap (L := language arity Const) (n := 0) c _ =
      funMap (L := language arity Const) (n := 0) c _
    exact congrArg _ (funext fun i => i.elim0)

/-- A well-formed atom holds under the valuation induced by `σ` iff its instance under `σ` holds. -/
theorem realize_toFormula_iff {a : Atom Pred Var Const} (ha : a.WellFormed arity) (σ : Var → Const) :
    (a.toFormula arity).Realize (fun x => interp arity M (σ x)) ↔ M ⊨ (a.subst σ).toSentence arity := by
  have ha' : a.args.length = arity a.pred := ha
  have hs : (a.subst σ).args.length = arity (a.subst σ).pred := by
    simpa [Atom.subst] using ha'
  unfold Atom.toFormula GroundAtom.toSentence
  rw [dif_pos ha', dif_pos hs]
  change RelMap (L := language arity Const) (n := a.args.length) ⟨a.pred, ha'.symm⟩
      (fun i => ((a.args[i].toFOTerm arity).relabel Sum.inl).realize
        (Sum.elim (fun x => interp arity M (σ x)) (default : Fin 0 → M))) ↔
    RelMap (L := language arity Const) (n := (a.subst σ).args.length) ⟨a.pred, hs.symm⟩
      (fun i =>
        ((constTerm (arity := arity) (α := Empty) (a.subst σ).args[i]).relabel Sum.inl).realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M)))
  refine relMap_congr' (M := M) a.pred ha'.symm hs.symm (List.length_map _).symm fun i => ?_
  rw [Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inl, Sum.elim_comp_inl]
  refine (realize_toFOTerm σ _).trans ?_
  change interp arity M _ =
    interp arity M (List.map (Term.subst σ) a.args)[(i : ℕ)]
  rw [List.getElem_map]
  rfl

end Semantics

/-! ### The Herbrand structure -/

/-- The Herbrand domain for a set `S` of ground atoms: the constants, lifted to universe `max u w`. -/
def Herbrand (_arity : Pred → ℕ) (_S : Set (GroundAtom Pred Const)) : Type (max u w) :=
  ULift.{u} Const

instance (arity : Pred → ℕ) (S : Set (GroundAtom Pred Const)) :
    (language arity Const).Structure (Herbrand arity S) where
  funMap := fun {n} => match n with
    | 0 => fun c _ => ULift.up c
    | _ + 1 => fun f _ => PEmpty.elim f
  RelMap := fun {_} p xs => (⟨p.1, List.ofFn fun i => (xs i).down⟩ : GroundAtom Pred Const) ∈ S

instance (arity : Pred → ℕ) [Nonempty Const] (S : Set (GroundAtom Pred Const)) :
    Nonempty (Herbrand arity S) :=
  ⟨ULift.up (Classical.arbitrary Const)⟩

theorem interp_herbrand (arity : Pred → ℕ) (S : Set (GroundAtom Pred Const)) (c : Const) :
    interp arity (Herbrand arity S) c = ULift.up c :=
  rfl

theorem herbrand_realize_toSentence {arity : Pred → ℕ} (S : Set (GroundAtom Pred Const))
    {g : GroundAtom Pred Const} (hg : g.WellFormed arity) :
    Herbrand arity S ⊨ g.toSentence arity ↔ g ∈ S := by
  have hg' : g.args.length = arity g.pred := hg
  unfold GroundAtom.toSentence
  rw [dif_pos hg']
  change (⟨g.pred, List.ofFn fun i : Fin g.args.length => g.args[i]⟩ : GroundAtom Pred Const) ∈ S ↔
    g ∈ S
  rw [show (List.ofFn fun i : Fin g.args.length => g.args[i]) = g.args from
    List.ext_getElem (by simp) fun _ _ _ => by simp]

variable [DecidableEq Var]

/-- A rule as the universal closure of `body → head`. -/
noncomputable def Rule.toSentence (arity : Pred → ℕ) (r : Rule Pred Var Const) :
    (language arity Const).Sentence :=
  forallClosure ((Formula.iInf fun b : r.body => b.1.toFormula arity).imp (r.head.toFormula arity))

/-- The theory of program `P` with input facts `X`. -/
noncomputable def Program.theory (arity : Pred → ℕ) (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) : (language arity Const).Theory :=
  Rule.toSentence arity '' (↑P.rules : Set (Rule Pred Var Const)) ∪
    GroundAtom.toSentence arity '' (↑X : Set (GroundAtom Pred Const))

/-! ### Consequence equals derivability -/

namespace Program

variable {arity : Pred → ℕ}

theorem herbrand_model [Nonempty Const] {P : Program Pred Var Const} (hP : P.WellFormed arity)
    {X : Finset (GroundAtom Pred Const)} (hX : ∀ g ∈ X, g.WellFormed arity) :
    Herbrand arity {g | P.Derives X g} ⊨ P.theory arity X := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with ⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [Rule.toSentence, realize_forallClosure]
    intro v
    rw [Formula.realize_imp]
    intro hbody
    let σ : Var → Const := fun x => (v x).down
    have hv : v = fun x => interp arity (Herbrand arity {g | P.Derives X g}) (σ x) :=
      rfl
    have hrw := hP r hr
    have hhead := hrw.1
    rw [hv, realize_toFormula_iff hhead, herbrand_realize_toSentence _
      (by simpa [Atom.WellFormed, Atom.subst, GroundAtom.WellFormed] using hhead)]
    rw [Formula.realize_iInf] at hbody
    refine Derives.rule hr σ fun b hb => ?_
    have := hbody ⟨b, hb⟩
    have hbw := hrw.2 b hb
    rw [hv, realize_toFormula_iff hbw, herbrand_realize_toSentence _
      (by simpa [Atom.WellFormed, Atom.subst, GroundAtom.WellFormed] using hbw)] at this
    exact this
  · exact (herbrand_realize_toSentence _ (hX g hg)).2 (Derives.fact hg)

/-- Derivable facts are true in every model of the theory. -/
theorem realize_of_derives {P : Program Pred Var Const} (hP : P.WellFormed arity)
    {X : Finset (GroundAtom Pred Const)}
    {M : Type*} [(language arity Const).Structure M] [Nonempty M] (hM : M ⊨ P.theory arity X)
    {g : GroundAtom Pred Const} (h : P.Derives X g) : M ⊨ g.toSentence arity := by
  induction h with
  | fact hg =>
    exact Theory.realize_sentence_of_mem (P.theory arity X)
      (Set.mem_union_right _ (Set.mem_image_of_mem _ hg))
  | @rule r hr σ _ ih =>
    have hr' := Theory.realize_sentence_of_mem (M := M) (P.theory arity X)
      (Set.mem_union_left _ (Set.mem_image_of_mem _ hr))
    rw [Rule.toSentence, realize_forallClosure] at hr'
    have := hr' (fun x => interp arity M (σ x))
    rw [Formula.realize_imp, Formula.realize_iInf, realize_toFormula_iff (hP r hr).1] at this
    exact this fun b => (realize_toFormula_iff ((hP r hr).2 b.1 b.2) σ).2 (ih b.1 b.2)

/-- **First-order consequence equals derivability** for well-formed function-free Horn programs. -/
theorem models_toSentence_iff_derives [Nonempty Const] {P : Program Pred Var Const}
    (hP : P.WellFormed arity) {X : Finset (GroundAtom Pred Const)} (hX : ∀ g ∈ X, g.WellFormed arity)
    {g : GroundAtom Pred Const} (hg : g.WellFormed arity) :
    P.theory arity X ⊨ᵇ g.toSentence arity ↔ P.Derives X g := by
  constructor
  · intro h
    have := P.herbrand_model hP hX
    have := h (Theory.ModelType.of (P.theory arity X) (Herbrand arity {g | P.Derives X g})) default default
    exact (herbrand_realize_toSentence _ hg).1 this
  · intro h M v xs
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact realize_of_derives hP M.is_model h

/-- **First-order consequence equals membership in the least model.** -/
theorem models_toSentence_iff_mem_closure [Nonempty Const] {P : Program Pred Var Const}
    (hP : P.WellFormed arity) {X : Finset (GroundAtom Pred Const)} (hX : ∀ g ∈ X, g.WellFormed arity)
    {g : GroundAtom Pred Const} (hg : g.WellFormed arity) :
    P.theory arity X ⊨ᵇ g.toSentence arity ↔ g ∈ P.closure ↑X := by
  rw [models_toSentence_iff_derives hP hX hg, closure_eq_setOf_derives]
  rfl

end Program

end Cslib.Logic.FunctionFreeHorn
