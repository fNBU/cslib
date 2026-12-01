/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.LeastModel
public import Mathlib.ModelTheory.Satisfiability

/-! # Function-free Horn programs as first-order theories

A function-free Horn program and a set of input facts translate into a first-order theory: each
fact becomes an atomic sentence and each rule `h :- b₁, …, bₙ` becomes the universal closure of
`b₁ ∧ … ∧ bₙ → h`. This file proves that a ground atom is a first-order logical consequence of that
theory (true in every model, in Tarski's sense) iff it is derivable, hence iff it is in the least
model (van Emden–Kowalski 1976, function-free case).

The proof of "consequence ⇒ derivable" uses the *Herbrand structure*: the constants as domain,
each constant naming itself, and the derivable facts as the relations.

## Main definitions

- `language` : the first-order language with the constants as 0-ary function symbols and each
  predicate as a relation symbol of every arity.
- `Atom.toFormula`, `GroundAtom.toSentence`, `Rule.toSentence` : the translation.
- `Program.theory` : the theory of a program together with input facts.

## Main statements

- `Program.models_toSentence_iff_derives` : `P.theory X ⊨ᵇ g.toSentence ↔ P.Derives X g`.
- `Program.models_toSentence_iff_mem_closure` : the same with the least model.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder FirstOrder.Language Structure

universe u w

variable {Pred Var Const : Type u}

/-- The first-order language of function-free Horn programs: constants are 0-ary function symbols,
and every predicate is a relation symbol of every arity. -/
def language (Pred Const : Type u) : FirstOrder.Language.{u, u} where
  Functions
    | 0 => Const
    | _ + 1 => PEmpty
  Relations _ := Pred

/-- A constant as a first-order term. -/
def constTerm {α : Type*} (c : Const) : (language Pred Const).Term α :=
  Constants.term (L := language Pred Const) c

/-- A term as a first-order term with free variables `Var`. -/
def Term.toFOTerm (Pred : Type u) : Term Var Const → (language Pred Const).Term Var
  | .var x => .var x
  | .const c => constTerm c

/-- An atom as a first-order formula with free variables `Var`. -/
def Atom.toFormula (a : Atom Pred Var Const) : (language Pred Const).Formula Var :=
  Relations.formula (L := language Pred Const) (n := a.args.length) a.pred
    fun i => a.args[i].toFOTerm Pred

/-- A ground atom as a first-order sentence. -/
def GroundAtom.toSentence (g : GroundAtom Pred Const) : (language Pred Const).Sentence :=
  Relations.formula (L := language Pred Const) (n := g.args.length) g.pred
    fun i => constTerm g.args[i]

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

variable {M : Type*} [(language Pred Const).Structure M]

/-- The interpretation of a constant. -/
def interp (M : Type*) [(language Pred Const).Structure M] (c : Const) : M :=
  (constTerm (Pred := Pred) (α := Empty) c).realize default

/-- Relations depend on the tuple only through its entries, across equal arities. -/
theorem relMap_congr {n m : ℕ} (p : Pred) (h : n = m) {v : Fin n → M} {v' : Fin m → M}
    (hv : ∀ i, v i = v' (Fin.cast h i)) :
    RelMap (L := language Pred Const) (n := n) p v ↔
      RelMap (L := language Pred Const) (n := m) p v' := by
  subst h
  rw [show v = v' from funext hv]

theorem realize_toFOTerm (σ : Var → Const) (t : Term Var Const) :
    (t.toFOTerm Pred).realize (fun x => interp (Pred := Pred) M (σ x)) =
      interp (Pred := Pred) M (t.subst σ) := by
  cases t with
  | var x => rfl
  | const c =>
    change funMap (L := language Pred Const) (n := 0) c _ =
      funMap (L := language Pred Const) (n := 0) c _
    exact congrArg _ (funext fun i => i.elim0)

/-- An atom holds under the valuation induced by `σ` iff its instance under `σ` holds. -/
theorem realize_toFormula_iff (a : Atom Pred Var Const) (σ : Var → Const) :
    a.toFormula.Realize (fun x => interp (Pred := Pred) M (σ x)) ↔
      M ⊨ (a.subst σ).toSentence := by
  change RelMap (L := language Pred Const) (n := a.args.length) a.pred
      (fun i => ((a.args[i].toFOTerm Pred).relabel Sum.inl).realize
        (Sum.elim (fun x => interp (Pred := Pred) M (σ x)) (default : Fin 0 → M))) ↔
    RelMap (L := language Pred Const) (n := (a.subst σ).args.length) a.pred
      (fun i =>
        ((constTerm (Pred := Pred) (α := Empty) (a.subst σ).args[i]).relabel Sum.inl).realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M)))
  refine relMap_congr (M := M) a.pred (List.length_map _).symm fun i => ?_
  rw [Term.realize_relabel, Term.realize_relabel, Sum.elim_comp_inl, Sum.elim_comp_inl]
  refine (realize_toFOTerm σ _).trans ?_
  change interp (Pred := Pred) M _ =
    interp (Pred := Pred) M (List.map (Term.subst σ) a.args)[(i : ℕ)]
  rw [List.getElem_map]
  rfl

end Semantics

/-! ### The Herbrand structure -/

/-- The Herbrand domain for a set `S` of ground atoms: the constants, lifted to universe
`max u w`. -/
def Herbrand (_S : Set (GroundAtom Pred Const)) : Type (max u w) :=
  ULift.{w} Const

instance (S : Set (GroundAtom Pred Const)) :
    (language Pred Const).Structure (Herbrand.{u, w} S) where
  funMap := fun {n} => match n with
    | 0 => fun c _ => ULift.up c
    | _ + 1 => fun f _ => PEmpty.elim f
  RelMap := fun {_} p xs => (⟨p, List.ofFn fun i => (xs i).down⟩ : GroundAtom Pred Const) ∈ S

instance [Nonempty Const] (S : Set (GroundAtom Pred Const)) : Nonempty (Herbrand.{u, w} S) :=
  ⟨ULift.up (Classical.arbitrary Const)⟩

theorem interp_herbrand (S : Set (GroundAtom Pred Const)) (c : Const) :
    interp (Pred := Pred) (Herbrand.{u, w} S) c = ULift.up c :=
  rfl

theorem herbrand_realize_toSentence (S : Set (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    Herbrand.{u, w} S ⊨ g.toSentence ↔ g ∈ S := by
  change (⟨g.pred, List.ofFn fun i : Fin g.args.length => g.args[i]⟩ : GroundAtom Pred Const) ∈ S ↔
    g ∈ S
  rw [show (List.ofFn fun i : Fin g.args.length => g.args[i]) = g.args from
    List.ext_getElem (by simp) fun _ _ _ => by simp]

variable [DecidableEq Var]

/-- A rule as the universal closure of `body → head`. -/
noncomputable def Rule.toSentence (r : Rule Pred Var Const) : (language Pred Const).Sentence :=
  forallClosure ((Formula.iInf fun b : r.body => b.1.toFormula).imp r.head.toFormula)

/-- The theory of program `P` with input facts `X`. -/
noncomputable def Program.theory (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) : (language Pred Const).Theory :=
  Rule.toSentence (Pred := Pred) (Var := Var) (Const := Const) '' ↑P.rules ∪
    GroundAtom.toSentence '' (↑X : Set (GroundAtom Pred Const))

/-! ### Consequence equals derivability -/

namespace Program

variable [Nonempty Const]

theorem herbrand_model (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    Herbrand.{u, w} {g | P.Derives X g} ⊨ P.theory X := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with ⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [Rule.toSentence, realize_forallClosure]
    intro v
    rw [Formula.realize_imp]
    intro hbody
    let σ : Var → Const := fun x => (v x).down
    have hv : v = fun x => interp (Pred := Pred) (Herbrand.{u, w} {g | P.Derives X g}) (σ x) :=
      rfl
    rw [hv, realize_toFormula_iff, herbrand_realize_toSentence]
    rw [Formula.realize_iInf] at hbody
    refine Derives.rule hr σ fun b hb => ?_
    have := hbody ⟨b, hb⟩
    rw [hv, realize_toFormula_iff, herbrand_realize_toSentence] at this
    exact this
  · exact (herbrand_realize_toSentence _ g).2 (Derives.fact hg)

omit [Nonempty Const] in
/-- Derivable facts are true in every model of the theory. -/
theorem realize_of_derives {P : Program Pred Var Const} {X : Finset (GroundAtom Pred Const)}
    {M : Type*} [(language Pred Const).Structure M] [Nonempty M] (hM : M ⊨ P.theory X)
    {g : GroundAtom Pred Const} (h : P.Derives X g) : M ⊨ g.toSentence := by
  induction h with
  | fact hg =>
    exact Theory.realize_sentence_of_mem (P.theory X)
      (Set.mem_union_right _ (Set.mem_image_of_mem _ hg))
  | @rule r hr σ _ ih =>
    have hr' := Theory.realize_sentence_of_mem (M := M) (P.theory X)
      (Set.mem_union_left _ (Set.mem_image_of_mem _ hr))
    rw [Rule.toSentence, realize_forallClosure] at hr'
    have := hr' (fun x => interp (Pred := Pred) M (σ x))
    rw [Formula.realize_imp, Formula.realize_iInf, realize_toFormula_iff] at this
    exact this fun b => (realize_toFormula_iff b.1 σ).2 (ih b.1 b.2)

/-- **First-order consequence equals derivability** for function-free Horn programs. -/
theorem models_toSentence_iff_derives (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    P.theory X ⊨ᵇ g.toSentence ↔ P.Derives X g := by
  constructor
  · intro h
    have := P.herbrand_model X
    have := h (Theory.ModelType.of (P.theory X) (Herbrand {g | P.Derives X g})) default default
    exact (herbrand_realize_toSentence _ g).1 this
  · intro h M v xs
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact realize_of_derives M.is_model h

/-- **First-order consequence equals membership in the least model.** -/
theorem models_toSentence_iff_mem_closure (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    P.theory X ⊨ᵇ g.toSentence ↔ g ∈ P.closure ↑X := by
  rw [models_toSentence_iff_derives, closure_eq_setOf_derives]
  rfl

end Program

end Cslib.Logic.FunctionFreeHorn
