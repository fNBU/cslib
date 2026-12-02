/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.FirstOrderHorn.Basic

/-! # Horn programs with function symbols as a syntactic logic

The syntax of Horn programs over a first-order language `L` with variables in `Var` has three sorts: terms, atoms and rules. Its constructors are the variables, the function symbols of `L`, the relation symbols of `L` (building atoms from terms), and a rule with `n` body atoms. Sentences are rules and queries are atoms. Every set of rules is a theory.

A query may contain variables, which are read as universally quantified: a theory entails an atom exactly when, in every Herbrand model, every instance of the atom by terms over the Herbrand universe belongs to the model.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `quote` : the closed phrase for a term, atom or rule.
- `conservativeTranslation` : `FirstOrderHorn.entailmentSystem` translates conservatively into the presentation.

## Main statements

- `entails_iff_forall_derives` : entailment of a query is derivability of all its instances over the Herbrand universe.
- `entails_instance` : entailment of a query implies entailment of each of its instances by closed terms. The converse fails: with one constant `c` and the program `p(c)`, every closed instance of `p(x)` is entailed, but `p(x)` is not, because the Herbrand universe has the additional element `★`.
-/

@[expose] public section

namespace Cslib.Logic.FirstOrderHorn

open FirstOrder FirstOrder.Language

universe u

/-- The sorts of phrases of Horn programs. -/
inductive PhraseSort where
  /-- Terms. -/
  | term
  /-- Atoms. -/
  | atom
  /-- Rules. -/
  | rule

/-- The constructors of Horn programs over `L` with variables in `Var`. -/
inductive Constructor (L : Language.{u, u}) (Var : Type u) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The relation symbol `R` applied to `n` terms. -/
  | rel {n : ℕ} (R : L.Relations n)
  /-- A rule with a head atom and `n` body atoms. -/
  | rule (n : ℕ)

/-- The syntax of Horn programs. The positions of a rule are its head (`none`) and its body atoms (`some i`). -/
def signature (L : Language.{u, u}) (Var : Type u) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor L Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .rel (n := n) _ => Fin n
    | .rule n => Option (Fin n)
  argSort
    | .var _, _ => .term
    | .func _, _ => .term
    | .rel _, _ => .term
    | .rule _, _ => .atom
  result
    | .var _ => .term
    | .func _ => .term
    | .rel _ => .atom
    | .rule _ => .rule

/-- What a closed phrase of each sort denotes. -/
def Denotation (L : Language.{u, u}) (Var : Type u) : PhraseSort → Type u
  | .term => L.Term Var
  | .atom => Atom L Var
  | .rule => Rule L Var

/-- The term, atom or rule a closed phrase denotes. -/
def denote {L : Language.{u, u}} {Var : Type u} {s : PhraseSort}
    (φ : Closed (signature L Var) s) : Denotation L Var s :=
  Phrase.fold (S := signature L Var) (X := Denotation L Var)
    (fun c => match c with
      | .var x => fun _ => Language.Term.var x
      | .func f => fun args => Language.Term.func f args
      | .rel R => fun args => ⟨_, R, args⟩
      | .rule _ => fun args => ⟨args none, List.ofFn fun i => args (some i)⟩) φ

/-- Horn programs as a syntactic logic: sentences are rules, queries are atoms, and every set of rules is a theory. A theory entails a query if, in every Herbrand model of the denoted rules, every instance of the denoted atom by terms over the Herbrand universe belongs to the model. -/
def syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} where
  signature := signature L Var
  sentence := .rule
  query := .atom
  IsTheory _ := True
  Entails T q := ∀ M ∈ (⟨denote '' T⟩ : Program L Var).models, ∀ σ : Var → L.Term Unit,
    (denote (s := .atom) q).subst σ ∈ M

/-- The closed phrase for a term. -/
def quoteTerm {L : Language.{u, u}} {Var : Type u} :
    L.Term Var → Closed (signature L Var) .term
  | .var x => Phrase.con (S := signature L Var) (Constructor.var x) fun p => p.elim
  | .func f ts => Phrase.con (S := signature L Var) (Constructor.func f) fun i => quoteTerm (ts i)

/-- The closed phrase for an atom. -/
def quoteAtom {L : Language.{u, u}} {Var : Type u} (a : Atom L Var) :
    Closed (signature L Var) .atom :=
  Phrase.con (S := signature L Var) (Constructor.rel a.rel) fun i => quoteTerm (a.args i)

/-- The closed phrase for a rule. -/
def quoteRule {L : Language.{u, u}} {Var : Type u} (r : Rule L Var) :
    Closed (signature L Var) .rule :=
  Phrase.con (S := signature L Var) (Constructor.rule r.body.length) fun
    | none => quoteAtom r.head
    | some i => quoteAtom (r.body.get i)

/-- The closed phrase for a term, atom or rule. -/
def quote {L : Language.{u, u}} {Var : Type u} :
    (s : PhraseSort) → Denotation L Var s → Closed (signature L Var) s
  | .term, t => quoteTerm t
  | .atom, a => quoteAtom a
  | .rule, r => quoteRule r

theorem denote_quoteTerm {L : Language.{u, u}} {Var : Type u} :
    ∀ t : L.Term Var, denote (quoteTerm t) = t
  | .var _ => rfl
  | .func f ts => by
    change Language.Term.func f _ = _
    congr 1
    funext i
    exact denote_quoteTerm (ts i)

theorem denote_quoteAtom {L : Language.{u, u}} {Var : Type u} (a : Atom L Var) :
    denote (quoteAtom a) = a := by
  obtain ⟨n, R, args⟩ := a
  change (⟨n, R, fun i => denote (quoteTerm (args i))⟩ : Atom L Var) = _
  congr 1
  funext i
  exact denote_quoteTerm (args i)

theorem denote_quoteRule {L : Language.{u, u}} {Var : Type u} (r : Rule L Var) :
    denote (quoteRule r) = r := by
  obtain ⟨h, b⟩ := r
  change (⟨denote (quoteAtom h), List.ofFn fun i => denote (quoteAtom (b.get i))⟩ : Rule L Var) = _
  simp only [denote_quoteAtom, List.ofFn_get]

/-- Quoting and then denoting gives back the term, atom or rule. -/
theorem denote_quote {L : Language.{u, u}} {Var : Type u} (s : PhraseSort)
    (d : Denotation L Var s) : denote (quote s d) = d :=
  match s with
  | .term => denote_quoteTerm d
  | .atom => denote_quoteAtom d
  | .rule => denote_quoteRule d

/-- A ground atom as an atom with variables in `Var`. -/
def GroundAtom.relabel {L : Language.{u, u}} (Var : Type u) (g : GroundAtom L) : Atom L Var :=
  ⟨g.arity, g.rel, fun i => (g.args i).relabel Empty.elim⟩

theorem subst_groundRelabel {L : Language.{u, u}} {Var : Type u} (g : GroundAtom L)
    (σ : Var → L.Term Unit) : (GroundAtom.relabel Var g).subst σ = g.toHerbrand := by
  obtain ⟨n, R, args⟩ := g
  change (⟨n, R, fun i => ((args i).relabel Empty.elim).subst σ⟩ : Atom L Unit) = _
  congr 1
  funext i
  rw [term_subst_relabel]
  exact term_subst_empty _ _

theorem forall_instance_iff {L : Language.{u, u}} {Var : Type u} (P : Program L Var) (g : GroundAtom L) :
    (∀ M ∈ P.models, ∀ σ : Var → L.Term Unit, (GroundAtom.relabel Var g).subst σ ∈ M) ↔
      ∀ M ∈ P.models, g.toHerbrand ∈ M := by
  simp only [subst_groundRelabel]
  exact ⟨fun h M hM => h M hM fun _ => .var (), fun h M hM _ => h M hM⟩

theorem models_forall_instance_iff_derives {L : Language.{u, u}} {Var : Type u} (P : Program L Var)
    (a : Atom L Var) :
    (∀ M ∈ P.models, ∀ σ : Var → L.Term Unit, a.subst σ ∈ M) ↔
      ∀ σ : Var → L.Term Unit, P.Derives (a.subst σ) := by
  constructor
  · intro h σ
    exact h {b | P.Derives b} (fun r hr σ hb => Program.Derives.rule hr σ hb) σ
  · intro h M hM σ
    have hd := h σ
    generalize a.subst σ = b at hd
    induction hd with
    | rule hr τ _ ih => exact hM _ hr τ ih

/-- Entailment of a query is derivability of all its instances over the Herbrand universe. -/
theorem entails_iff_forall_derives {L : Language.{u, u}} {Var : Type u}
    (T : Set (Closed (signature L Var) .rule)) (q : Closed (signature L Var) .atom) :
    (syntacticLogic L Var).Entails T q ↔
      ∀ σ : Var → L.Term Unit, (⟨denote '' T⟩ : Program L Var).Derives ((denote (s := .atom) q).subst σ) :=
  models_forall_instance_iff_derives _ _

theorem toHerbrand_subst {L : Language.{u, u}} {Var : Type u} (σ : Var → L.Term Empty) (b : Atom L Var) :
    GroundAtom.toHerbrand (b.subst σ) = b.subst (fun v => (σ v).relabel Empty.elim) := by
  simp only [GroundAtom.toHerbrand, Atom.subst]
  congr 1
  funext i
  exact (term_relabel_subst _ _ _).trans (by simp only [])

/-- Entailment of a query implies entailment of each instance of it by closed terms. -/
theorem entails_instance {L : Language.{u, u}} {Var : Type u}
    (T : Set (Closed (signature L Var) .rule)) (q : Closed (signature L Var) .atom)
    (h : (syntacticLogic L Var).Entails T q) (σ : Var → L.Term Empty) :
    (entailmentSystem L Var).Entails (⟨denote '' T⟩ : Program L Var) ((denote (s := .atom) q).subst σ) :=
  fun M hM => (toHerbrand_subst σ _).symm ▸ h M hM _

/-- A program translates to its rules, and a ground atom to itself. -/
def conservativeTranslation (L : Language.{u, u}) (Var : Type u) :
    (entailmentSystem L Var).ConservativeTranslation (syntacticLogic L Var).toEntailmentSystem where
  onTheory P := ⟨quote .rule '' P.rules, trivial⟩
  onQuery g := quote .atom (GroundAtom.relabel Var g)
  entails_iff P g := by
    have himage : denote (s := .rule) '' (quote .rule '' P.rules) = P.rules := by
      ext r
      constructor
      · rintro ⟨_, ⟨r', hr', rfl⟩, rfl⟩
        exact (congrArg (· ∈ P.rules) (denote_quote .rule r')).mpr hr'
      · intro h
        exact ⟨_, ⟨r, h, rfl⟩, denote_quote .rule r⟩
    have hP : (⟨denote (s := .rule) '' (quote .rule '' P.rules)⟩ : Program L Var) = P := by
      cases P
      exact congrArg Program.mk himage
    have hq : denote (s := .atom) (quote .atom (GroundAtom.relabel Var g)) = GroundAtom.relabel Var g :=
      denote_quote .atom _
    have h2 := forall_instance_iff (⟨denote (s := .rule) '' (quote .rule '' P.rules)⟩ : Program L Var) g
    rw [← hq] at h2
    exact h2.trans (Iff.of_eq (congrArg (fun Q : Program L Var => ∀ M ∈ Q.models, g.toHerbrand ∈ M) hP))

end Cslib.Logic.FirstOrderHorn
