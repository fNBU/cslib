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

A query may contain variables. Each variable of the query is read as its own fresh constant, distinct from the other variables and from the symbols of `L`. The Herbrand universe of the extended language consists of the terms of `L` over these constants together with the element `★`, and the variables of the rules range over it. A theory entails a query if the query, with its variables as constants, belongs to every Herbrand model of the theory over the extended universe.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `quote` : the closed phrase for a term, atom or rule.
- `conservativeTranslation` : `FirstOrderHorn.entailmentSystem` translates conservatively into the presentation.

## Main statements

- `entails_iff_extendedDerives` : entailment of a query is derivability of the query with its variables as constants.
- `entails_instance` : entailment of a query implies entailment of each of its instances by closed terms. The converse fails: with one constant `c` and the program `p(c)`, every closed instance of `p(x)` is entailed, but `p(x)` is not.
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

/-- The Herbrand models of a set of rules over the extended universe: sets of atoms with constants in `Var ⊕ Unit` (the query variables and `★`) closed under every instance of every rule. -/
def extendedModels {L : Language.{u, u}} {Var : Type u} (R : Set (Rule L Var)) :
    Set (Set (Atom L (Var ⊕ Unit))) :=
  {M | ∀ r ∈ R, ∀ σ : Var → L.Term (Var ⊕ Unit),
    (∀ b ∈ r.body, b.subst σ ∈ M) → r.head.subst σ ∈ M}

/-- The query variables as constants of the extended universe. -/
def queryConstants {L : Language.{u, u}} {Var : Type u} : Var → L.Term (Var ⊕ Unit) :=
  fun v => .var (.inl v)

/-- Horn programs as a syntactic logic: sentences are rules, queries are atoms, and every set of rules is a theory. A theory entails a query if the query, with its variables as fresh constants, belongs to every Herbrand model of the denoted rules over the extended universe. -/
def syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} where
  signature := signature L Var
  sentence := .rule
  query := .atom
  IsTheory _ := True
  Entails T q := ∀ M ∈ extendedModels (denote '' T), (denote (s := .atom) q).subst queryConstants ∈ M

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
def GroundAtom.relabel {L : Language.{u, u}} (Var : Type*) (g : GroundAtom L) : Atom L Var :=
  ⟨g.arity, g.rel, fun i => (g.args i).relabel Empty.elim⟩

theorem subst_groundRelabel {L : Language.{u, u}} {Var γ : Type*} (g : GroundAtom L)
    (σ : Var → L.Term γ) : (GroundAtom.relabel Var g).subst σ = GroundAtom.relabel γ g := by
  obtain ⟨n, R, args⟩ := g
  change (⟨n, R, fun i => ((args i).relabel Empty.elim).subst σ⟩ : Atom L γ) = _
  congr 1
  funext i
  rw [term_subst_relabel]
  exact term_subst_empty _ _

theorem atom_subst_subst {L : Language.{u, u}} {α : Type u} {β γ : Type*} (a : Atom L α) (σ : α → L.Term β)
    (τ : β → L.Term γ) : (a.subst σ).subst τ = a.subst (fun v => (σ v).subst τ) := by
  obtain ⟨n, R, args⟩ := a
  change (⟨n, R, fun i => ((args i).subst σ).subst τ⟩ : Atom L γ) = _
  congr 1
  funext i
  exact term_subst_subst _ _ _

theorem toHerbrand_eq_relabel {L : Language.{u, u}} (g : GroundAtom L) :
    g.toHerbrand = GroundAtom.relabel Unit g := rfl

/-- Models over the Herbrand universe `Unit` induce models over the extended universe, and conversely, so that ground atoms are entailed in the same way. -/
theorem ground_entails_iff {L : Language.{u, u}} {Var : Type u} (P : Program L Var) (g : GroundAtom L) :
    (∀ M ∈ extendedModels P.rules, GroundAtom.relabel (Var ⊕ Unit) g ∈ M) ↔
      ∀ M ∈ P.models, g.toHerbrand ∈ M := by
  constructor
  · intro h M hM
    let E : Set (Atom L (Var ⊕ Unit)) := {a | a.subst (fun _ => .var ()) ∈ M}
    have hE : E ∈ extendedModels P.rules := by
      intro r hr σ hb
      have := hM r hr (fun v => (σ v).subst fun _ => .var ()) fun b hb' => by
        simpa only [E, Set.mem_ofPred_eq, atom_subst_subst] using hb b hb'
      simpa only [E, Set.mem_ofPred_eq, atom_subst_subst] using this
    have := h E hE
    simp only [E, Set.mem_ofPred_eq, subst_groundRelabel] at this
    exact this
  · intro h M hM
    let N : Set (HerbrandAtom L) := {a | a.subst (fun u => .var (.inr u)) ∈ M}
    have hN : N ∈ P.models := by
      intro r hr σ hb
      have := hM r hr (fun v => (σ v).subst fun u => .var (.inr u)) fun b hb' => by
        have := hb b hb'
        simpa only [N, Set.mem_ofPred_eq, atom_subst_subst] using this
      simpa only [N, Set.mem_ofPred_eq, atom_subst_subst] using this
    have := h N hN
    simpa only [N, Set.mem_ofPred_eq, toHerbrand_eq_relabel, subst_groundRelabel] using this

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
    have hq2 : (denote (s := .atom) (quote .atom (GroundAtom.relabel Var g))).subst queryConstants =
        GroundAtom.relabel (Var ⊕ Unit) g := by
      rw [hq]
      exact subst_groundRelabel g _
    have h2 := ground_entails_iff (⟨denote (s := .rule) '' (quote .rule '' P.rules)⟩ : Program L Var) g
    rw [← hq2] at h2
    exact h2.trans (Iff.of_eq (congrArg (fun Q : Program L Var => ∀ M ∈ Q.models, g.toHerbrand ∈ M) hP))

/-- Derivability over the extended universe. -/
inductive ExtendedDerives {L : Language.{u, u}} {Var : Type u} (R : Set (Rule L Var)) :
    Atom L (Var ⊕ Unit) → Prop
  | rule {r : Rule L Var} : r ∈ R → (σ : Var → L.Term (Var ⊕ Unit)) →
      (∀ b ∈ r.body, ExtendedDerives R (b.subst σ)) → ExtendedDerives R (r.head.subst σ)

/-- Entailment of a query is derivability of the query with its variables as constants. -/
theorem entails_iff_extendedDerives {L : Language.{u, u}} {Var : Type u}
    (T : Set (Closed (signature L Var) .rule)) (q : Closed (signature L Var) .atom) :
    (syntacticLogic L Var).Entails T q ↔
      ExtendedDerives (denote '' T) ((denote (s := .atom) q).subst queryConstants) := by
  constructor
  · intro h
    exact h {a | ExtendedDerives (denote '' T) a} fun r hr σ hb => ExtendedDerives.rule hr σ hb
  · intro h M hM
    generalize (denote (s := .atom) q).subst queryConstants = a at h
    induction h with
    | rule hr σ _ ih => exact hM _ hr σ ih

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
    (entailmentSystem L Var).Entails (⟨denote '' T⟩ : Program L Var) ((denote (s := .atom) q).subst σ) := by
  intro M hM
  let θ : Var ⊕ Unit → L.Term Unit := fun x => match x with
    | .inl v => (σ v).relabel Empty.elim
    | .inr _ => .var ()
  let E : Set (Atom L (Var ⊕ Unit)) := {a | a.subst θ ∈ M}
  have hE : E ∈ extendedModels (denote '' T) := by
    intro r hr τ hb
    have := hM r hr (fun v => (τ v).subst θ) fun b hb' => by
      simpa only [E, Set.mem_ofPred_eq, atom_subst_subst] using hb b hb'
    simpa only [E, Set.mem_ofPred_eq, atom_subst_subst] using this
  let a : Atom L Var := denote (s := .atom) q
  have h1 : a.subst queryConstants ∈ E := h E hE
  have h2 : (a.subst queryConstants).subst θ ∈ M := h1
  rw [atom_subst_subst] at h2
  change GroundAtom.toHerbrand (a.subst σ) ∈ M
  rw [toHerbrand_subst]
  exact h2

end Cslib.Logic.FirstOrderHorn
