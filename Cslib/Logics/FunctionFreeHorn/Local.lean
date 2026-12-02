/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Mathlib.Data.Set.Finite.Range

/-! # Function-free Horn programs as a syntactic logic

The syntax of function-free Horn programs has three sorts: terms, atoms and rules. Its constructors are the variables, the constants, a predicate applied to as many terms as its arity, and a rule with a head atom and `n` body atoms. Sentences are rules and queries are atoms. A theory is a finite set of safe rules; a rule with no body is an input fact.

A set of rules entails an atom, possibly with variables, if under every assignment of its variables in `Option Const` the atom is a member of every Herbrand model of the rules, where a Herbrand model is a set of ground atoms closed under the matches of each rule. The assignment `none` is an element named by no constant and occurring in no rule, and no ground atom mentions it; a query with a variable is therefore never entailed.

## Main definitions

- `signature`, `denote`, `syntacticLogic` : the presentation.
- `quoteTerm`, `quoteAtom`, `quoteRule` : the closed phrases of well-formed terms, atoms and rules.
- `ofEntailmentSystem` : `entailmentSystem` embeds in the presentation, input facts becoming rules with no body.

## Main statements

- `entails_iff_forall_instances` : a query is entailed iff, for every assignment in `Option Const`, it has a ground instance and that instance is entailed.
- `not_entails_of_mem_args_var` : a query with a variable is not entailed.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open Cslib.Logic

universe u

/-- The sorts of phrases of function-free Horn programs. -/
inductive PhraseSort where
  /-- Terms. -/
  | term
  /-- Atoms. -/
  | atom
  /-- Rules. -/
  | rule

/-- The constructors of function-free Horn programs over predicates `Pred`, variables `Var` and constants `Const`. -/
inductive Constructor (Pred Var Const : Type u) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The constant `c`. -/
  | const (c : Const)
  /-- The predicate `p` applied to terms. -/
  | atom (p : Pred)
  /-- The rule `head :- body₁, …, bodyₙ`. -/
  | rule (n : ℕ)

/-- The syntax of function-free Horn programs. The positions of an atom are the argument places of its predicate, and the positions of a rule are the head (`none`) and the body atoms (`some j`). -/
def signature (Pred Var Const : Type u) (arity : Pred → ℕ) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor Pred Var Const
  Position
    | .var _ => PEmpty
    | .const _ => PEmpty
    | .atom p => Fin (arity p)
    | .rule n => Option (Fin n)
  argSort
    | .var _, _ => .term
    | .const _, _ => .term
    | .atom _, _ => .term
    | .rule _, _ => .atom
  result
    | .var _ => .term
    | .const _ => .term
    | .atom _ => .atom
    | .rule _ => .rule

variable {Pred Var Const : Type u} {arity : Pred → ℕ}

/-- What a closed phrase of each sort denotes. -/
def Denotation (Pred Var Const : Type u) : PhraseSort → Type u
  | .term => Term Var Const
  | .atom => Atom Pred Var Const
  | .rule => Rule Pred Var Const

open scoped Classical in
/-- The term, atom or rule a closed phrase denotes. -/
noncomputable def denote {s : PhraseSort} (φ : Closed (signature Pred Var Const arity) s) :
    Denotation Pred Var Const s :=
  Phrase.fold (S := signature Pred Var Const arity) (X := Denotation Pred Var Const)
    (fun c => match c with
      | .var x => fun _ => Term.var x
      | .const k => fun _ => Term.const k
      | .atom p => fun args => ⟨p, List.ofFn args⟩
      | .rule _ => fun args => ⟨args none, Finset.univ.image fun j => args (some j)⟩) φ

/-- A set of ground atoms is closed under a rule: for every match of the body in the set, every ground atom matched by the head is in the set. -/
def ClosedUnder (M : Set (GroundAtom Pred Const)) (r : Rule Pred Var Const) : Prop :=
  ∀ σ : Var → Option Const, (∀ b ∈ r.body, ∃ g ∈ M, b.Matches σ g) →
    ∀ g, r.head.Matches σ g → g ∈ M

open scoped Classical in
/-- Function-free Horn logic as a syntactic logic. Sentences are rules and queries are atoms. A theory is a finite set of safe rules. A set of rules entails a query if under every assignment of the variables of the query in `Option Const` (where `none` is an element named by no constant) the query matches a member of every set of ground atoms that is closed under all the rules. -/
noncomputable def syntacticLogic (Pred Var Const : Type u) (arity : Pred → ℕ) : SyntacticLogic.{0, u} where
  signature := signature Pred Var Const arity
  sentence := .rule
  query := .atom
  IsTheory T := T.Finite ∧ ∀ φ ∈ T, (denote φ : Rule Pred Var Const).Safe
  Entails T q := ∀ M : Set (GroundAtom Pred Const), (∀ φ ∈ T, ClosedUnder M (denote φ)) →
    ∀ σ : Var → Option Const, ∃ g ∈ M, (denote q : Atom Pred Var Const).Matches σ g

/-! ### Closed phrases of well-formed syntax -/

/-- The closed phrase of a term. -/
def quoteTerm : Term Var Const → Closed (signature Pred Var Const arity) .term
  | .var x => Phrase.con (S := signature Pred Var Const arity) (Constructor.var x) fun p => p.elim
  | .const k => Phrase.con (S := signature Pred Var Const arity) (Constructor.const k) fun p => p.elim

/-- The closed phrase of an atom with the arity of its predicate. -/
def quoteAtom (a : Atom Pred Var Const) (h : a.WellFormed arity) :
    Closed (signature Pred Var Const arity) .atom :=
  Phrase.con (S := signature Pred Var Const arity) (Constructor.atom a.pred)
    fun i => quoteTerm (a.args.get (Fin.cast h.symm i))

/-- The closed phrase of a rule all of whose atoms have the arity of their predicate: the body atoms are listed in the order of `Finset.equivFin`. -/
noncomputable def quoteRule (r : Rule Pred Var Const) (h : r.WellFormed arity) :
    Closed (signature Pred Var Const arity) .rule :=
  Phrase.con (S := signature Pred Var Const arity) (Constructor.rule r.body.card) fun
    | none => quoteAtom r.head h.1
    | some j => quoteAtom (r.body.equivFin.symm j).1 (h.2 _ (r.body.equivFin.symm j).2)

theorem denote_quoteTerm (t : Term Var Const) :
    (denote (arity := arity) (quoteTerm (Pred := Pred) t) : Term Var Const) = t := by
  cases t <;> rfl

theorem denote_quoteAtom (a : Atom Pred Var Const) (h : a.WellFormed arity) :
    (denote (quoteAtom a h) : Atom Pred Var Const) = a := by
  obtain ⟨p, args⟩ := a
  change (⟨p, List.ofFn fun i => denote (arity := arity) (quoteTerm (Pred := Pred) (args.get (Fin.cast h.symm i)))⟩ :
    Atom Pred Var Const) = _
  have : (fun i : Fin (arity p) => (denote (arity := arity) (quoteTerm (Pred := Pred) (args.get (Fin.cast h.symm i)))
      : Term Var Const)) = fun i => args.get (Fin.cast h.symm i) :=
    funext fun i => denote_quoteTerm _
  rw [this]
  congr 1
  apply List.ext_get
  · simpa using h.symm
  · intro n h1 h2
    simp

open scoped Classical in
theorem denote_quoteRule (r : Rule Pred Var Const) (h : r.WellFormed arity) :
    (denote (quoteRule r h) : Rule Pred Var Const) = r := by
  obtain ⟨hd, body⟩ := r
  have key : (denote (quoteRule ⟨hd, body⟩ h) : Rule Pred Var Const) =
      ⟨denote (quoteAtom hd h.1), Finset.univ.image fun j : Fin body.card =>
        (denote (quoteAtom (body.equivFin.symm j).1 (h.2 _ (body.equivFin.symm j).2)) : Atom Pred Var Const)⟩ :=
    rfl
  rw [key, denote_quoteAtom]
  congr 1
  ext b
  constructor
  · intro hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    rw [denote_quoteAtom]
    exact (body.equivFin.symm j).2
  · intro hb
    refine Finset.mem_image.2 ⟨body.equivFin ⟨b, hb⟩, Finset.mem_univ _, ?_⟩
    rw [denote_quoteAtom]
    simp

/-! ### Queries and their instances -/

/-- The atom whose arguments are the constants of a ground atom. -/
def GroundAtom.toAtom (g : GroundAtom Pred Const) : Atom Pred Var Const :=
  ⟨g.pred, g.args.map Term.const⟩

theorem GroundAtom.toAtom_wellFormed {g : GroundAtom Pred Const} (h : g.WellFormed arity) :
    (g.toAtom (Var := Var)).WellFormed arity := by
  simpa [GroundAtom.toAtom, Atom.WellFormed, GroundAtom.WellFormed] using h

/-- An atom of constants matches exactly the ground atom it is made from, under every assignment. -/
theorem GroundAtom.matches_toAtom {g g' : GroundAtom Pred Const} (σ : Var → Option Const) :
    (g.toAtom (Var := Var)).Matches σ g' ↔ g' = g := by
  obtain ⟨p, as⟩ := g
  obtain ⟨p', as'⟩ := g'
  have hl : List.Forall₂ (Term.Denotes σ) (as.map (Term.const (Var := Var))) as' ↔ as = as' := by
    rw [List.forall₂_map_left_iff]
    simp only [Term.Denotes]
    rw [List.forall₂_eq_eq_eq]
  constructor
  · rintro ⟨hp, hargs⟩
    have h1 : p = p' := hp
    have h2 : as = as' := hl.1 hargs
    rw [h1, h2]
  · intro h
    have h1 : p' = p := congrArg GroundAtom.pred h
    have h2 : as' = as := congrArg GroundAtom.args h
    exact ⟨h1.symm, hl.2 h2.symm⟩

/-- A denoted atom has as many arguments as the arity of its predicate. -/
def Denotation.WellFormed (arity : Pred → ℕ) : (s : PhraseSort) → Denotation Pred Var Const s → Prop
  | .atom, a => Atom.WellFormed arity a
  | .term, _ => True
  | .rule, _ => True

theorem denote_wellFormed :
    ∀ {s : PhraseSort} (φ : Closed (signature Pred Var Const arity) s),
      Denotation.WellFormed arity s (denote φ)
  | _, .hole h => h.elim
  | _, .con (Constructor.var _) _ => trivial
  | _, .con (Constructor.const _) _ => trivial
  | _, .con (Constructor.rule _) _ => trivial
  | _, .con (Constructor.atom p) args => by
    classical
    exact List.length_ofFn

theorem denote_atom_wellFormed (q : Closed (signature Pred Var Const arity) .atom) :
    (denote q : Atom Pred Var Const).WellFormed arity :=
  denote_wellFormed q

theorem Term.denotes_unique {σ : Var → Option Const} :
    ∀ {t : Term Var Const} {c c' : Const}, t.Denotes σ c → t.Denotes σ c' → c = c'
  | .var _, _, _, h, h' => Option.some.inj (h.symm.trans h')
  | .const _, _, _, h, h' => h.symm.trans h'

theorem Atom.Matches.unique {σ : Var → Option Const} {a : Atom Pred Var Const}
    {g g' : GroundAtom Pred Const} (h : a.Matches σ g) (h' : a.Matches σ g') : g = g' := by
  obtain ⟨hp, hargs⟩ := h
  obtain ⟨hp', hargs'⟩ := h'
  have key : ∀ (l : List (Term Var Const)) (m m' : List Const), List.Forall₂ (Term.Denotes σ) l m →
      List.Forall₂ (Term.Denotes σ) l m' → m = m' := by
    intro l
    induction l with
    | nil =>
      intro m m' h1 h2
      rw [List.forall₂_nil_left_iff.1 h1, List.forall₂_nil_left_iff.1 h2]
    | cons t ts ih =>
      intro m m' h1 h2
      obtain ⟨c, cs, hc, hcs, rfl⟩ := List.forall₂_cons_left_iff.1 h1
      obtain ⟨c', cs', hc', hcs', rfl⟩ := List.forall₂_cons_left_iff.1 h2
      rw [Term.denotes_unique hc hc', ih _ _ hcs hcs']
  cases g
  cases g'
  simp only [GroundAtom.mk.injEq]
  exact ⟨hp.symm.trans hp', key _ _ _ hargs hargs'⟩

/-- Entailment of a query is entailment, for every assignment in `Option Const`, of the ground atom the assignment gives the query; an assignment gives none if it sends a variable of the query to `none`. -/
theorem entails_iff_forall_instances (T : Set (Closed (signature Pred Var Const arity) .rule))
    (q : Closed (signature Pred Var Const arity) .atom) :
    (syntacticLogic Pred Var Const arity).Entails T q ↔
      ∀ σ : Var → Option Const, ∃ (g : GroundAtom Pred Const) (h : (denote q : Atom Pred Var Const).Matches σ g),
        (syntacticLogic Pred Var Const arity).Entails T
          (quoteAtom (g.toAtom (Var := Var)) (GroundAtom.toAtom_wellFormed (by
            obtain ⟨hp, hargs⟩ := h
            have := denote_atom_wellFormed q
            unfold GroundAtom.WellFormed
            rw [← hp, ← hargs.length_eq]
            exact this))) := by
  constructor
  · intro h σ
    obtain ⟨g, -, hm⟩ := h Set.univ (fun _ _ _ _ _ _ => Set.mem_univ _) σ
    refine ⟨g, hm, fun M hM σ' => ?_⟩
    obtain ⟨g', hg', hm'⟩ := h M hM σ
    refine ⟨g, ?_, by rw [denote_quoteAtom]; exact (GroundAtom.matches_toAtom σ').2 rfl⟩
    rwa [hm.unique hm']
  · intro h M hM σ
    obtain ⟨g, hm, he⟩ := h σ
    obtain ⟨g', hg', hm'⟩ := he M hM (fun _ => none)
    rw [denote_quoteAtom] at hm'
    exact ⟨g, (GroundAtom.matches_toAtom _).1 hm' ▸ hg', hm⟩

/-- A query with a variable argument is not entailed: assigning `none` to the variable gives no ground instance. -/
theorem not_entails_of_mem_args_var (T : Set (Closed (signature Pred Var Const arity) .rule))
    (q : Closed (signature Pred Var Const arity) .atom) {x : Var}
    (hx : Term.var x ∈ (denote q : Atom Pred Var Const).args) :
    ¬ (syntacticLogic Pred Var Const arity).Entails T q := by
  intro h
  obtain ⟨g, -, -, hargs⟩ := h Set.univ (fun _ _ _ _ _ _ => Set.mem_univ _) (fun _ => none)
  have key : ∀ (l : List (Term Var Const)) (m : List Const),
      List.Forall₂ (Term.Denotes fun _ : Var => (none : Option Const)) l m →
      Term.var x ∉ l := by
    intro l m hl
    induction hl with
    | nil => simp
    | cons ht _ ih =>
      intro hmem
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact absurd ht (by simp [Term.Denotes])
      · exact ih hmem
  exact key _ _ hargs hx

/-! ### The embedding of `entailmentSystem` -/

/-- The input fact as a rule with no body. -/
def GroundAtom.toRule (g : GroundAtom Pred Const) : Rule Pred Var Const :=
  ⟨g.toAtom, ∅⟩

theorem GroundAtom.toRule_wellFormed {g : GroundAtom Pred Const} (h : g.WellFormed arity) :
    (g.toRule (Var := Var)).WellFormed arity :=
  ⟨GroundAtom.toAtom_wellFormed h, fun _ hb => absurd hb (Finset.notMem_empty _)⟩

theorem GroundAtom.toRule_safe [DecidableEq Var] [DecidableEq Const] (g : GroundAtom Pred Const) :
    (g.toRule (Var := Var)).Safe := by
  intro x hx
  simp [GroundAtom.toRule, GroundAtom.toAtom, Atom.vars, Term.vars] at hx

section

variable [DecidableEq Var] [DecidableEq Const]

/-- The rules of the program of a theory together with its input facts as rules with no body. -/
def Theory.rules (T : Theory arity Var Const) : Set (Rule Pred Var Const) :=
  ↑T.program.rules ∪ GroundAtom.toRule '' ↑T.facts

theorem Theory.finite_rules (T : Theory arity Var Const) : T.rules.Finite :=
  (T.program.rules.finite_toSet).union (T.facts.finite_toSet.image _)

theorem Theory.wellFormed_of_mem_rules (T : Theory arity Var Const) {r : Rule Pred Var Const}
    (hr : r ∈ T.rules) : r.WellFormed arity := by
  rcases hr with h | ⟨g, hg, rfl⟩
  · exact T.wellFormed r h
  · exact GroundAtom.toRule_wellFormed (T.factsWellFormed g hg)

/-- The closed phrases of the rules of a theory. -/
noncomputable def Theory.phrases (T : Theory arity Var Const) :
    Set (Closed (signature Pred Var Const arity) .rule) :=
  Set.range fun r : T.rules => quoteRule r.1 (T.wellFormed_of_mem_rules r.2)

theorem Theory.finite_phrases (T : Theory arity Var Const) : T.phrases.Finite := by
  have := T.finite_rules.to_subtype
  show (Set.range _).Finite
  exact Set.toFinite _

theorem Theory.mem_phrases (T : Theory arity Var Const) (φ : Closed (signature Pred Var Const arity) .rule) :
    φ ∈ T.phrases ↔ ∃ r ∈ T.rules, ∃ h : r.WellFormed arity, φ = quoteRule r h :=
  ⟨fun ⟨r, hr⟩ => ⟨r.1, r.2, T.wellFormed_of_mem_rules r.2, hr.symm⟩,
    fun ⟨r, hr, _, e⟩ => ⟨⟨r, hr⟩, e.symm⟩⟩

theorem Theory.closedUnder_phrases_iff (T : Theory arity Var Const) (M : Set (GroundAtom Pred Const)) :
    (∀ φ ∈ T.phrases, ClosedUnder M (denote φ : Rule Pred Var Const)) ↔
      M ∈ T.program.matchModels ∧ ↑T.facts ⊆ M := by
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun g hg => ?_⟩
    · have := h _ ((T.mem_phrases _).2 ⟨r, Or.inl hr, T.wellFormed r hr, rfl⟩)
      rw [denote_quoteRule] at this
      exact this
    · have := h _ ((T.mem_phrases _).2 ⟨g.toRule, Or.inr ⟨g, hg, rfl⟩,
        GroundAtom.toRule_wellFormed (T.factsWellFormed g hg), rfl⟩)
      rw [denote_quoteRule] at this
      exact this (fun _ => none) (fun b hb => absurd hb (Finset.notMem_empty _)) g
        ((GroundAtom.matches_toAtom _).2 rfl)
  · rintro ⟨hM, hX⟩ φ hφ
    obtain ⟨r, hr, hwf, rfl⟩ := (T.mem_phrases φ).1 hφ
    rw [denote_quoteRule]
    rcases hr with hr | ⟨g, hg, rfl⟩
    · exact hM r hr
    · intro σ _ g' hm
      exact (GroundAtom.matches_toAtom σ).1 hm ▸ hX hg

theorem Theory.safe_phrases (T : Theory arity Var Const) :
    ∀ φ ∈ T.phrases, (denote φ : Rule Pred Var Const).Safe := by
  intro φ hφ
  obtain ⟨r, hr, hwf, rfl⟩ := (T.mem_phrases φ).1 hφ
  rw [denote_quoteRule]
  rcases hr with hr | ⟨g, hg, rfl⟩
  · convert T.safe r hr
  · convert GroundAtom.toRule_safe g

open scoped Classical in
/-- Function-free Horn logic embeds in its presentation: a theory becomes the phrases of its rules and of its input facts as rules with no body, and a ground atom becomes the phrase of the atom of its constants. -/
noncomputable def ofEntailmentSystem (arity : Pred → ℕ) (Var Const : Type u) [DecidableEq Var]
    [DecidableEq Const] :
    (entailmentSystem arity Var Const).ConservativeTranslation
      (syntacticLogic Pred Var Const arity).toEntailmentSystem where
  onTheory T := ⟨T.phrases, T.finite_phrases, fun φ hφ => by
      have e1 := Subsingleton.elim ‹DecidableEq Var› (fun a b => Classical.propDecidable (a = b))
      have e2 := Subsingleton.elim ‹DecidableEq Const› (fun a b => Classical.propDecidable (a = b))
      have := T.safe_phrases φ hφ
      rwa [e1, e2] at this⟩
  onQuery q := quoteAtom q.1.toAtom (GroundAtom.toAtom_wellFormed q.2)
  entails_iff T q := by
    change (∀ M, (∀ φ ∈ T.phrases, ClosedUnder M (denote φ : Rule Pred Var Const)) →
        ∀ σ, ∃ g ∈ M, (denote (quoteAtom q.1.toAtom _) : Atom Pred Var Const).Matches σ g) ↔
      ∀ M ∈ T.program.matchModels, ↑T.facts ⊆ M → q.1 ∈ M
    simp only [T.closedUnder_phrases_iff, denote_quoteAtom, GroundAtom.matches_toAtom]
    constructor
    · intro h M hM hX
      obtain ⟨g, hg, rfl⟩ := h M ⟨hM, hX⟩ (fun _ => none)
      exact hg
    · rintro h M ⟨hM, hX⟩ σ
      exact ⟨q.1, h M hM hX, rfl⟩

end

end Cslib.Logic.FunctionFreeHorn
