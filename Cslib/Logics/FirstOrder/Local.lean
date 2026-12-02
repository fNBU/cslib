/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.LocalEmbedding
public import Cslib.Logics.FirstOrder.Modulo

/-! # First-order logic, and first-order logic modulo theories, as syntactic logics

The syntax of first-order logic with equality over a language `L` and variable names `Var` has three sorts: terms, formulas and axioms. An axiom asserts one formula. Its constructors are the variables, the function symbols and relation symbols of `L`, equality of two terms, falsity, implication, and a quantifier for each variable name. Sentences are axioms and queries are formulas. A formula with free variables is read as its universal closure: a structure satisfies it when it holds under every assignment of the variables.

Entailment is evaluated directly on the named syntax: a set of axioms entails a formula if every nonempty structure in which each asserted formula holds under every assignment satisfies the formula under every assignment. Every set of axioms is a theory.

First-order logic modulo theories is the same syntax over `L.sum L'`, with entailment restricted to the structures whose `L`-part satisfies the class `K`.

## Main definitions

- `FirstOrderLogic.signature`, `FirstOrderLogic.denote`, `FirstOrderLogic.syntacticLogic` : the presentation.
- `FirstOrderLogic.ofFirstOrder` : the relation to `firstOrderEntailmentSystem`, a conservative translation, for infinite `Var`.
- `Modulo.syntacticLogic` : the presentation modulo theories.
- `Modulo.ofModulo` : the relation to `moduloEntailmentSystem`, a conservative translation, for infinite `Var`.
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u v w x

namespace FirstOrderLogic

/-- The sorts of phrases of first-order logic. -/
inductive PhraseSort where
  /-- Terms. -/
  | term
  /-- Formulas. -/
  | formula
  /-- Axioms: a formula asserted as a sentence of a theory. -/
  | «axiom»

/-- The constructors of first-order logic over `L` with variable names `Var`. -/
inductive Constructor (L : Language.{u, v}) (Var : Type w) where
  /-- The variable `x`. -/
  | var (x : Var)
  /-- The function symbol `f` applied to `n` terms. -/
  | func {n : ℕ} (f : L.Functions n)
  /-- The relation symbol `R` applied to `n` terms. -/
  | rel {n : ℕ} (R : L.Relations n)
  /-- Equality of two terms. -/
  | equal
  /-- Falsity. -/
  | falsum
  /-- Implication of two formulas. -/
  | imp
  /-- Universal quantification over the name `x`. -/
  | all (x : Var)
  /-- The axiom asserting a formula. -/
  | «axiom»

/-- The syntax of first-order logic. The positions of an equality are its two sides; those of an implication are its premise (`false`) and conclusion (`true`); a quantifier has one position, its body. -/
def signature (L : Language.{u, v}) (Var : Type w) : Signature where
  Sorts := PhraseSort
  Constructor := Constructor L Var
  Position
    | .var _ => PEmpty
    | .func (n := n) _ => Fin n
    | .rel (n := n) _ => Fin n
    | .equal => Bool
    | .falsum => PEmpty
    | .imp => Bool
    | .all _ => Unit
    | .«axiom» => Unit
  argSort
    | .var _, _ => .term
    | .func _, _ => .term
    | .rel _, _ => .term
    | .equal, _ => .term
    | .falsum, _ => .formula
    | .imp, _ => .formula
    | .all _, _ => .formula
    | .«axiom», _ => .formula
  result
    | .var _ => .term
    | .func _ => .term
    | .rel _ => .formula
    | .equal => .formula
    | .falsum => .formula
    | .imp => .formula
    | .all _ => .formula
    | .«axiom» => .«axiom»

/-- What a phrase of each sort denotes in a structure `M`: a term is a function from assignments to elements, a formula is a predicate on assignments. -/
def Denotation (Var : Type w) (M : Type x) : PhraseSort → Type (max w x)
  | .term => (Var → M) → M
  | .formula => (Var → M) → Prop
  | .«axiom» => (Var → M) → Prop

open Classical in
/-- Evaluate a closed phrase in `M`, updating assignments classically. The quantifier `all x` ranges over the assignments that differ from the current one at most at `x`. -/
def denote {L : Language.{u, v}} {Var : Type w} (M : Type x) [L.Structure M]
    {s : PhraseSort} (φ : Closed (signature L Var) s) : Denotation Var M s :=
  Phrase.fold (S := signature L Var) (X := Denotation Var M)
    (fun c => match c with
      | .var x => fun _ v => v x
      | .func f => fun args v => Structure.funMap f fun i => args i v
      | .rel R => fun args v => Structure.RelMap R fun i => args i v
      | .equal => fun args v => args false v = args true v
      | .falsum => fun _ _ => False
      | .imp => fun args v => args false v → args true v
      | .all x => fun args v => ∀ a : M, args () (Function.update v x a)
      | .«axiom» => fun args => args ()) φ

/-- First-order logic as a syntactic logic: every set of axioms is a theory, and a set of axioms entails a formula if the formula holds under every assignment in every nonempty `L`-structure in which all the asserted formulas hold under every assignment. -/
def syntacticLogic (L : Language.{u, u}) (Var : Type u) : SyntacticLogic.{0, u} where
  signature := signature L Var
  sentence := .«axiom»
  query := .formula
  IsTheory _ := True
  Entails T q := ∀ (M : Type u) [L.Structure M] [Nonempty M],
    (∀ φ ∈ T, ∀ v, denote M φ v) → ∀ v, denote M q v

/-- The closed term for a term whose variables are the bound variables `Fin n`; the bound variable `i` is named `names i`. -/
def quoteTerm {L : Language.{u, v}} {Var : Type w} (names : ℕ → Var) {n : ℕ} :
    L.Term (Empty ⊕ Fin n) → Closed (signature L Var) .term
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => Phrase.con (S := signature L Var) (Constructor.var (names i)) fun p => p.elim
  | .func f ts => Phrase.con (S := signature L Var) (Constructor.func f) fun i => quoteTerm names (ts i)

/-- The closed formula for a formula with `n` bound variables, in which the quantifier that binds the variable with index `n` is named `names n`. -/
def quoteFormula {L : Language.{u, v}} {Var : Type w} (names : ℕ → Var) :
    {n : ℕ} → L.BoundedFormula Empty n → Closed (signature L Var) .formula
  | _, .falsum => Phrase.con (S := signature L Var) Constructor.falsum fun p => p.elim
  | _, .equal t₁ t₂ => Phrase.con (S := signature L Var) Constructor.equal fun b =>
      match b with
      | false => quoteTerm names t₁
      | true => quoteTerm names t₂
  | _, .rel R ts => Phrase.con (S := signature L Var) (Constructor.rel R) fun i => quoteTerm names (ts i)
  | _, .imp φ ψ => Phrase.con (S := signature L Var) Constructor.imp fun b =>
      match b with
      | false => quoteFormula names φ
      | true => quoteFormula names ψ
  | n, .all φ => Phrase.con (S := signature L Var) (Constructor.all (names n)) fun _ => quoteFormula names φ

theorem denote_quoteTerm {L : Language.{u, v}} {Var : Type w} {M : Type x} [L.Structure M] (names : ℕ → Var)
    (w : Empty → M) {n : ℕ} (v : Var → M) :
    ∀ t : L.Term (Empty ⊕ Fin n),
      denote M (quoteTerm names t) v = t.realize (Sum.elim w fun i : Fin n => v (names i))
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr _) => rfl
  | .func f ts => by
    change Structure.funMap f _ = Structure.funMap f _
    congr 1
    funext i
    exact denote_quoteTerm names w v (ts i)

open Classical in
theorem denote_quoteFormula {L : Language.{u, v}} {Var : Type w} {M : Type x} [L.Structure M] (names : ℕ → Var)
    (hnames : Function.Injective names) (w : Empty → M) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Var → M),
      denote M (quoteFormula names φ) v ↔ φ.Realize w fun i : Fin n => v (names i)
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, v => by
    change denote M (quoteTerm names t₁) v = denote M (quoteTerm names t₂) v ↔ _
    rw [denote_quoteTerm names w v, denote_quoteTerm names w v]
    rfl
  | _, .rel R ts, v => by
    change Structure.RelMap R _ ↔ Structure.RelMap R _
    refine iff_of_eq (congrArg _ ?_)
    funext i
    exact denote_quoteTerm names w v (ts i)
  | _, .imp φ ψ, v => by
    change (denote M (quoteFormula names φ) v → denote M (quoteFormula names ψ) v) ↔ _
    rw [denote_quoteFormula names hnames w φ v, denote_quoteFormula names hnames w ψ v]
    rfl
  | n, .all φ, v => by
    change (∀ a : M, denote M (quoteFormula names φ) (Function.update v (names n) a)) ↔ _
    refine forall_congr' fun a => ?_
    rw [denote_quoteFormula names hnames w φ]
    have : (fun i : Fin (n + 1) => Function.update v (names n) a (names i)) =
        Fin.snoc (fun i : Fin n => v (names i)) a := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [Function.update_of_ne (fun h => j.isLt.ne (hnames h))]
    rw [this]

/-- The axiom asserting the quotation of a sentence. -/
def quoteAxiom {L : Language.{u, v}} {Var : Type w} (names : ℕ → Var) (ψ : L.Sentence) :
    Closed (signature L Var) .«axiom» :=
  Phrase.con (S := signature L Var) Constructor.«axiom» fun _ => quoteFormula names ψ

open Classical in
theorem denote_quoteAxiom_iff {L : Language.{u, v}} {Var : Type w} {M : Type x} [L.Structure M]
    (names : ℕ → Var) (hnames : Function.Injective names) (ψ : L.Sentence) (v : Var → M) :
    denote M (quoteAxiom names ψ) v ↔ M ⊨ ψ := by
  change denote M (quoteFormula names ψ) v ↔ _
  refine (denote_quoteFormula names hnames default ψ v).trans ?_
  rw [Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

open Classical in
theorem model_iff_denote_quoteAxiom {L : Language.{u, v}} {Var : Type w} {M : Type x} [L.Structure M] [Nonempty M]
    (names : ℕ → Var) (hnames : Function.Injective names) (T : L.Theory) :
    M ⊨ T ↔ ∀ ψ ∈ T, ∀ v, denote M (quoteAxiom names ψ) v := by
  rw [Theory.model_iff]
  refine forall₂_congr fun ψ _ => ?_
  exact ⟨fun h v => (denote_quoteAxiom_iff names hnames ψ v).2 h,
    fun h => (denote_quoteAxiom_iff names hnames ψ fun _ => Classical.arbitrary M).1 (h _)⟩

/-- First-order logic over `L` is related to its presentation by named variables, provided `Var` is infinite. A sentence with de Bruijn bound variables is quoted with names: the quantifier that binds the variable with index `n` is named `i n`, for a fixed injection `i : ℕ → Var`. A theory is translated to the axioms asserting the quotations of its sentences. -/
noncomputable def ofFirstOrder (L : Language.{u, u}) (Var : Type u) [Infinite Var] :
    (firstOrderEntailmentSystem L).ConservativeTranslation
      (syntacticLogic L Var).toEntailmentSystem where
  onTheory T := ⟨quoteAxiom (Infinite.natEmbedding Var) '' T, trivial⟩
  onQuery φ := quoteFormula (Infinite.natEmbedding Var) φ
  entails_iff T φ := by
    have hi := (Infinite.natEmbedding Var).injective
    change (∀ (M : Type u) [L.Structure M] [Nonempty M],
      (∀ ψ ∈ quoteAxiom (Infinite.natEmbedding Var) '' (T : Set L.Sentence), ∀ v, denote M ψ v) →
        ∀ v, denote M (quoteFormula (Infinite.natEmbedding Var) φ) v) ↔ T ⊨ᵇ φ
    constructor
    · intro H N v xs
      have := N.nonempty'
      let : L.Structure N.Carrier := N.struc
      have hT := (model_iff_denote_quoteAxiom (Infinite.natEmbedding Var) hi T).1 N.is_model
      have h := H N.Carrier (Set.forall_mem_image.2 hT) fun _ => Classical.arbitrary N.Carrier
      have h' := (denote_quoteAxiom_iff (Infinite.natEmbedding Var) hi φ _).1 h
      rw [Subsingleton.elim v default, Subsingleton.elim xs default]
      exact h'
    · intro h M _ _ hT v
      have hM : M ⊨ T := (model_iff_denote_quoteAxiom (Infinite.natEmbedding Var) hi T).2
        (Set.forall_mem_image.1 hT)
      exact (denote_quoteAxiom_iff (Infinite.natEmbedding Var) hi φ v).2 (h.realize_sentence M)

end FirstOrderLogic

namespace Modulo

open FirstOrderLogic

/-- First-order logic modulo theories: the syntax of `FirstOrderLogic.syntacticLogic` over `L.sum L'`, with entailment over the nonempty structures for both languages whose `L`-part is in the class `K`. -/
def syntacticLogic (L : Language.{v, w}) (L' : Language.{x, u})
    (K : ∀ (M : Type (max v w x u)) [L.Structure M], Prop) (Var : Type u) :
    SyntacticLogic.{0, max u v w x} where
  signature := FirstOrderLogic.signature (L.sum L') Var
  sentence := .«axiom»
  query := .formula
  IsTheory _ := True
  Entails T q := ∀ (M : Type (max v w x u)) [L.Structure M] [L'.Structure M] [Nonempty M], K M →
    letI : (L.sum L').Structure M := Language.sumStructure L L' M
    (∀ φ ∈ T, ∀ v, denote M φ v) → ∀ v, denote M q v

/-- First-order logic modulo theories over `L.sum L'` is related to its presentation by named variables, provided `Var` is infinite, as `FirstOrderLogic.ofFirstOrder`. -/
noncomputable def ofModulo (L : Language.{v, w}) (L' : Language.{x, u})
    (K : ∀ (M : Type (max v w x u)) [L.Structure M], Prop) (Var : Type u) [Infinite Var] :
    (moduloEntailmentSystem L L' K).ConservativeTranslation
      (syntacticLogic L L' K Var).toEntailmentSystem where
  onTheory T := ⟨quoteAxiom (Infinite.natEmbedding Var) '' T, trivial⟩
  onQuery φ := quoteFormula (Infinite.natEmbedding Var) φ
  entails_iff T φ := by
    have hi := (Infinite.natEmbedding Var).injective
    change (∀ (M : Type (max v w x u)) [L.Structure M] [L'.Structure M] [Nonempty M], K M →
      letI : (L.sum L').Structure M := Language.sumStructure L L' M
      (∀ ψ ∈ quoteAxiom (Infinite.natEmbedding Var) '' (T : Set (L.sum L').Sentence), ∀ v, denote M ψ v) →
        ∀ v, denote M (quoteFormula (Infinite.natEmbedding Var) φ) v) ↔
      ∀ (M : Type (max v w x u)) [L.Structure M] [L'.Structure M] [Nonempty M], K M → M ⊨ T → M ⊨ φ
    refine forall_congr' fun M => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    let : (L.sum L').Structure M := Language.sumStructure L L' M
    constructor
    · intro H hT
      have h := H (Set.forall_mem_image.2
        ((model_iff_denote_quoteAxiom (Infinite.natEmbedding Var) hi T).1 hT))
        fun _ => Classical.arbitrary M
      exact (denote_quoteAxiom_iff (Infinite.natEmbedding Var) hi φ _).1 h
    · intro H hT v
      exact (denote_quoteAxiom_iff (Infinite.natEmbedding Var) hi φ v).2
        (H ((model_iff_denote_quoteAxiom (Infinite.natEmbedding Var) hi T).2
          (Set.forall_mem_image.1 hT)))

end Modulo

end Cslib.Logic
