/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Cslib.Foundations.Logic.Phrase
public import Mathlib.Data.Set.Finite.Basic

/-! # Local embeddings between logics

An embedding of consequence systems may translate a theory by any function, so it can look at the
whole theory. A *local* embedding translates syntax constructor by constructor: each constructor
of the source becomes a fixed phrase of the target with one hole per argument, and a theory is
translated one sentence at a time. This is macro-expressibility in the sense of Felleisen, "On the
expressive power of programming languages" (1991), with entailment in place of termination.

## Main definitions

- `Translation` : a map on sorts and a template for each constructor; `Translation.apply`,
  `Translation.id`, `Translation.comp`.
- `SyntacticLogic` : a signature, a sort of sentences, a sort of queries, which sets of sentences
  are theories, and entailment.
- `LocalEmbedding` : a translation that preserves and reflects entailment; `LocalEmbedding.refl`,
  `LocalEmbedding.trans`.
- `SyntacticLogic.Indistinguishable` : phrases that no context separates.
- `SyntacticLogic.Monotone`, `SyntacticLogic.Compact` : properties that transfer backwards along
  local embeddings.

## Main statements

- `Translation.fold_apply` : translation commutes with evaluation in algebras.
- `Translation.comp_apply` : translating along a composition is translating twice.
- `LocalEmbedding.indistinguishable_of_retraction` : if the constructors that `B` adds to `A` can
  be eliminated by a local embedding back into `A`, then phrases of `A` that no context of `A`
  separates are not separated by any context of `B`. The contrapositive proves that a constructor
  is not locally expressible.
- `LocalEmbedding.monotone`, `LocalEmbedding.compact`.

## Design holes

- `Translation.Uniform` : a translation should treat the constructors that differ only in a symbol
  (a predicate symbol, a variable name) alike. The definition is not designed.
-/

@[expose] public section

namespace Cslib.Logic

universe u v w w' x y x' y'

/-- A translation of syntax: a map on sorts, and for each constructor of `A` a template, which is
a phrase of `B` whose holes are argument positions of the constructor of the matching sort. -/
structure Translation (A : Signature.{u, v}) (B : Signature.{w, w'}) where
  /-- The sort of the translation of a phrase of each sort. -/
  onSort : A.Sorts → B.Sorts
  /-- The template of a constructor. -/
  template : ∀ c : A.Constructor,
    Phrase B (fun t => {p : A.Position c // onSort (A.argSort c p) = t}) (onSort (A.result c))

namespace Translation

variable {A : Signature.{u, v}} {B : Signature.{w, w'}}

/-- Translate a closed phrase: replace each constructor by its template and fill the holes with
the translations of the arguments. -/
def apply (τ : Translation A B) : {s : A.Sorts} → Closed A s → Closed B (τ.onSort s)
  | _, .hole h => h.elim
  | _, .con c args => (τ.template c).bind fun _ i => (τ.apply (args i.1)).castSort i.2

@[simp]
theorem apply_con (τ : Translation A B) (c : A.Constructor)
    (args : ∀ p : A.Position c, Closed A (A.argSort c p)) :
    τ.apply (.con c args) =
      (τ.template c).bind fun _ i => (τ.apply (args i.1)).castSort i.2 := by
  sorry

/-- Translate a closed phrase of sort `s` and read the result at the sort `t` that `s` is
translated to. -/
def applyCast (τ : Translation A B) {s : A.Sorts} {t : B.Sorts} (h : τ.onSort s = t)
    (φ : Closed A s) : Closed B t :=
  (τ.apply φ).castSort h

/-- Translation commutes with evaluation: if a map `h` between the carriers of an algebra of `A`
and an algebra of `B` sends each operation of `A` to the evaluation of its template, then
evaluating the translation of a phrase is `h` of evaluating the phrase. -/
theorem fold_apply (τ : Translation A B) {X : A.Sorts → Sort x} {Y : B.Sorts → Sort y}
    (algA : ∀ c : A.Constructor, (∀ p : A.Position c, X (A.argSort c p)) → X (A.result c))
    (algB : ∀ c : B.Constructor, (∀ p : B.Position c, Y (B.argSort c p)) → Y (B.result c))
    (h : ∀ s, X s → Y (τ.onSort s))
    (hc : ∀ (c : A.Constructor) (args : ∀ p : A.Position c, X (A.argSort c p)),
      h _ (algA c args) =
        (τ.template c).foldWith algB fun _ i => cast (congrArg Y i.2) (h _ (args i.1)))
    {s : A.Sorts} (φ : Closed A s) : (τ.apply φ).fold algB = h s (φ.fold algA) := by
  sorry

/-- Translate a phrase with holes. A hole of sort `s'` becomes a hole of every sort that `s'` is
translated to. -/
def applyOpen (τ : Translation A B) {H : A.Sorts → Type x} : {s : A.Sorts} → Phrase A H s →
    Phrase B (fun t => {h : Σ s', H s' // τ.onSort h.1 = t}) (τ.onSort s)
  | _, .hole h => .hole ⟨⟨_, h⟩, rfl⟩
  | _, .con c args => (τ.template c).bind fun _ i => (τ.applyOpen (args i.1)).castSort i.2

/-- The identity translation: each constructor is its own template. -/
def id (A : Signature.{u, v}) : Translation A A where
  onSort s := s
  template c := .con c fun p => .hole ⟨p, rfl⟩

@[simp]
theorem id_apply {s : A.Sorts} (φ : Closed A s) : (Translation.id A).apply φ = φ := by
  sorry

/-- Composition of translations: the template of a constructor is the translation of its
template. -/
def comp {C : Signature.{x, y}} (τ : Translation A B) (ρ : Translation B C) : Translation A C where
  onSort s := ρ.onSort (τ.onSort s)
  template c := (ρ.applyOpen (τ.template c)).mapHoles fun _ h =>
    ⟨h.1.2.1, (congrArg ρ.onSort h.1.2.2).trans h.2⟩

/-- Translating along a composition is translating twice. -/
theorem comp_apply {C : Signature.{x, y}} (τ : Translation A B) (ρ : Translation B C)
    {s : A.Sorts} (φ : Closed A s) : (τ.comp ρ).apply φ = ρ.apply (τ.apply φ) := by
  sorry

/-- The translation treats alike the constructors that differ only in a symbol. Not designed. -/
def Uniform (_τ : Translation A B) : Prop :=
  sorry

end Translation

/-- A logic presented by its syntax: closed phrases of one sort are the sentences, closed phrases
of another are the queries, and a theory is a set of sentences that the logic admits (for example
every set, or every finite set). -/
structure SyntacticLogic where
  /-- The syntax. -/
  signature : Signature.{u, v}
  /-- The sort of sentences (rules, axioms). -/
  sentence : signature.Sorts
  /-- The sort of queries. -/
  query : signature.Sorts
  /-- The sets of sentences that are theories of the logic. -/
  IsTheory : Set (Closed signature sentence) → Prop
  /-- `Entails T q`: the set of sentences `T` entails the query `q`. It is read only when `T` is
  a theory. -/
  Entails : Set (Closed signature sentence) → Closed signature query → Prop

namespace SyntacticLogic

/-- The consequence system of a syntactic logic. -/
def toConsequenceSystem (A : SyntacticLogic.{u, v}) : ConsequenceSystem where
  Theory := {T : Set (Closed A.signature A.sentence) // A.IsTheory T}
  Query := Closed A.signature A.query
  Entails T q := A.Entails T.1 q

/-- Adding sentences to a theory does not remove consequences. -/
def Monotone (A : SyntacticLogic.{u, v}) : Prop :=
  ∀ T T' q, A.IsTheory T → A.IsTheory T' → T ⊆ T' → A.Entails T q → A.Entails T' q

/-- Every consequence of a theory is a consequence of a finite theory contained in it. -/
def Compact (A : SyntacticLogic.{u, v}) : Prop :=
  ∀ T q, A.IsTheory T → A.Entails T q → ∃ F ⊆ T, F.Finite ∧ A.IsTheory F ∧ A.Entails F q

end SyntacticLogic

/-- No context of `A` separates `φ` from `ψ`: exchanging them inside a sentence of a theory, or
inside a query, never changes whether the theory entails the query. -/
def SyntacticLogic.Indistinguishable (A : SyntacticLogic.{u, v}) {s : A.signature.Sorts}
    (φ ψ : Closed A.signature s) : Prop :=
  (∀ (C : Context A.signature s A.sentence) T q,
      A.IsTheory (insert (C.fill φ) T) → A.IsTheory (insert (C.fill ψ) T) →
        (A.Entails (insert (C.fill φ) T) q ↔ A.Entails (insert (C.fill ψ) T) q)) ∧
    ∀ (D : Context A.signature s A.query) T, A.IsTheory T →
      (A.Entails T (D.fill φ) ↔ A.Entails T (D.fill ψ))

/-- A local embedding: a translation of syntax that sends sentences to sentences and queries to
queries and theories to theories, such that a theory entails a query exactly when the
sentence-by-sentence translation of the theory entails the translation of the query. -/
structure LocalEmbedding (A : SyntacticLogic.{u, v}) (B : SyntacticLogic.{w, w'}) where
  /-- The translation of syntax. -/
  translation : Translation A.signature B.signature
  /-- Sentences are translated to sentences. -/
  onSort_sentence : translation.onSort A.sentence = B.sentence
  /-- Queries are translated to queries. -/
  onSort_query : translation.onSort A.query = B.query
  /-- The translation of a theory is a theory. -/
  isTheory_image : ∀ T, A.IsTheory T →
    B.IsTheory (translation.applyCast onSort_sentence '' T)
  /-- Entailment is preserved and reflected. -/
  entails_iff : ∀ T q, A.IsTheory T →
    (B.Entails (translation.applyCast onSort_sentence '' T)
      (translation.applyCast onSort_query q) ↔ A.Entails T q)

namespace LocalEmbedding

variable {A : SyntacticLogic.{u, v}} {B : SyntacticLogic.{w, w'}}

/-- The translation of a sentence. -/
def onSentence (e : LocalEmbedding A B) :
    Closed A.signature A.sentence → Closed B.signature B.sentence :=
  e.translation.applyCast e.onSort_sentence

/-- The translation of a query. -/
def onQuery (e : LocalEmbedding A B) : Closed A.signature A.query → Closed B.signature B.query :=
  e.translation.applyCast e.onSort_query

/-- A local embedding is an embedding of consequence systems. -/
def toEmbedding (e : LocalEmbedding A B) :
    A.toConsequenceSystem.Embedding B.toConsequenceSystem where
  onTheory T := ⟨e.onSentence '' T.1, e.isTheory_image T.1 T.2⟩
  onQuery := e.onQuery
  entails_iff T q := e.entails_iff T.1 q T.2

/-- The identity local embedding. -/
def refl (A : SyntacticLogic.{u, v}) : LocalEmbedding A A where
  translation := Translation.id A.signature
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image T hT := by
    sorry
  entails_iff T q hT := by
    sorry

/-- Composition of local embeddings. -/
def trans {C : SyntacticLogic.{x, y}} (e : LocalEmbedding A B) (f : LocalEmbedding B C) :
    LocalEmbedding A C where
  translation := e.translation.comp f.translation
  onSort_sentence := (congrArg f.translation.onSort e.onSort_sentence).trans f.onSort_sentence
  onSort_query := (congrArg f.translation.onSort e.onSort_query).trans f.onSort_query
  isTheory_image T hT := by
    sorry
  entails_iff T q hT := by
    sorry

/-- Monotonicity transfers backwards along a local embedding. -/
theorem monotone (e : LocalEmbedding A B) (h : B.Monotone) : A.Monotone := by
  sorry

/-- Compactness transfers backwards along a local embedding. -/
theorem compact (e : LocalEmbedding A B) (h : B.Compact) : A.Compact := by
  sorry

/-- If `ρ` eliminates what `B` adds to `A` (it is a local embedding of `B` in `A` that undoes the
local embedding `ι` of `A` in `B`), then phrases of `A` that no context of `A` separates are not
separated by any context of `B`. -/
theorem indistinguishable_of_retraction {A B : SyntacticLogic.{u, v}} (ι : LocalEmbedding A B)
    (ρ : LocalEmbedding B A)
    (hsort : ∀ s, ρ.translation.onSort (ι.translation.onSort s) = s)
    (hretract : ∀ (s : A.signature.Sorts) (φ : Closed A.signature s),
      (ρ.translation.apply (ι.translation.apply φ)).castSort (hsort s) = φ)
    {s : A.signature.Sorts} {φ ψ : Closed A.signature s} (h : A.Indistinguishable φ ψ) :
    B.Indistinguishable (ι.translation.apply φ) (ι.translation.apply ψ) := by
  sorry

end LocalEmbedding

end Cslib.Logic
