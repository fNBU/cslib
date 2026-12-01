/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Foundations.Logic.ConsequenceSystem
public import Mathlib.Data.Set.Finite.Basic

/-! # Local embeddings between logics

An embedding of consequence systems may translate a theory by any function, so it can look at the
whole theory. A *local* embedding translates syntax constructor by constructor: each constructor
of the source becomes a fixed phrase of the target with one hole per argument, and a theory is
translated one sentence at a time. This is macro-expressibility in the sense of Felleisen, "On the
expressive power of programming languages" (1991), with entailment in place of termination.

## Main definitions

- `Signature` : sorts, and constructors with argument sorts and a result sort.
- `Phrase` : the phrases of a signature, with holes; `Closed` : phrases without holes;
  `Phrase.fold` : evaluation of closed phrases in an algebra of the signature.
- `Translation` : a map on sorts and a template for each constructor; `Translation.apply`.
- `SyntacticLogic` : a signature, a sort of sentences, a sort of queries, which sets of sentences
  are theories, and entailment.
- `LocalEmbedding` : a translation that preserves and reflects entailment.
- `Context`, `SyntacticLogic.Indistinguishable` : contexts, and phrases that no context separates.
- `SyntacticLogic.Monotone`, `SyntacticLogic.Compact` : properties that transfer backwards along
  local embeddings.

## Main statements

- `LocalEmbedding.indistinguishable_of_retraction` : if the constructors that `B` adds to `A` can
  be eliminated by a local embedding back into `A`, then phrases of `A` that no context of `A`
  separates are not separated by any context of `B`. The contrapositive proves that a constructor
  is not locally expressible.
- `LocalEmbedding.monotone`, `LocalEmbedding.compact`.

## Design holes

- `Translation.Uniform` : a translation should treat the constructors that differ only in a symbol
  (a predicate symbol, a variable name) alike. The definition is not designed.
- `Translation.comp` : composition of templates.
-/

@[expose] public section

namespace Cslib.Logic

universe u v w w'

/-- A many-sorted signature of syntax: sorts, and constructors, each with its argument positions,
the sort of the argument at each position, and the sort of its result. A constructor may be one of
a family indexed by symbols. -/
structure Signature where
  /-- The sorts of phrases (term, atom, rule, formula, …). -/
  Sorts : Type u
  /-- The constructors. -/
  Constructor : Type v
  /-- The argument positions of a constructor. -/
  Position : Constructor → Type
  /-- The sort of the argument at a position. -/
  argSort : (c : Constructor) → Position c → Sorts
  /-- The sort of the phrase a constructor builds. -/
  result : Constructor → Sorts

/-- Phrases of sort `s` over the signature `S`, with holes of sort `t` drawn from `H t`. -/
inductive Phrase (S : Signature.{u, v}) (H : S.Sorts → Type w) : S.Sorts → Type (max u v w) where
  /-- A hole. -/
  | hole {s : S.Sorts} (h : H s) : Phrase S H s
  /-- A constructor applied to phrases of its argument sorts. -/
  | con (c : S.Constructor) (args : ∀ p : S.Position c, Phrase S H (S.argSort c p)) :
      Phrase S H (S.result c)

/-- Phrases without holes. -/
abbrev Closed (S : Signature.{u, v}) (s : S.Sorts) : Type (max u v) :=
  Phrase S (fun _ => PEmpty.{1}) s

variable {S : Signature.{u, v}}

/-- Read a phrase of sort `s` as a phrase of the equal sort `t`. -/
def Phrase.castSort {H : S.Sorts → Type w} {s t : S.Sorts} (h : s = t) (p : Phrase S H s) :
    Phrase S H t :=
  h ▸ p

/-- Fill every hole with a phrase. -/
def Phrase.bind {H : S.Sorts → Type w} {H' : S.Sorts → Type w'} :
    {s : S.Sorts} → Phrase S H s → (∀ t, H t → Phrase S H' t) → Phrase S H' s
  | _, .hole h, f => f _ h
  | _, .con c args, f => .con c fun i => (args i).bind f

/-- Evaluate a closed phrase in an algebra of the signature: a carrier for each sort and an
operation for each constructor. -/
def Phrase.fold {X : S.Sorts → Sort w}
    (alg : ∀ c : S.Constructor, (∀ p : S.Position c, X (S.argSort c p)) → X (S.result c)) :
    {s : S.Sorts} → Phrase S (fun _ => PEmpty.{1}) s → X s
  | _, .hole h => h.elim
  | _, .con c args => alg c fun p => (args p).fold alg

/-- A translation of syntax: a map on sorts, and for each constructor of `A` a template, which is
a phrase of `B` whose holes are argument positions of the constructor of the matching sort. -/
structure Translation (A : Signature.{u, v}) (B : Signature.{w, w'}) where
  /-- The sort of the translation of a phrase of each sort. -/
  onSort : A.Sorts → B.Sorts
  /-- The template of a constructor. -/
  template : ∀ c : A.Constructor,
    Phrase B (fun t => {p : A.Position c // onSort (A.argSort c p) = t}) (onSort (A.result c))

/-- Translate a closed phrase: replace each constructor by its template and fill the holes with
the translations of the arguments. -/
def Translation.apply {A : Signature.{u, v}} {B : Signature.{w, w'}} (τ : Translation A B) :
    {s : A.Sorts} → Closed A s → Closed B (τ.onSort s)
  | _, .hole h => h.elim
  | _, .con c args => (τ.template c).bind fun _ i => (τ.apply (args i.1)).castSort i.2

/-- The translation treats alike the constructors that differ only in a symbol. Not designed. -/
def Translation.Uniform {A : Signature.{u, v}} {B : Signature.{w, w'}} (_τ : Translation A B) :
    Prop :=
  sorry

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

/-- A context: a phrase of sort `r` with holes of sort `s`. -/
abbrev Context (S : Signature.{u, v}) (s r : S.Sorts) : Type (max u v) :=
  Phrase S (fun t => PLift (t = s)) r

/-- Put a closed phrase in every hole of a context. -/
def Context.fill {s r : S.Sorts} (C : Context S s r) (φ : Closed S s) : Closed S r :=
  C.bind fun _ h => φ.castSort h.down.symm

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
    B.IsTheory ((fun φ => (translation.apply φ).castSort onSort_sentence) '' T)
  /-- Entailment is preserved and reflected. -/
  entails_iff : ∀ T q, A.IsTheory T →
    (B.Entails ((fun φ => (translation.apply φ).castSort onSort_sentence) '' T)
      ((translation.apply q).castSort onSort_query) ↔ A.Entails T q)

namespace LocalEmbedding

variable {A : SyntacticLogic.{u, v}} {B : SyntacticLogic.{w, w'}}

/-- A local embedding is an embedding of consequence systems. -/
def toEmbedding (e : LocalEmbedding A B) :
    A.toConsequenceSystem.Embedding B.toConsequenceSystem where
  onTheory T :=
    ⟨(fun φ => (e.translation.apply φ).castSort e.onSort_sentence) '' T.1,
      e.isTheory_image T.1 T.2⟩
  onQuery q := (e.translation.apply q).castSort e.onSort_query
  entails_iff T q := e.entails_iff T.1 q T.2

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

/-- Composition of translations: the template of a constructor is the translation of its
template. Not designed: it needs `Translation.apply` on phrases with holes. -/
def Translation.comp {A : Signature.{u, v}} {B : Signature.{u, v}} {C : Signature.{u, v}}
    (_τ : Translation A B) (_ρ : Translation B C) : Translation A C :=
  sorry

end Cslib.Logic
