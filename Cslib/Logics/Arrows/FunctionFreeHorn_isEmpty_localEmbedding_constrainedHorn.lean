/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FunctionFreeHorn.isEmpty_localEmbedding_constrainedHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u v w w'

namespace FunctionFreeHornSyntax

open FunctionFreeHorn

/-- The height of a sort in function-free Horn programs: terms are built from nothing, atoms from terms, rules from atoms. -/
def rank : PhraseSort → ℕ
  | .term => 0
  | .atom => 1
  | .rule => 2

variable {Pred Var Const : Type u} {arity : Pred → ℕ}

theorem rank_argSort_lt {c : Constructor Pred Var Const} (p : (signature Pred Var Const arity).Position c) :
    rank ((signature Pred Var Const arity).argSort c p) < rank ((signature Pred Var Const arity).result c) := by
  cases c with
  | var x => exact PEmpty.elim p
  | const k => exact PEmpty.elim p
  | atom q => exact (by decide : rank .term < rank .atom)
  | rule n => exact (by decide : rank .atom < rank .rule)

/-- A phrase whose holes all have a sort of rank at least `b`, and whose own sort has rank below `b`, ignores the filling of its holes. -/
theorem bind_eq_of_rank {H : (signature Pred Var Const arity).Sorts → Type} (b : ℕ) (hH : ∀ t, H t → b ≤ rank t) :
    ∀ {s} (P : Phrase (signature Pred Var Const arity) H s), rank s < b →
      ∀ (f g : ∀ t, H t → Phrase (signature Pred Var Const arity) (fun _ => PEmpty.{1}) t), P.bind f = P.bind g
  | _, .hole h, hs, _, _ => absurd (hH _ h) (not_le.2 hs)
  | _, .con c args, hs, f, g => by
    simp only [Phrase.bind_con]
    congr 1
    funext q
    exact bind_eq_of_rank b hH (args q) (lt_trans (rank_argSort_lt q) hs) f g

/-- A phrase all of whose holes have the sort of the phrase is a hole or ignores the filling of its holes: function-free syntax has no constructor with an argument of its own sort. -/
theorem hole_or_closed {H : (signature Pred Var Const arity).Sorts → Type} {σ : PhraseSort} (hH : ∀ t, H t → t = σ)
    (P : Phrase (signature Pred Var Const arity) H σ) :
    (∃ h : H σ, P = .hole h) ∨
      ∀ (f g : ∀ t, H t → Phrase (signature Pred Var Const arity) (fun _ => PEmpty.{1}) t), P.bind f = P.bind g := by
  match P with
  | .hole h => exact Or.inl ⟨h, rfl⟩
  | .con c args =>
    refine Or.inr fun f g => ?_
    simp only [Phrase.bind_con]
    congr 1
    funext q
    exact bind_eq_of_rank (rank ((signature Pred Var Const arity).result c))
      (fun t h => (hH t h).symm ▸ le_refl _) (args q) (rank_argSort_lt q) f g

end FunctionFreeHornSyntax

namespace ConstrainedHornSyntax

open ConstrainedHorn

variable {L : Language.{u, u}} {Pred Var : Type u} {arity : Pred → ℕ}

/-- The false formula. -/
def bot : Closed (signature L Pred Var arity) .formula :=
  Phrase.con (S := signature L Pred Var arity) Constructor.falsum fun p => p.elim

/-- The implication of two formulas. -/
def imp (a b : Closed (signature L Pred Var arity) .formula) : Closed (signature L Pred Var arity) .formula :=
  Phrase.con (S := signature L Pred Var arity) Constructor.imp fun | false => a | true => b

/-- The clause with constraint `φ`, no body, and the atom `p(x, …, x)` as head. -/
def unitClause (p : Pred) (x : Var) (φ : Closed (signature L Pred Var arity) .formula) :
    Closed (signature L Pred Var arity) .clause :=
  Phrase.con (S := signature L Pred Var arity) (Constructor.clause 0) fun
    | none => φ
    | some none => Phrase.con (S := signature L Pred Var arity) Constructor.headAtom fun _ =>
        Phrase.con (S := signature L Pred Var arity) (Constructor.atom p) fun _ =>
          Phrase.con (S := signature L Pred Var arity) (Constructor.var x) fun q => q.elim
    | some (some i) => Fin.elim0 i

/-- The atom `p(x, …, x)`. -/
def unitAtom (p : Pred) (x : Var) : Closed (signature L Pred Var arity) .atom :=
  Phrase.con (S := signature L Pred Var arity) (Constructor.atom p) fun _ =>
    Phrase.con (S := signature L Pred Var arity) (Constructor.var x) fun q => q.elim

/-- Translating a constructor applied to arguments depends only on the translations of the arguments. -/
theorem apply_con_congr {A : Signature.{u, v}} {B : Signature.{w, w'}} (τ : Translation A B) (c : A.Constructor)
    (args args' : ∀ p : A.Position c, Closed A (A.argSort c p)) (h : ∀ p, τ.apply (args p) = τ.apply (args' p)) :
    τ.apply (.con c args) = τ.apply (.con c args') := by
  rw [Translation.apply_con, Translation.apply_con]
  simp only [h]

end ConstrainedHornSyntax

open ConstrainedHornSyntax in
/-- No local embedding goes from constrained Horn clauses to function-free Horn programs, provided there is a predicate symbol and a variable: constraints are formulas over the background (implication, `⊥`, quantifiers), and function-free Horn programs have no template for them. The template of an implication is one of its two operands or ignores both, so two formulas with different truth values, such as `⊥ → ⊥` and `⊥` or `(⊥ → ⊥) → ⊥`, have equal translations. -/
theorem FunctionFreeHorn.isEmpty_localEmbedding_constrainedHorn (L : Language.{u, u}) (D : Type u) [L.Structure D]
    [Nonempty D] (Pred Var Const : Type u) (arity : Pred → ℕ) [Nonempty Pred] [Nonempty Var] :
    IsEmpty (LocalEmbedding (ConstrainedHorn.syntacticLogic L D Pred Var arity)
      (FunctionFreeHorn.syntacticLogic Pred Var Const arity)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨p⟩ := ‹Nonempty Pred›
  obtain ⟨x⟩ := ‹Nonempty Var›
  let ι : Translation (ConstrainedHorn.signature L Pred Var arity) (FunctionFreeHorn.signature Pred Var Const arity) :=
    e.translation
  have hsep : ∀ φ ψ : Closed (ConstrainedHorn.signature L Pred Var arity) .formula,
      (∀ v : Var → D, (ConstrainedHorn.denote φ : L.Formula Var).Realize v) →
      (∀ v : Var → D, ¬ (ConstrainedHorn.denote ψ : L.Formula Var).Realize v) →
      ι.apply φ = ι.apply ψ → False := by
    intro φ ψ hφ hψ hι
    have hrule : ι.apply (unitClause p x φ) = ι.apply (unitClause p x ψ) :=
      apply_con_congr (A := ConstrainedHorn.signature L Pred Var arity) ι (ConstrainedHorn.Constructor.clause 0) _ _ fun
        | none => hι
        | some none => rfl
        | some (some i) => Fin.elim0 i
    have hsentence : e.onSentence (unitClause p x φ) = e.onSentence (unitClause p x ψ) :=
      congrArg (Phrase.castSort e.onSort_sentence) hrule
    have himg : e.onSentence '' {unitClause p x φ} = e.onSentence '' {unitClause p x ψ} :=
      Set.image_singleton.trans ((congrArg _ hsentence).trans Set.image_singleton.symm)
    have hiff : (ConstrainedHorn.syntacticLogic L D Pred Var arity).Entails {unitClause p x φ} (unitAtom p x) ↔
        (ConstrainedHorn.syntacticLogic L D Pred Var arity).Entails {unitClause p x ψ} (unitAtom p x) :=
      (e.entails_iff {unitClause p x φ} (unitAtom p x) trivial).symm.trans
        (Iff.trans (Iff.of_eq (congrArg (fun S => (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails S
          (e.onQuery (unitAtom p x))) himg)) (e.entails_iff {unitClause p x ψ} (unitAtom p x) trivial))
    have h1 : (ConstrainedHorn.syntacticLogic L D Pred Var arity).Entails {unitClause p x φ} (unitAtom p x) := by
      intro I hI v
      have := hI _ rfl v (hφ v) (fun b hb => absurd hb List.not_mem_nil)
      exact this
    have h2 : ¬ (ConstrainedHorn.syntacticLogic L D Pred Var arity).Entails {unitClause p x ψ} (unitAtom p x) := by
      intro h
      obtain ⟨d⟩ := ‹Nonempty D›
      have := h ∅ (by
        rintro _ rfl v hv _
        exact absurd hv (hψ v)) (fun _ => d)
      exact this
    exact h2 (hiff.1 h1)
  let c : (ConstrainedHorn.signature L Pred Var arity).Constructor := ConstrainedHorn.Constructor.imp
  have hH : ∀ t, {q : (ConstrainedHorn.signature L Pred Var arity).Position c //
      ι.onSort ((ConstrainedHorn.signature L Pred Var arity).argSort c q) = t} →
      t = ι.onSort ((ConstrainedHorn.signature L Pred Var arity).result c) :=
    fun t h => h.2.symm.trans rfl
  have realize_bot : ∀ v : Var → D, ¬ (ConstrainedHorn.denote (bot (L := L) (Pred := Pred) (Var := Var) (arity := arity))
      : L.Formula Var).Realize v := fun v h => h
  have realize_top : ∀ v : Var → D, (ConstrainedHorn.denote (imp (bot (L := L) (Pred := Pred) (Var := Var)
      (arity := arity)) bot) : L.Formula Var).Realize v := fun v h => h
  have realize_not_top : ∀ v : Var → D, ¬ (ConstrainedHorn.denote (imp (imp (bot (L := L) (Pred := Pred) (Var := Var)
      (arity := arity)) bot) bot) : L.Formula Var).Realize v := fun v h => h (realize_top v)
  rcases FunctionFreeHornSyntax.hole_or_closed hH (ι.template c) with ⟨h, hh⟩ | hcl
  · refine hsep _ _ realize_top realize_bot ?_
    have himp : imp (bot (L := L) (Pred := Pred) (Var := Var) (arity := arity)) bot =
        Phrase.con (S := ConstrainedHorn.signature L Pred Var arity) c fun _ => bot := by
      unfold imp
      congr 1
      funext b
      cases b <;> rfl
    rw [himp]
    have e1 : ι.apply (Phrase.con (S := ConstrainedHorn.signature L Pred Var arity) c fun _ => bot) =
        (ι.template c).bind fun _ i => (ι.apply (bot (L := L) (Pred := Pred) (Var := Var) (arity := arity))).castSort i.2 :=
      Translation.apply_con ι c fun _ => bot
    refine e1.trans ?_
    rw [hh, Phrase.bind_hole]
    exact Phrase.castSort_rfl _
  · refine hsep _ _ realize_top realize_not_top ?_
    exact (Translation.apply_con ι c _).trans ((hcl _ _).trans (Translation.apply_con ι c _).symm)

end Cslib.Logic
