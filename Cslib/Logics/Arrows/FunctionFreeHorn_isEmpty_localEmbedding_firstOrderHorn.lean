/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FunctionFreeHorn.isEmpty_localEmbedding_firstOrderHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u v w w'

namespace FunctionFreeHornTarget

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

end FunctionFreeHornTarget

namespace FirstOrderHornSource

open FirstOrderHorn

variable {L : Language.{u, u}}

/-- The terms whose outermost symbol is a function symbol. -/
def IsFunc {α : Type*} : L.Term α → Prop
  | .var _ => False
  | .func _ _ => True

/-- The terms whose outermost symbol is a function symbol with a function symbol among its arguments. -/
def IsFuncOfFunc {α : Type*} : L.Term α → Prop
  | .var _ => False
  | .func _ ts => ∃ j, IsFunc (ts j)

end FirstOrderHornSource

namespace Translation

/-- Translating a constructor applied to arguments depends only on the translations of the arguments. -/
theorem apply_con_congr {A : Signature.{u, v}} {B : Signature.{w, w'}} (τ : Translation A B) (c : A.Constructor)
    (args args' : ∀ p : A.Position c, Closed A (A.argSort c p)) (h : ∀ p, τ.apply (args p) = τ.apply (args' p)) :
    τ.apply (.con c args) = τ.apply (.con c args') := by
  rw [apply_con, apply_con]
  simp only [h]

end Translation

/-- No local embedding goes from Horn programs with function symbols to function-free Horn programs, provided the language has a function symbol `f` and a relation symbol `R` of positive arity and there is a variable: function-free terms have no constructor with arguments, so the template of `f` is a hole or ignores its arguments, and then `R(f(f(x)))` and `R(f(x))` have the same translation although `R(f(x))` is a consequence of the fact `R(f(x))` and not of the fact `R(f(f(x)))`. -/
theorem FunctionFreeHorn.isEmpty_localEmbedding_firstOrderHorn (L : Language.{u, u}) (Var Pred Const : Type u)
    (arity : Pred → ℕ) [Nonempty Var] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : L.Functions n) (R : L.Relations m) :
    IsEmpty (LocalEmbedding (FirstOrderHorn.syntacticLogic L Var) (FunctionFreeHorn.syntacticLogic Pred Var Const arity)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty Var›
  let ι : Translation (FirstOrderHorn.signature L Var) (FunctionFreeHorn.signature Pred Var Const arity) := e.translation
  let u0 : L.Term Var := .var x
  let u1 : L.Term Var := .func f fun _ => u0
  let u2 : L.Term Var := .func f fun _ => u1
  let c : (FirstOrderHorn.signature L Var).Constructor := FirstOrderHorn.Constructor.func f
  have hH : ∀ t, {p : (FirstOrderHorn.signature L Var).Position c //
      ι.onSort ((FirstOrderHorn.signature L Var).argSort c p) = t} → t = ι.onSort ((FirstOrderHorn.signature L Var).result c) :=
    fun t h => h.2.symm.trans rfl
  have key : ι.apply (FirstOrderHorn.quoteTerm u2) = ι.apply (FirstOrderHorn.quoteTerm u1) := by
    have e1 : ι.apply (FirstOrderHorn.quoteTerm u2) =
        (ι.template c).bind fun _ i => (ι.apply (FirstOrderHorn.quoteTerm u1)).castSort i.2 :=
      Translation.apply_con ι c fun _ => FirstOrderHorn.quoteTerm u1
    have e2 : ι.apply (FirstOrderHorn.quoteTerm u1) =
        (ι.template c).bind fun _ i => (ι.apply (FirstOrderHorn.quoteTerm u0)).castSort i.2 :=
      Translation.apply_con ι c fun _ => FirstOrderHorn.quoteTerm u0
    rcases FunctionFreeHornTarget.hole_or_closed hH (ι.template c) with ⟨h, hh⟩ | hcl
    · rw [e1, hh, Phrase.bind_hole]
      exact Phrase.castSort_rfl _
    · rw [e1, e2]
      exact hcl _ _
  let a1 : FirstOrderHorn.Atom L Var := ⟨m, R, fun _ => u1⟩
  let a2 : FirstOrderHorn.Atom L Var := ⟨m, R, fun _ => u2⟩
  let φ1 := FirstOrderHorn.quoteRule ⟨a1, []⟩
  let φ2 := FirstOrderHorn.quoteRule ⟨a2, []⟩
  let q := FirstOrderHorn.quoteAtom a1
  have hatom : ι.apply (FirstOrderHorn.quoteAtom a2) = ι.apply (FirstOrderHorn.quoteAtom a1) :=
    Translation.apply_con_congr ι (FirstOrderHorn.Constructor.rel R) (fun _ => FirstOrderHorn.quoteTerm u2)
      (fun _ => FirstOrderHorn.quoteTerm u1) fun _ => key
  have hrule : ι.apply φ2 = ι.apply φ1 :=
    Translation.apply_con_congr ι (FirstOrderHorn.Constructor.rule 0) _ _ fun
      | none => hatom
      | some i => Fin.elim0 i
  have hsentence : e.onSentence φ2 = e.onSentence φ1 := by
    change Phrase.castSort _ (ι.apply φ2) = Phrase.castSort _ (ι.apply φ1)
    rw [hrule]
  have hiff : (FirstOrderHorn.syntacticLogic L Var).Entails {φ2} q ↔
      (FirstOrderHorn.syntacticLogic L Var).Entails {φ1} q := by
    rw [← e.entails_iff _ q trivial, ← e.entails_iff _ q trivial]
    change (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails (e.onSentence '' {φ2}) (e.onQuery q) ↔
      (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails (e.onSentence '' {φ1}) (e.onQuery q)
    have himg : e.onSentence '' {φ2} = e.onSentence '' {φ1} :=
      Set.image_singleton.trans ((congrArg _ hsentence).trans Set.image_singleton.symm)
    rw [himg]
  have hdenote : ∀ a : FirstOrderHorn.Atom L Var, FirstOrderHorn.denote (FirstOrderHorn.quoteRule ⟨a, []⟩) =
      (⟨a, []⟩ : FirstOrderHorn.Rule L Var) := fun a => FirstOrderHorn.denote_quoteRule _
  have h1 : (FirstOrderHorn.syntacticLogic L Var).Entails {φ1} q := by
    intro M hM
    rw [FirstOrderHorn.denote_quoteAtom]
    have := hM ⟨a1, []⟩ ⟨φ1, rfl, hdenote a1⟩ FirstOrderHorn.queryConstants (fun b hb => absurd hb (List.not_mem_nil))
    exact this
  have h2 : ¬ (FirstOrderHorn.syntacticLogic L Var).Entails {φ2} q := by
    intro h
    let M : Set (FirstOrderHorn.Atom L (Var ⊕ Unit)) := {a | ∀ i : Fin a.arity, FirstOrderHornSource.IsFuncOfFunc (a.args i)}
    have hM : M ∈ FirstOrderHorn.extendedModels (FirstOrderHorn.denote '' {φ2}) := by
      rintro r ⟨_, rfl, rfl⟩ σ _
      rw [hdenote a2]
      exact fun _ => ⟨⟨0, hn⟩, trivial⟩
    have := h M hM
    rw [FirstOrderHorn.denote_quoteAtom] at this
    obtain ⟨j, hj⟩ := this ⟨0, hm⟩
    exact hj
  exact h2 (hiff.2 h1)

end Cslib.Logic
