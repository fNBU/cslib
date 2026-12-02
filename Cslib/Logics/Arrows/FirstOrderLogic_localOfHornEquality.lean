/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderLogic.localOfHornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace FirstOrderLogic

/-- The sorts of Horn logic with equality in first-order logic: terms are terms, atoms are formulas and rules are axioms. -/
def sortOfHornEquality : HornEquality.PhraseSort → FirstOrderLogic.PhraseSort
  | .term => .term
  | .atom => .formula
  | .rule => .«axiom»

/-- The implication from the body atoms, in order, to the head: `b₁ → (b₂ → … → head)`. -/
def implyChain {H : FirstOrderLogic.PhraseSort → Type*} {L : Language.{u, u}} {Var : Type u} :
    List (Phrase (FirstOrderLogic.signature L Var) H .formula) →
      Phrase (FirstOrderLogic.signature L Var) H .formula →
      Phrase (FirstOrderLogic.signature L Var) H .formula
  | [], h => h
  | b :: bs, h => Phrase.con (S := FirstOrderLogic.signature L Var) FirstOrderLogic.Constructor.imp fun p => match p with
    | false => b
    | true => implyChain bs h

end FirstOrderLogic

/-- The translation of Horn logic with equality into first-order logic. -/
def FirstOrderLogic.translationOfHornEquality (L : Language.{u, u}) (Var : Type u) :
    Translation (HornEquality.signature L Var) (FirstOrderLogic.signature L Var) where
  onSort := FirstOrderLogic.sortOfHornEquality
  template c :=
    match c with
    | .var x => Phrase.con (S := FirstOrderLogic.signature L Var) (FirstOrderLogic.Constructor.var x)
        fun p => p.elim
    | .func f => Phrase.con (S := FirstOrderLogic.signature L Var) (FirstOrderLogic.Constructor.func f)
        fun i => .hole ⟨i, rfl⟩
    | .rel R => Phrase.con (S := FirstOrderLogic.signature L Var) (FirstOrderLogic.Constructor.rel R)
        fun i => .hole ⟨i, rfl⟩
    | .equal => Phrase.con (S := FirstOrderLogic.signature L Var) FirstOrderLogic.Constructor.equal
        fun b => .hole ⟨b, rfl⟩
    | .rule n => Phrase.con (S := FirstOrderLogic.signature L Var) FirstOrderLogic.Constructor.«axiom»
        fun _ => FirstOrderLogic.implyChain (L := L) (Var := Var)
          (List.ofFn fun i : Fin n => .hole ⟨some i, rfl⟩) (.hole ⟨none, rfl⟩)

namespace FirstOrderLogic

/-- The first-order denotation of a Horn phrase's denotation: a term is evaluated, an atom is satisfied, a rule is the implication from its body to its head. -/
def hornDenotation (L : Language.{u, u}) (Var : Type u) (M : Type u) [L.Structure M] :
    ∀ s : HornEquality.PhraseSort, HornEquality.Denotation L Var s →
      FirstOrderLogic.Denotation Var M (sortOfHornEquality s)
  | .term, t => fun v => t.realize v
  | .atom, a => fun v => a.Holds M v
  | .rule, r => fun v => (∀ b ∈ r.body, b.Holds M v) → r.head.Holds M v

/-- Evaluating an implication chain is the implication from the conjunction of the evaluated premises. -/
theorem foldWith_implyChain {L : Language.{u, u}} {Var : Type u} (M : Type u)
    {H : FirstOrderLogic.PhraseSort → Type*}
    (alg : ∀ c : (FirstOrderLogic.signature L Var).Constructor,
      (∀ p : (FirstOrderLogic.signature L Var).Position c,
        FirstOrderLogic.Denotation Var M ((FirstOrderLogic.signature L Var).argSort c p)) →
      FirstOrderLogic.Denotation Var M ((FirstOrderLogic.signature L Var).result c))
    (himp : ∀ args v, alg FirstOrderLogic.Constructor.imp args v = (args false v → args true v))
    (env : ∀ t, H t → FirstOrderLogic.Denotation Var M t)
    (bs : List (Phrase (FirstOrderLogic.signature L Var) H .formula))
    (h : Phrase (FirstOrderLogic.signature L Var) H .formula) (v : Var → M) :
    (implyChain bs h).foldWith alg env v =
      ((∀ b ∈ bs, b.foldWith alg env v) → h.foldWith alg env v) := by
  induction bs with
  | nil => simp [implyChain]
  | cons b bs ih =>
    change alg FirstOrderLogic.Constructor.imp _ v = _
    rw [himp]
    change (b.foldWith alg env v → (implyChain bs h).foldWith alg env v) = _
    rw [ih]
    exact propext (by simp only [List.mem_cons, forall_eq_or_imp]; tauto)

/-- The first-order denotation of the translation of a Horn phrase is `hornDenotation` of its denotation. -/
theorem denote_translate (L : Language.{u, u}) (Var : Type u) (M : Type u) [L.Structure M]
    {s : HornEquality.PhraseSort} (φ : Closed (HornEquality.signature L Var) s) :
    FirstOrderLogic.denote M ((translationOfHornEquality L Var).apply φ) =
      hornDenotation L Var M s (HornEquality.denote φ) := by
  refine Translation.fold_apply (translationOfHornEquality L Var) _ _ (hornDenotation L Var M) ?_ φ
  intro c args
  cases c with
  | var x => rfl
  | func f => rfl
  | rel R =>
    funext v
    change (HornEquality.Atom.rel R args).Holds M v = Structure.RelMap R fun i => (args i).realize v
    exact propext Formula.realize_rel
  | equal =>
    funext v
    change (HornEquality.Atom.eq (args false) (args true)).Holds M v =
      ((args false).realize v = (args true).realize v)
    exact propext Formula.realize_equal
  | rule n =>
    funext v
    change ((∀ b ∈ List.ofFn (fun i => args (some i)), b.Holds M v) → (args none).Holds M v) =
      Phrase.foldWith (X := FirstOrderLogic.Denotation Var M) _ _
        (Phrase.con (S := FirstOrderLogic.signature L Var) FirstOrderLogic.Constructor.«axiom» fun _ => implyChain _ _) v
    refine Eq.trans ?_ (foldWith_implyChain M _ (fun _ _ => rfl) _ _ _ v).symm
    refine propext (imp_congr_left ?_)
    constructor
    · intro h b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      exact h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    · intro h b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      exact h _ (List.mem_ofFn.2 ⟨i, rfl⟩)

end FirstOrderLogic

/-- A rule becomes the implication from the conjunction of its body to its head. -/
def FirstOrderLogic.localOfHornEquality (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (HornEquality.syntacticLogic L Var) (FirstOrderLogic.syntacticLogic L Var) where
  translation := FirstOrderLogic.translationOfHornEquality L Var
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    refine forall_congr' fun M => forall_congr' fun _ => forall_congr' fun _ => ?_
    have hrule : ∀ r : Closed (HornEquality.signature L Var) .rule,
        (∀ v, FirstOrderLogic.denote M ((FirstOrderLogic.translationOfHornEquality L Var).apply r) v) ↔
          (HornEquality.denote r).Holds M := fun r =>
      forall_congr' fun v =>
        iff_of_eq (congrFun (FirstOrderLogic.denote_translate L Var M (s := .rule) r) v)
    have hatom : ∀ v, FirstOrderLogic.denote M ((FirstOrderLogic.translationOfHornEquality L Var).apply q) v ↔
        (HornEquality.denote q).Holds M v := fun v =>
      iff_of_eq (congrFun (FirstOrderLogic.denote_translate L Var M (s := .atom) q) v)
    refine imp_congr ?_ (forall_congr' hatom)
    constructor
    · rintro h _ ⟨t, ht, rfl⟩
      exact (hrule t).1 (h _ ⟨t, ht, rfl⟩)
    · rintro h _ ⟨t, ht, rfl⟩
      exact (hrule t).2 (h _ ⟨t, ht, rfl⟩)

end Cslib.Logic
