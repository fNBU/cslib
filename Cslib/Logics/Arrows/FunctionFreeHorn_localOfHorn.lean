/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FunctionFreeHorn.localOfHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace FunctionFreeHorn.LocalOfHorn

variable (Atom Var Const : Type u) [DecidableEq Atom]

/-- Atoms of propositional Horn programs become atoms, and clauses become rules. -/
def onSort : Horn.PhraseSort → FunctionFreeHorn.PhraseSort
  | .atom => .atom
  | .clause => .rule

/-- An atom becomes a predicate applied to no terms; a clause becomes a rule. -/
def translation :
    Translation (Horn.signature Atom) (FunctionFreeHorn.signature Atom Var Const fun _ => 0) where
  onSort := onSort
  template
    | .atom a => Phrase.con (S := FunctionFreeHorn.signature Atom Var Const fun _ => 0)
        (FunctionFreeHorn.Constructor.atom a) fun p => (p.elim0 : _)
    | .clause n => Phrase.con (S := FunctionFreeHorn.signature Atom Var Const fun _ => 0)
        (FunctionFreeHorn.Constructor.rule n) fun p => .hole ⟨p, rfl⟩

variable {Atom Var Const}

open scoped Classical in
omit [DecidableEq Atom] in
/-- The denotation of a translated phrase from the denotation of the phrase. -/
noncomputable def onDenotation : (s : Horn.PhraseSort) → Horn.Denotation Atom s →
    FunctionFreeHorn.Denotation Atom Var Const (onSort s)
  | .atom, a => (⟨a, []⟩ : FunctionFreeHorn.Atom Atom Var Const)
  | .clause, c => (⟨⟨c.head, []⟩, c.body.image fun a => ⟨a, []⟩⟩ : FunctionFreeHorn.Rule Atom Var Const)

open scoped Classical in
theorem denote_apply {s : Horn.PhraseSort} (φ : Closed (Horn.signature Atom) s) :
    FunctionFreeHorn.denote ((translation Atom Var Const).apply φ) = onDenotation s (Horn.denote φ) := by
  unfold FunctionFreeHorn.denote Horn.denote
  refine (translation Atom Var Const).fold_apply _ _ (fun s x => onDenotation s x) ?_ φ
  intro c args
  cases c
  · rfl
  · change (⟨⟨_, []⟩, _⟩ : FunctionFreeHorn.Rule Atom Var Const) = ⟨⟨_, []⟩, _⟩
    congr 1
    convert Finset.image_image
    all_goals rfl

end FunctionFreeHorn.LocalOfHorn


open scoped Classical in
/-- An atom becomes a predicate applied to no terms; a clause becomes a rule. -/
noncomputable def FunctionFreeHorn.localOfHorn (Atom Var Const : Type u) [DecidableEq Atom] :
    LocalEmbedding (Horn.finSyntacticLogic Atom)
      (FunctionFreeHorn.syntacticLogic Atom Var Const fun _ => 0) where
  translation := FunctionFreeHorn.LocalOfHorn.translation Atom Var Const
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image T hT := by
    refine ⟨hT.image _, ?_⟩
    rintro _ ⟨φ, -, rfl⟩
    have h : FunctionFreeHorn.denote
        (((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply φ).castSort rfl) =
        FunctionFreeHorn.LocalOfHorn.onDenotation .clause (Horn.denote φ) :=
      FunctionFreeHorn.LocalOfHorn.denote_apply φ
    change FunctionFreeHorn.Rule.Safe (FunctionFreeHorn.denote
        (((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply φ).castSort rfl))
    rw [h]
    intro x hx
    simp [FunctionFreeHorn.LocalOfHorn.onDenotation, FunctionFreeHorn.Atom.vars] at hx
  entails_iff T q hT := by
    have hr : ∀ φ : Closed (Horn.finSyntacticLogic Atom).signature (Horn.finSyntacticLogic Atom).sentence,
        FunctionFreeHorn.denote
        (((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply φ).castSort rfl) =
        (⟨⟨(Horn.denote φ).head, []⟩, (Horn.denote φ).body.image fun a => ⟨a, []⟩⟩ :
          FunctionFreeHorn.Rule Atom Var Const) :=
      fun φ => FunctionFreeHorn.LocalOfHorn.denote_apply (Var := Var) (Const := Const) φ
    have hq : FunctionFreeHorn.denote
        (((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply q).castSort rfl) =
        (⟨Horn.denote q, []⟩ : FunctionFreeHorn.Atom Atom Var Const) :=
      FunctionFreeHorn.LocalOfHorn.denote_apply (Var := Var) (Const := Const) q
    change (∀ M : Set (FunctionFreeHorn.GroundAtom Atom Const),
        (∀ φ ∈ (fun φ => ((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply φ).castSort rfl) '' T,
          FunctionFreeHorn.ClosedUnder M (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Atom Var Const)) →
        ∀ σ g, (FunctionFreeHorn.denote
          (((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply q).castSort rfl) :
            FunctionFreeHorn.Atom Atom Var Const).Matches σ g → g ∈ M) ↔
      ∀ I ∈ (Horn.Program.mk (Horn.denote '' T)).models, Horn.denote q ∈ I
    constructor
    · intro h I hI
      have hM : ∀ φ ∈ (fun φ => ((FunctionFreeHorn.LocalOfHorn.translation Atom Var Const).apply φ).castSort rfl) '' T,
          FunctionFreeHorn.ClosedUnder {g : FunctionFreeHorn.GroundAtom Atom Const | g.args = [] ∧ g.pred ∈ I}
            (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Atom Var Const) := by
        rintro _ ⟨φ, hφ, rfl⟩ σ hbody g hg
        beta_reduce at hbody hg
        rw [hr φ] at hbody hg
        obtain ⟨hp, ha⟩ := hg
        refine ⟨(List.forall₂_nil_left_iff.1 ha).symm ▸ rfl, ?_⟩
        have hp' : (Horn.denote φ).head = g.pred := hp
        rw [← hp']
        refine hI _ ⟨φ, hφ, rfl⟩ fun b hb => ?_
        obtain ⟨g', hg', hm⟩ := hbody ⟨b, []⟩ (Finset.mem_image_of_mem _ hb)
        have := hm.1
        have hb' : b = g'.pred := this
        rw [hb']
        exact hg'.2
      have := h _ hM (fun _ => none) ⟨Horn.denote q, []⟩ (by rw [hq]; exact ⟨rfl, .nil⟩)
      exact this.2
    · intro h M hM σ g hg
      rw [hq] at hg
      have hI : {a | (⟨a, []⟩ : FunctionFreeHorn.GroundAtom Atom Const) ∈ M} ∈
          (Horn.Program.mk (Horn.denote '' T)).models := by
        rintro _ ⟨φ, hφ, rfl⟩ hbody
        have hc := hM _ ⟨φ, hφ, rfl⟩ (fun _ => none)
        beta_reduce at hc
        rw [hr φ] at hc
        refine hc ?_ ⟨(Horn.denote φ).head, []⟩ ⟨rfl, .nil⟩
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨⟨x, []⟩, hbody hx, rfl, .nil⟩
      obtain ⟨hp, ha⟩ := hg
      have hp' : Horn.denote q = g.pred := hp
      have hargs : g.args = [] := (List.forall₂_nil_left_iff.1 ha)
      have key := h _ hI
      obtain ⟨p, a⟩ := g
      simp only at hp' hargs
      subst hp' hargs
      exact key
end Cslib.Logic
