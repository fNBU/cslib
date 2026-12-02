/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # ConstrainedHorn.localOfFunctionFree -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace ConstrainedHorn

variable (Pred Var Const : Type u) (arity : Pred → ℕ)

/-- Terms, atoms and rules become terms, atoms and clauses; a constant becomes a function symbol of no arguments, and a rule becomes a clause with the head atom, the body atoms and the constraint `⊤`. -/
def functionFreeTranslation :
    Translation (FunctionFreeHorn.signature Pred Var Const arity)
      (ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity) where
  onSort
    | .term => .term
    | .atom => .atom
    | .rule => .clause
  template
    | .var x => Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
        (Constructor.var x) fun p => p.elim
    | .const c => Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
        (Constructor.func (n := 0) c) fun p => p.elim0
    | .atom p => Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
        (Constructor.atom p) fun i => .hole ⟨i, rfl⟩
    | .rule n => Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
        (Constructor.clause n)
        fun
        | none => Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
            Constructor.imp fun _ =>
              Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
                Constructor.falsum fun p => p.elim
        | some none => Phrase.con (S := ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity)
            Constructor.headAtom fun _ => .hole ⟨none, rfl⟩
        | some (some i) => .hole ⟨some i, rfl⟩

namespace functionFreeTranslation

open FunctionFreeHorn

variable {Pred Var Const : Type u} {arity : Pred → ℕ}

/-- The denotation of the translation of a term or an atom is the translation of its denotation. -/
def DenoteApply (Pred Var Const : Type u) (arity : Pred → ℕ) :
    (s : FunctionFreeHorn.PhraseSort) → Closed (FunctionFreeHorn.signature Pred Var Const arity) s → Prop
  | .term, φ =>
    (ConstrainedHorn.denote (s := .term) ((functionFreeTranslation Pred Var Const arity).apply φ) :
      (FunctionFreeHorn.language arity Const).Term Var) =
      (FunctionFreeHorn.denote φ : FunctionFreeHorn.Term Var Const).toFOTerm arity
  | .atom, φ =>
    (ConstrainedHorn.denote (s := .atom) ((functionFreeTranslation Pred Var Const arity).apply φ) :
      ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var) =
      (FunctionFreeHorn.denote φ : FunctionFreeHorn.Atom Pred Var Const).toConstrainedHorn (arity := arity)
  | .rule, _ => True

theorem denoteApply :
    ∀ {s : FunctionFreeHorn.PhraseSort} (φ : Closed (FunctionFreeHorn.signature Pred Var Const arity) s),
      DenoteApply Pred Var Const arity s φ
  | _, .hole h => h.elim
  | _, .con (FunctionFreeHorn.Constructor.var _) _ => rfl
  | _, .con (FunctionFreeHorn.Constructor.const c) args => by
    change Language.Term.func (L := FunctionFreeHorn.language arity Const) (l := 0) c _ =
      Language.Term.func (L := FunctionFreeHorn.language arity Const) (l := 0) c _
    congr 1
    funext i
    exact i.elim0
  | _, .con (FunctionFreeHorn.Constructor.rule _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.atom p) args => by
    classical
    change (⟨p, List.ofFn fun i => ConstrainedHorn.denote (s := .term)
        ((functionFreeTranslation Pred Var Const arity).apply (args i))⟩ : ConstrainedHorn.Atom _ _ _) =
      ⟨p, (List.ofFn fun i => (FunctionFreeHorn.denote (args i) : FunctionFreeHorn.Term Var Const)).map
        (Term.toFOTerm arity)⟩
    have h : ∀ i, (ConstrainedHorn.denote (s := .term)
        ((functionFreeTranslation Pred Var Const arity).apply (args i)) :
          (FunctionFreeHorn.language arity Const).Term Var) =
        (FunctionFreeHorn.denote (args i) : FunctionFreeHorn.Term Var Const).toFOTerm arity :=
      fun i => denoteApply (args i)
    have hmap : List.map (Term.toFOTerm (Var := Var) arity)
        (List.ofFn fun i => (FunctionFreeHorn.denote (args i) : FunctionFreeHorn.Term Var Const)) =
        List.ofFn fun i => Term.toFOTerm arity (FunctionFreeHorn.denote (args i) : FunctionFreeHorn.Term Var Const) :=
      List.map_ofFn
    refine congrArg (ConstrainedHorn.Atom.mk p) (Eq.trans ?_ hmap.symm)
    exact congrArg List.ofFn (funext h)

attribute [local instance] FunctionFreeHorn.constantsStructure

theorem realize_toFOTerm (v : Var → Const) (t : FunctionFreeHorn.Term Var Const) :
    (t.toFOTerm arity).realize (M := Const) v = t.subst v := by
  cases t <;> rfl

theorem eval_toConstrainedHorn (v : Var → Const) (a : FunctionFreeHorn.Atom Pred Var Const) :
    (a.toConstrainedHorn (arity := arity)).eval v = ((a.subst v).pred, (a.subst v).args) := by
  simp only [FunctionFreeHorn.Atom.toConstrainedHorn, ConstrainedHorn.Atom.eval, FunctionFreeHorn.Atom.subst,
    List.map_map]
  exact Prod.ext rfl (List.map_congr_left fun t _ => realize_toFOTerm v t)

theorem closedUnder_iff [Nonempty Const] {n : ℕ} (head : FunctionFreeHorn.Atom Pred Var Const)
    (body : Fin n → FunctionFreeHorn.Atom Pred Var Const)
    [DecidableEq (FunctionFreeHorn.Atom Pred Var Const)] (I : Set (Pred × List Const)) :
    FunctionFreeHorn.ClosedUnder {g : FunctionFreeHorn.GroundAtom Pred Const | (g.pred, g.args) ∈ I}
        (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const) ↔
      (⟨.atom (head.toConstrainedHorn (arity := arity)), List.ofFn fun i => (body i).toConstrainedHorn (arity := arity),
        ⊤⟩ : ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I := by
  constructor
  · intro hC v _ hb
    change (head.toConstrainedHorn (arity := arity)).eval v ∈ I
    rw [eval_toConstrainedHorn]
    refine hC (fun x => some (v x)) (fun b hb' => ?_) (head.subst v) (FunctionFreeHorn.Atom.matches_subst v head)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb'
    refine ⟨(body i).subst v, ?_, FunctionFreeHorn.Atom.matches_subst v (body i)⟩
    have := hb _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    rwa [eval_toConstrainedHorn] at this
  · intro hH σ hbody g hg
    let τ : Var → Const := fun x => (σ x).getD (Classical.arbitrary Const)
    have hτ : ∀ x c, σ x = some c → τ x = c := fun x c h => by simp [τ, h]
    have := hH τ (fun h => h) (fun b hb => ?_)
    · change (head.toConstrainedHorn (arity := arity)).eval τ ∈ I at this
      rw [eval_toConstrainedHorn] at this
      rw [← FunctionFreeHorn.Atom.Matches.subst_eq hg τ hτ]
      exact this
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      obtain ⟨g', hg', hm⟩ := hbody (body i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      rw [eval_toConstrainedHorn, FunctionFreeHorn.Atom.Matches.subst_eq hm τ hτ]
      exact hg'

theorem closedUnder_iff' [Nonempty Const] {n : ℕ} (head : FunctionFreeHorn.Atom Pred Var Const)
    (body : Fin n → FunctionFreeHorn.Atom Pred Var Const)
    [DecidableEq (FunctionFreeHorn.Atom Pred Var Const)] (I : Set (Pred × List Const))
    (headAtom : ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var)
    (bodyAtoms : Fin n → ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var)
    (h0 : headAtom = head.toConstrainedHorn (arity := arity))
    (h1 : ∀ i, bodyAtoms i = (body i).toConstrainedHorn (arity := arity)) :
    FunctionFreeHorn.ClosedUnder {g : FunctionFreeHorn.GroundAtom Pred Const | (g.pred, g.args) ∈ I}
        (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const) ↔
      (⟨.atom headAtom, List.ofFn bodyAtoms, ⊤⟩ :
        ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I := by
  subst h0
  obtain rfl : bodyAtoms = fun i => (body i).toConstrainedHorn (arity := arity) := funext h1
  exact closedUnder_iff head body I

/-- The translation of a rule holds in an interpretation iff the set of ground atoms of the interpretation is closed under the rule. -/
def HoldsIff (Pred Var Const : Type u) (arity : Pred → ℕ) :
    (s : FunctionFreeHorn.PhraseSort) → Closed (FunctionFreeHorn.signature Pred Var Const arity) s → Prop
  | .rule, φ => ∀ I : Set (Pred × List Const),
    FunctionFreeHorn.ClosedUnder {g : FunctionFreeHorn.GroundAtom Pred Const | (g.pred, g.args) ∈ I}
        (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const) ↔
      (ConstrainedHorn.denote (s := .clause) ((functionFreeTranslation Pred Var Const arity).apply φ) :
        ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I
  | .term, _ => True
  | .atom, _ => True

theorem holdsIff [Nonempty Const] :
    ∀ {s : FunctionFreeHorn.PhraseSort} (φ : Closed (FunctionFreeHorn.signature Pred Var Const arity) s),
      HoldsIff Pred Var Const arity s φ
  | _, .hole h => h.elim
  | _, .con (FunctionFreeHorn.Constructor.var _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.const _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.atom _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.rule n) args => by
    classical
    intro I
    have h0 := denoteApply (args none)
    have h1 : ∀ i : Fin n, (ConstrainedHorn.denote (s := .atom)
        ((functionFreeTranslation Pred Var Const arity).apply (args (some i))) :
          ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var) =
        (FunctionFreeHorn.denote (args (some i)) : FunctionFreeHorn.Atom Pred Var Const).toConstrainedHorn
          (arity := arity) := fun i => denoteApply (args (some i))
    exact closedUnder_iff' (arity := arity) _ _ I _ _ h0 h1

theorem eval_apply (q : Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom) (v : Var → Const) :
    (ConstrainedHorn.denote (s := .atom) ((functionFreeTranslation Pred Var Const arity).apply q) :
      ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var).eval v =
    (((FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).subst v).pred,
      ((FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).subst v).args) := by
  have h : (ConstrainedHorn.denote (s := .atom) ((functionFreeTranslation Pred Var Const arity).apply q) :
      ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var) =
      (FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).toConstrainedHorn (arity := arity) :=
    denoteApply q
  rw [h]
  exact eval_toConstrainedHorn v _

end functionFreeTranslation

open functionFreeTranslation in
/-- A rule becomes a clause with the constraint `⊤`. -/
noncomputable def localOfFunctionFree (Pred Var Const : Type u) [Nonempty Const] (arity : Pred → ℕ) :
    letI := FunctionFreeHorn.constantsStructure arity Const
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (ConstrainedHorn.syntacticLogic (FunctionFreeHorn.language arity Const) Const Pred Var arity) :=
  letI := FunctionFreeHorn.constantsStructure arity Const
  { translation := functionFreeTranslation Pred Var Const arity
    onSort_sentence := rfl
    onSort_query := rfl
    isTheory_image := fun _ _ => trivial
    entails_iff := fun T q _ => by
      have hmod : ∀ I : Set (Pred × List Const),
          (∀ c ∈ ((fun φ => ((functionFreeTranslation Pred Var Const arity).apply (s := .rule) φ).castSort rfl) '' T :
              Set (Closed (ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity) .clause)),
            (ConstrainedHorn.denote (s := .clause) c :
              ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I) ↔
            ∀ φ ∈ T, FunctionFreeHorn.ClosedUnder {g : FunctionFreeHorn.GroundAtom Pred Const | (g.pred, g.args) ∈ I}
              (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const) := by
        intro I
        constructor
        · intro h φ hφ
          exact (holdsIff φ I).2 (h _ ⟨φ, hφ, rfl⟩)
        · rintro h _ ⟨φ, hφ, rfl⟩
          exact (holdsIff φ I).1 (h φ hφ)
      change (∀ I : Set (Pred × List Const), (∀ c ∈ _, (ConstrainedHorn.denote (s := .clause) c :
            ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I) →
          ∀ v : Var → Const, (ConstrainedHorn.denote (s := .atom) ((functionFreeTranslation Pred Var Const arity).apply q) :
            ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var).eval v ∈ I) ↔
        ∀ M : Set (FunctionFreeHorn.GroundAtom Pred Const), (∀ φ ∈ T, FunctionFreeHorn.ClosedUnder M
            (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const)) →
          ∀ σ g, (FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).Matches σ g → g ∈ M
      constructor
      · intro h M hM σ g hg
        have := h {p | (⟨p.1, p.2⟩ : FunctionFreeHorn.GroundAtom Pred Const) ∈ M} ((hmod _).2 hM)
          (fun x => (σ x).getD (Classical.arbitrary Const))
        have h2 := Eq.mp (congrArg (· ∈ {p : Pred × List Const | (⟨p.1, p.2⟩ : FunctionFreeHorn.GroundAtom Pred Const) ∈ M})
          (eval_apply q _)) this
        have e := FunctionFreeHorn.Atom.Matches.subst_eq hg (fun x => (σ x).getD (Classical.arbitrary Const))
          (fun x c h => by simp [h])
        exact Eq.mp (congrArg (· ∈ M) e) h2
      · intro h I hI v
        refine Eq.mpr (congrArg (· ∈ I) (eval_apply q v)) ?_
        exact h _ ((hmod I).1 hI) (fun x => some (v x)) _ (FunctionFreeHorn.Atom.matches_subst v _) }


end ConstrainedHorn

end Cslib.Logic
