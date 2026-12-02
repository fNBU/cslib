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

/-- The structure on `Option Const` in which each constant denotes `some` of itself and no relation holds. -/
@[instance_reducible]
def optionStructure (arity : Pred → ℕ) (Const : Type u) :
    (FunctionFreeHorn.language arity Const).Structure (Option Const) where
  funMap := fun {n} => match n with
    | 0 => fun c _ => some c
    | _ + 1 => fun f _ => PEmpty.elim f
  RelMap := fun _ _ => False

attribute [local instance] optionStructure

/-- The value of a term under an assignment of the variables to `Option Const`. -/
def termValue (v : Var → Option Const) : FunctionFreeHorn.Term Var Const → Option Const
  | .var x => v x
  | .const c => some c

theorem realize_toFOTerm (v : Var → Option Const) (t : FunctionFreeHorn.Term Var Const) :
    (t.toFOTerm arity).realize (M := Option Const) v = termValue v t := by
  cases t <;> rfl

theorem eval_toConstrainedHorn (v : Var → Option Const) (a : FunctionFreeHorn.Atom Pred Var Const) :
    (a.toConstrainedHorn (arity := arity)).eval v = (a.pred, a.args.map (termValue v)) := by
  simp only [FunctionFreeHorn.Atom.toConstrainedHorn, ConstrainedHorn.Atom.eval, List.map_map]
  exact Prod.ext rfl (List.map_congr_left fun t _ => realize_toFOTerm v t)

theorem forall₂_denotes_iff (σ : Var → Option Const) :
    ∀ (ts : List (FunctionFreeHorn.Term Var Const)) (cs : List Const),
      List.Forall₂ (FunctionFreeHorn.Term.Denotes σ) ts cs ↔ ts.map (termValue σ) = cs.map some
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | t :: ts, c :: cs => by
    rw [List.forall₂_cons, forall₂_denotes_iff σ ts cs, List.map_cons, List.map_cons, List.cons.injEq]
    refine and_congr ?_ Iff.rfl
    cases t <;> simp [FunctionFreeHorn.Term.Denotes, termValue]

theorem matches_iff (σ : Var → Option Const) (a : FunctionFreeHorn.Atom Pred Var Const)
    (g : FunctionFreeHorn.GroundAtom Pred Const) :
    a.Matches σ g ↔ a.pred = g.pred ∧ a.args.map (termValue σ) = g.args.map some :=
  and_congr Iff.rfl (forall₂_denotes_iff σ _ _)

theorem exists_map_some (l : List (Option Const)) (h : ∀ y ∈ l, y.isSome) : ∃ cs : List Const, l = cs.map some := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 (h y (List.mem_cons_self))
    obtain ⟨cs, rfl⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨c :: cs, rfl⟩

/-- The ground atoms whose atoms with constants wrapped in `some` are in the interpretation. -/
def groundOf (I : Set (Pred × List (Option Const))) : Set (FunctionFreeHorn.GroundAtom Pred Const) :=
  {g | (g.pred, g.args.map some) ∈ I}

/-- The interpretation containing the atoms of ground atoms with constants wrapped in `some`. -/
def interpOf (M : Set (FunctionFreeHorn.GroundAtom Pred Const)) : Set (Pred × List (Option Const)) :=
  {p | ∃ cs : List Const, p.2 = cs.map some ∧ (⟨p.1, cs⟩ : FunctionFreeHorn.GroundAtom Pred Const) ∈ M}

theorem holds_to_closedUnder {n : ℕ} (head : FunctionFreeHorn.Atom Pred Var Const)
    (body : Fin n → FunctionFreeHorn.Atom Pred Var Const)
    [DecidableEq (FunctionFreeHorn.Atom Pred Var Const)] (I : Set (Pred × List (Option Const)))
    (hH : (⟨.atom (head.toConstrainedHorn (arity := arity)), List.ofFn fun i => (body i).toConstrainedHorn (arity := arity),
        ⊤⟩ : ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I) :
    FunctionFreeHorn.ClosedUnder (groundOf I)
      (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const) := by
  intro σ hbody g hg
  have := hH σ (fun h => h) (fun b hb => ?_)
  · change (head.toConstrainedHorn (arity := arity)).eval σ ∈ I at this
    rw [eval_toConstrainedHorn] at this
    obtain ⟨hp, ha⟩ := (matches_iff σ head g).1 hg
    change (g.pred, g.args.map some) ∈ I
    rw [← hp, ← ha]
    exact this
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    obtain ⟨g', hg', hm⟩ := hbody (body i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    obtain ⟨hp, ha⟩ := (matches_iff σ _ g').1 hm
    rw [eval_toConstrainedHorn, hp, ha]
    exact hg'

open scoped Classical in
theorem closedUnder_to_holds {n : ℕ} (head : FunctionFreeHorn.Atom Pred Var Const)
    (body : Fin n → FunctionFreeHorn.Atom Pred Var Const)
    (hsafe : (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const).Safe)
    (M : Set (FunctionFreeHorn.GroundAtom Pred Const))
    (hC : FunctionFreeHorn.ClosedUnder M (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const)) :
    (⟨.atom (head.toConstrainedHorn (arity := arity)), List.ofFn fun i => (body i).toConstrainedHorn (arity := arity),
        ⊤⟩ : ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds (interpOf M) := by
  intro v _ hb
  have hbm : ∀ i, ∃ g ∈ M, (body i).Matches v g := fun i => by
    have := hb _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [eval_toConstrainedHorn] at this
    obtain ⟨cs, hcs, hmem⟩ := this
    exact ⟨⟨(body i).pred, cs⟩, hmem, (matches_iff v _ _).2 ⟨rfl, hcs⟩⟩
  have hsome : ∀ y ∈ head.args.map (termValue v), y.isSome := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    cases t with
    | const c => rfl
    | var x =>
      have hx : x ∈ head.vars := FunctionFreeHorn.Atom.mem_vars.2 ⟨_, ht, Finset.mem_singleton_self x⟩
      obtain ⟨b, hb', hxb⟩ := Finset.mem_biUnion.1 (hsafe hx)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb'
      obtain ⟨t', ht', hxt⟩ := FunctionFreeHorn.Atom.mem_vars.1 hxb
      obtain rfl : t' = .var x := by
        cases t' with
        | var y => rw [Finset.mem_singleton.1 hxt]
        | const _ => exact absurd hxt (Finset.notMem_empty x)
      obtain ⟨g, -, hm⟩ := hbm i
      obtain ⟨-, ha⟩ := (matches_iff v _ _).1 hm
      have hy : termValue v (.var x) ∈ (g.args.map some) :=
        ha ▸ List.mem_map_of_mem ht'
      obtain ⟨c, -, hc⟩ := List.mem_map.1 hy
      change (v x).isSome
      have hc' : v x = some c := hc.symm
      rw [hc']
      rfl
  obtain ⟨cs, hcs⟩ := exists_map_some _ hsome
  have hmem := hC v (fun b hb' => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb'
    exact hbm i) ⟨head.pred, cs⟩ ((matches_iff v _ _).2 ⟨rfl, hcs⟩)
  change (head.toConstrainedHorn (arity := arity)).eval v ∈ interpOf M
  rw [eval_toConstrainedHorn]
  exact ⟨cs, hcs, hmem⟩

open scoped Classical in
theorem holds_to_closedUnder' {n : ℕ} (head : FunctionFreeHorn.Atom Pred Var Const)
    (body : Fin n → FunctionFreeHorn.Atom Pred Var Const) (I : Set (Pred × List (Option Const)))
    (headAtom : ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var)
    (bodyAtoms : Fin n → ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var)
    (h0 : headAtom = head.toConstrainedHorn (arity := arity))
    (h1 : ∀ i, bodyAtoms i = (body i).toConstrainedHorn (arity := arity))
    (hH : (⟨.atom headAtom, List.ofFn bodyAtoms, ⊤⟩ :
      ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I) :
    FunctionFreeHorn.ClosedUnder (groundOf I)
      (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const) := by
  subst h0
  obtain rfl : bodyAtoms = fun i => (body i).toConstrainedHorn (arity := arity) := funext h1
  exact holds_to_closedUnder head body I hH

open scoped Classical in
theorem closedUnder_to_holds' {n : ℕ} (head : FunctionFreeHorn.Atom Pred Var Const)
    (body : Fin n → FunctionFreeHorn.Atom Pred Var Const)
    (headAtom : ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var)
    (bodyAtoms : Fin n → ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var)
    (h0 : headAtom = head.toConstrainedHorn (arity := arity))
    (h1 : ∀ i, bodyAtoms i = (body i).toConstrainedHorn (arity := arity))
    (hsafe : (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const).Safe)
    (M : Set (FunctionFreeHorn.GroundAtom Pred Const))
    (hC : FunctionFreeHorn.ClosedUnder M (⟨head, Finset.univ.image body⟩ : FunctionFreeHorn.Rule Pred Var Const)) :
    (⟨.atom headAtom, List.ofFn bodyAtoms, ⊤⟩ :
      ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds (interpOf M) := by
  subst h0
  obtain rfl : bodyAtoms = fun i => (body i).toConstrainedHorn (arity := arity) := funext h1
  exact closedUnder_to_holds head body hsafe M hC

open scoped Classical in
/-- The two directions of the correspondence between the closure of a set of ground atoms under a rule and the satisfaction of its translation. -/
def HoldsIff (Pred Var Const : Type u) (arity : Pred → ℕ) :
    (s : FunctionFreeHorn.PhraseSort) → Closed (FunctionFreeHorn.signature Pred Var Const arity) s → Prop
  | .rule, φ =>
    (∀ I : Set (Pred × List (Option Const)),
      (ConstrainedHorn.denote (s := .clause) ((functionFreeTranslation Pred Var Const arity).apply φ) :
        ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I →
      FunctionFreeHorn.ClosedUnder (groundOf I) (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const)) ∧
    ((FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const).Safe →
      ∀ M : Set (FunctionFreeHorn.GroundAtom Pred Const),
      FunctionFreeHorn.ClosedUnder M (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const) →
      (ConstrainedHorn.denote (s := .clause) ((functionFreeTranslation Pred Var Const arity).apply φ) :
        ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds (interpOf M))
  | .term, _ => True
  | .atom, _ => True

open scoped Classical in
theorem holdsIff :
    ∀ {s : FunctionFreeHorn.PhraseSort} (φ : Closed (FunctionFreeHorn.signature Pred Var Const arity) s),
      HoldsIff Pred Var Const arity s φ
  | _, .hole h => h.elim
  | _, .con (FunctionFreeHorn.Constructor.var _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.const _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.atom _) _ => trivial
  | _, .con (FunctionFreeHorn.Constructor.rule n) args => by
    have h0 := denoteApply (args none)
    have h1 : ∀ i : Fin n, (ConstrainedHorn.denote (s := .atom)
        ((functionFreeTranslation Pred Var Const arity).apply (args (some i))) :
          ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var) =
        (FunctionFreeHorn.denote (args (some i)) : FunctionFreeHorn.Atom Pred Var Const).toConstrainedHorn
          (arity := arity) := fun i => denoteApply (args (some i))
    exact ⟨fun I hH => holds_to_closedUnder' (arity := arity) _ _ I _ _ h0 h1 hH,
      fun hsafe M hC => closedUnder_to_holds' (arity := arity) _ _ _ _ h0 h1 hsafe M hC⟩

theorem eval_apply (q : Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom) (v : Var → Option Const) :
    (ConstrainedHorn.denote (s := .atom) ((functionFreeTranslation Pred Var Const arity).apply q) :
      ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var).eval v =
    ((FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).pred,
      (FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).args.map (termValue v)) := by
  have h : (ConstrainedHorn.denote (s := .atom) ((functionFreeTranslation Pred Var Const arity).apply q) :
      ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var) =
      (FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).toConstrainedHorn (arity := arity) :=
    denoteApply q
  rw [h]
  exact eval_toConstrainedHorn v _

end functionFreeTranslation

open functionFreeTranslation in
/-- A rule becomes a clause with the constraint `⊤`; the background structure is `Option Const`, in which `none` is named by no constant. -/
noncomputable def localOfFunctionFree (Pred Var Const : Type u) (arity : Pred → ℕ) :
    letI := optionStructure arity Const
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (ConstrainedHorn.syntacticLogic (FunctionFreeHorn.language arity Const) (Option Const) Pred Var arity) :=
  letI := optionStructure arity Const
  { translation := functionFreeTranslation Pred Var Const arity
    onSort_sentence := rfl
    onSort_query := rfl
    isTheory_image := fun _ _ => trivial
    entails_iff := fun T q hT => by
      change (∀ I : Set (Pred × List (Option Const)),
          (∀ c ∈ ((fun φ => ((functionFreeTranslation Pred Var Const arity).apply (s := .rule) φ).castSort rfl) '' T :
              Set (Closed (ConstrainedHorn.signature (FunctionFreeHorn.language arity Const) Pred Var arity) .clause)),
            (ConstrainedHorn.denote (s := .clause) c :
              ConstrainedHorn.Clause (FunctionFreeHorn.language arity Const) Pred Var).Holds I) →
          ∀ v : Var → Option Const, (ConstrainedHorn.denote (s := .atom)
            ((functionFreeTranslation Pred Var Const arity).apply q) :
            ConstrainedHorn.Atom (FunctionFreeHorn.language arity Const) Pred Var).eval v ∈ I) ↔
        ∀ M : Set (FunctionFreeHorn.GroundAtom Pred Const), (∀ φ ∈ T, FunctionFreeHorn.ClosedUnder M
            (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const)) →
          ∀ σ : Var → Option Const, ∃ g ∈ M, (FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const).Matches σ g
      constructor
      · intro h M hM σ
        have hI := h (interpOf M) (by
          rintro _ ⟨φ, hφ, rfl⟩
          exact (holdsIff φ).2 (hT.2 φ hφ) M (hM φ hφ)) σ
        have h2 := Eq.mp (congrArg (· ∈ interpOf M) (eval_apply q σ)) hI
        obtain ⟨cs, hcs, hmem⟩ := h2
        exact ⟨⟨_, cs⟩, hmem, (matches_iff σ _ _).2 ⟨rfl, hcs⟩⟩
      · intro h I hI v
        have hM : ∀ φ ∈ T, FunctionFreeHorn.ClosedUnder (groundOf I)
            (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const) := fun φ hφ =>
          (holdsIff φ).1 I (hI _ ⟨φ, hφ, rfl⟩)
        obtain ⟨g, hg, hm⟩ := h (groundOf I) hM v
        obtain ⟨hp, ha⟩ := (matches_iff v _ _).1 hm
        refine Eq.mpr (congrArg (· ∈ I) (eval_apply q v)) ?_
        exact (congrArg₂ (fun p a => (p, a) ∈ I) hp.symm ha.symm).mp hg }

end ConstrainedHorn

end Cslib.Logic
