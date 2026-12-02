/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HornEquality.localOfFirstOrderHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace HornEquality

/-- The translation that sends every constructor to itself. -/
def firstOrderHornTranslation (L : Language.{u, u}) (Var : Type u) :
    Translation (FirstOrderHorn.signature L Var) (HornEquality.signature L Var) where
  onSort
    | .term => .term
    | .atom => .atom
    | .rule => .rule
  template
    | .var x => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.var x) fun p => p.elim
    | .func f => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.func f) fun i => .hole ⟨i, rfl⟩
    | .rel R => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.rel R) fun i => .hole ⟨i, rfl⟩
    | .rule n => Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.rule n) fun p => .hole ⟨p, rfl⟩

variable {L : Language.{u, u}} {Var : Type u}

private def atomOf (a : FirstOrderHorn.Atom L Var) : HornEquality.Atom L Var := .rel a.rel a.args

private def ruleOf (r : FirstOrderHorn.Rule L Var) : HornEquality.Rule L Var :=
  ⟨atomOf r.head, r.body.map atomOf⟩

private def denotationOf : (s : FirstOrderHorn.PhraseSort) → FirstOrderHorn.Denotation L Var s →
    HornEquality.Denotation L Var ((firstOrderHornTranslation L Var).onSort s)
  | .term, t => t
  | .atom, a => atomOf a
  | .rule, r => ruleOf r

private theorem denote_apply :
    ∀ {s : FirstOrderHorn.PhraseSort} (φ : Closed (FirstOrderHorn.signature L Var) s),
      HornEquality.denote ((firstOrderHornTranslation L Var).apply φ) =
        denotationOf s (FirstOrderHorn.denote φ)
  | _, .hole h => h.elim
  | _, .con (FirstOrderHorn.Constructor.var x) _ => rfl
  | _, .con (FirstOrderHorn.Constructor.func f) args => by
    change Language.Term.func f _ = Language.Term.func f _
    congr 1
    funext i
    exact denote_apply (args i)
  | _, .con (FirstOrderHorn.Constructor.rel R) args => by
    change HornEquality.Atom.rel R _ = atomOf ⟨_, R, _⟩
    simp only [atomOf]
    congr 1
    funext i
    exact denote_apply (args i)
  | _, .con (FirstOrderHorn.Constructor.rule n) args => by
    change (⟨HornEquality.denote ((firstOrderHornTranslation L Var).apply (args none)),
      List.ofFn fun i => HornEquality.denote ((firstOrderHornTranslation L Var).apply (args (some i)))⟩ :
        HornEquality.Rule L Var) = ruleOf ⟨FirstOrderHorn.denote (args none),
          List.ofFn fun i => FirstOrderHorn.denote (args (some i))⟩
    refine congrArg₂ HornEquality.Rule.mk (denote_apply (args none)) ?_
    change _ = List.map atomOf (List.ofFn fun i : Fin n => FirstOrderHorn.denote (args (some i)))
    refine Eq.trans ?_ List.map_ofFn.symm
    exact congrArg List.ofFn (funext fun i => denote_apply (args (some i)))

@[instance_reducible]
private def herbrandStructure (S : Set (FirstOrderHorn.Atom L (Var ⊕ Unit))) :
    L.Structure (ULift.{u} (L.Term (Var ⊕ Unit))) where
  funMap f ts := ⟨Term.func f fun i => (ts i).down⟩
  RelMap r ts := (⟨_, r, fun i => (ts i).down⟩ : FirstOrderHorn.Atom L (Var ⊕ Unit)) ∈ S

private theorem realize_down (S : Set (FirstOrderHorn.Atom L (Var ⊕ Unit))) {α : Type*} (t : L.Term α)
    (σ : α → ULift.{u} (L.Term (Var ⊕ Unit))) :
    (@Term.realize L _ (herbrandStructure S) α σ t).down = t.subst fun x => (σ x).down := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.realize, Term.subst]
    exact congrArg (Term.func f) (funext ih)

private theorem holds_atomOf {M : Type*} [L.Structure M] (a : FirstOrderHorn.Atom L Var)
    (v : Var → M) :
    (atomOf a).Holds M v ↔ Structure.RelMap a.rel (fun i => (a.args i).realize v) := by
  simp [atomOf, HornEquality.Atom.Holds, HornEquality.Atom.toFormula]

private theorem derives_holds {R : Set (FirstOrderHorn.Rule L Var)}
    {M : Type*} [L.Structure M] (hM : ∀ r ∈ R, (ruleOf r).Holds M)
    {a : FirstOrderHorn.Atom L (Var ⊕ Unit)} (h : FirstOrderHorn.ExtendedDerives R a) (w : Var ⊕ Unit → M) :
    Structure.RelMap a.rel (fun i => (a.args i).realize w) := by
  induction h with
  | @rule r hr σ _ ih =>
    have key : ∀ a : FirstOrderHorn.Atom L Var,
        (atomOf a).Holds M (fun x => (σ x).realize w) ↔
        Structure.RelMap (a.subst σ).rel (fun i => ((a.subst σ).args i).realize w) := fun a => by
      rw [holds_atomOf]
      simp only [FirstOrderHorn.Atom.subst, Term.realize_subst]
    refine (key r.head).1 (hM r hr _ fun b hb => ?_)
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact (key b').2 (ih b' hb')

/-- Entailment of a query by Horn clauses with equality is derivability of the query with its variables as constants. -/
private theorem entails_atomOf_iff (R : Set (FirstOrderHorn.Rule L Var)) (a : FirstOrderHorn.Atom L Var) :
    (HornEquality.entailmentSystem L Var).Entails (ruleOf '' R) (atomOf a) ↔
      FirstOrderHorn.ExtendedDerives R (a.subst FirstOrderHorn.queryConstants) := by
  constructor
  · intro h
    let inst : L.Structure (ULift.{u} (L.Term (Var ⊕ Unit))) :=
      herbrandStructure {b | FirstOrderHorn.ExtendedDerives R b}
    have hmod : ∀ r ∈ ruleOf '' R, r.Holds (ULift.{u} (L.Term (Var ⊕ Unit))) := by
      rintro _ ⟨r, hr, rfl⟩ v hv
      refine (holds_atomOf r.head v).2 ?_
      change FirstOrderHorn.ExtendedDerives R ⟨_, r.head.rel, fun i => (Term.realize v (r.head.args i)).down⟩
      simp only [realize_down]
      refine FirstOrderHorn.ExtendedDerives.rule hr (fun x => (v x).down) fun b hb => ?_
      have := (holds_atomOf b v).1 (hv _ (List.mem_map_of_mem hb))
      change FirstOrderHorn.ExtendedDerives R ⟨_, b.rel, fun i => (Term.realize v (b.args i)).down⟩ at this
      simp only [realize_down] at this
      exact this
    have h1 := @h (ULift.{u} (L.Term (Var ⊕ Unit))) inst ⟨⟨Term.var (Sum.inr ())⟩⟩ hmod
      (fun x => (⟨FirstOrderHorn.queryConstants x⟩ : ULift.{u} (L.Term (Var ⊕ Unit))))
    have h2 := (holds_atomOf (M := ULift.{u} (L.Term (Var ⊕ Unit))) a _).1 h1
    simp only [Structure.RelMap, inst, Set.mem_ofPred_eq, realize_down] at h2
    exact h2
  · intro h M _ hne hM v
    refine (holds_atomOf a v).2 ?_
    have := derives_holds (fun r hr => hM _ ⟨r, hr, rfl⟩) h (Sum.elim v fun _ => Classical.choice hne)
    simpa only [FirstOrderHorn.Atom.subst, Term.realize_subst, Term.realize, FirstOrderHorn.queryConstants,
      Sum.elim_inl] using this

end HornEquality

/-- Every constructor is translated to itself. -/
def HornEquality.localOfFirstOrderHorn (L : Language.{u, u}) (Var : Type u) :
    LocalEmbedding (FirstOrderHorn.syntacticLogic L Var) (HornEquality.syntacticLogic L Var) where
  translation := HornEquality.firstOrderHornTranslation L Var
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    have himage : HornEquality.denote '' ((HornEquality.firstOrderHornTranslation L Var).applyCast rfl '' T) =
        HornEquality.ruleOf '' (FirstOrderHorn.denote '' T) := by
      ext r
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨_, ⟨φ, hφ, rfl⟩, (HornEquality.denote_apply φ).symm⟩
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨_, ⟨φ, hφ, rfl⟩, HornEquality.denote_apply φ⟩
    have hq : HornEquality.denote ((HornEquality.firstOrderHornTranslation L Var).applyCast rfl q) =
        HornEquality.atomOf (FirstOrderHorn.denote q) := HornEquality.denote_apply q
    refine (Iff.of_eq (congrArg₂ (HornEquality.entailmentSystem L Var).Entails himage hq)).trans ?_
    exact (HornEquality.entails_atomOf_iff (FirstOrderHorn.denote '' T) _).trans
      (FirstOrderHorn.entails_iff_extendedDerives T q).symm

end Cslib.Logic
