/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrderHorn.FirstOrder
public import Cslib.Logics.HornEquality.Basic

/-! # Horn programs with function symbols embed in Horn clauses with equality

A program without equality is a set of rules that use only relation atoms. A ground query becomes
the same atom, read with variables that do not occur.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {Var : Type w}

/-- An atom without equality as an atom. -/
def ofAtom (a : FirstOrderHorn.Atom L Var) : Atom L Var :=
  .rel a.rel a.args

/-- A rule without equality as a rule. -/
def ofRule (r : FirstOrderHorn.Rule L Var) : Rule L Var :=
  ⟨ofAtom r.head, r.body.map ofAtom⟩

/-- A ground atom as an atom in which no variable occurs. -/
def ofGroundAtom (g : FirstOrderHorn.GroundAtom L) : Atom L Var :=
  .rel g.rel fun i => (g.args i).relabel Empty.elim

/-- The Herbrand structure on the closed terms extended by `★`, lifted to universe `max u v`. -/
@[instance_reducible]
private def herbrandStructure (S : Set (FirstOrderHorn.HerbrandAtom L)) :
    L.Structure (ULift.{v} (L.Term Unit)) where
  funMap f ts := ⟨Term.func f fun i => (ts i).down⟩
  RelMap r ts := (⟨_, r, fun i => (ts i).down⟩ : FirstOrderHorn.HerbrandAtom L) ∈ S

private theorem realize_down (S : Set (FirstOrderHorn.HerbrandAtom L)) {α : Type*} (t : L.Term α)
    (σ : α → ULift.{v} (L.Term Unit)) :
    (@Term.realize L _ (herbrandStructure S) α σ t).down = t.subst fun x => (σ x).down := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.realize, Term.subst]
    exact congrArg (Term.func f) (funext ih)

private theorem realize_down_empty (S : Set (FirstOrderHorn.HerbrandAtom L)) (t : L.Term Empty)
    (σ : Empty → ULift.{v} (L.Term Unit)) :
    (@Term.realize L _ (herbrandStructure S) Empty σ t).down = t.relabel Empty.elim := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    simp only [Term.realize, Term.relabel]
    exact congrArg (Term.func f) (funext ih)

private theorem holds_ofAtom {M : Type*} [L.Structure M] (a : FirstOrderHorn.Atom L Var)
    (v : Var → M) :
    (ofAtom a).Holds M v ↔ Structure.RelMap a.rel (fun i => (a.args i).realize v) := by
  simp [ofAtom, Atom.Holds, Atom.toFormula]

private theorem holds_ofGroundAtom {M : Type*} [L.Structure M] (g : FirstOrderHorn.GroundAtom L)
    (v : Var → M) :
    (ofGroundAtom (Var := Var) g).Holds M v ↔
      Structure.RelMap g.rel (fun i => (g.args i).realize (default : Empty → M)) := by
  simp only [ofGroundAtom, Atom.Holds, Atom.toFormula, Formula.realize_rel, Term.realize_relabel]
  have : v ∘ Empty.elim = (default : Empty → M) := Subsingleton.elim _ _
  rw [this]

private theorem derives_holds {P : FirstOrderHorn.Program L Var}
    {M : Type*} [L.Structure M] (hM : ∀ r ∈ P.rules, (ofRule r).Holds M)
    {a : FirstOrderHorn.HerbrandAtom L} (h : P.Derives a) (w : Unit → M) :
    Structure.RelMap a.rel (fun i => (a.args i).realize w) := by
  induction h with
  | @rule r hr σ _ ih =>
    have key : ∀ a : FirstOrderHorn.Atom L Var,
        (ofAtom a).Holds M (fun x => (σ x).realize w) ↔
        Structure.RelMap (a.subst σ).rel
          (fun i => ((a.subst σ).args i).realize w) := fun a => by
      rw [holds_ofAtom]
      simp only [FirstOrderHorn.Atom.subst, Term.realize_subst]
    refine (key r.head).1 (hM r hr _ fun b hb => ?_)
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact (key b').2 (ih b' hb')

/-- Horn programs with function symbols over `L` embed in Horn clauses with equality over `L`. -/
def ofFirstOrderHorn (L : Language.{u, v}) (Var : Type w) :
    (FirstOrderHorn.entailmentSystem L Var).ConservativeTranslation (entailmentSystem L Var) where
  onTheory P := ofRule '' P.rules
  onQuery := ofGroundAtom
  entails_iff P g := by
    refine Iff.trans ?_ (FirstOrderHorn.entails_iff_derives P g).symm
    constructor
    · intro h
      let inst : L.Structure (ULift.{v} (L.Term Unit)) :=
        herbrandStructure {a | FirstOrderHorn.Program.Derives P a}
      have hmod : ∀ r ∈ ofRule '' P.rules, r.Holds (ULift.{v} (L.Term Unit)) := by
        rintro _ ⟨r, hr, rfl⟩ v hv
        refine (holds_ofAtom r.head v).2 ?_
        change FirstOrderHorn.Program.Derives P
          ⟨_, r.head.rel, fun i => (Term.realize v (r.head.args i)).down⟩
        simp only [realize_down]
        refine FirstOrderHorn.Program.Derives.rule hr (fun x => (v x).down) fun b hb => ?_
        have := (holds_ofAtom b v).1 (hv _ (List.mem_map_of_mem hb))
        change FirstOrderHorn.Program.Derives P
          ⟨_, b.rel, fun i => (Term.realize v (b.args i)).down⟩ at this
        simp only [realize_down] at this
        exact this
      have h3 : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
          (∀ r ∈ ofRule '' P.rules, r.Holds M) → ∀ v : Var → M, (ofGroundAtom g).Holds M v := h
      have h2 := (holds_ofGroundAtom (Var := Var) (M := ULift.{v} (L.Term Unit)) g
        (fun _ => ⟨Term.var ()⟩)).1
        (@h3 (ULift.{v} (L.Term Unit)) _ ⟨⟨Term.var ()⟩⟩ hmod (fun _ => ⟨Term.var ()⟩))
      simp only [Structure.RelMap, inst, Set.mem_ofPred_eq] at h2
      simp only [realize_down_empty] at h2
      exact h2
    · intro h M _ hne hM v
      refine (holds_ofGroundAtom (Var := Var) (M := M) g v).2 ?_
      have := derives_holds (fun r hr => hM _ ⟨r, hr, rfl⟩) h (fun _ => Classical.choice hne)
      simp only [FirstOrderHorn.GroundAtom.toHerbrand, Term.realize_relabel] at this
      have e : (fun _ => Classical.choice hne : Unit → M) ∘ Empty.elim = default :=
        Subsingleton.elim _ _
      rw [e] at this
      exact this

end Cslib.Logic.HornEquality
