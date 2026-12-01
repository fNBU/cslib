/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrderHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in Horn programs with function symbols

A function-free program over predicates `Pred` and constants `Const` is a Horn program over
`language Pred Const`, whose only function symbols are the constants. Input facts become rules
with an empty body.

## Main definitions

- `Atom.toFirstOrderHorn`, `GroundAtom.toFirstOrderHorn`, `Rule.toFirstOrderHorn` : the
  translation of syntax.
- `toFirstOrderHorn` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u

variable {Pred Var Const : Type u}

/-- An atom as an atom over `language Pred Const`. -/
def Atom.toFirstOrderHorn (a : Atom Pred Var Const) :
    FirstOrderHorn.Atom (language Pred Const) Var :=
  ⟨a.args.length, a.pred, fun i => a.args[i].toFOTerm Pred⟩

/-- A ground atom as an atom over `language Pred Const` with variables in `α`. -/
def GroundAtom.toFirstOrderHorn {α : Type*} (g : GroundAtom Pred Const) :
    FirstOrderHorn.Atom (language Pred Const) α :=
  ⟨g.args.length, g.pred, fun i => constTerm g.args[i]⟩

/-- A rule as a rule over `language Pred Const`. -/
noncomputable def Rule.toFirstOrderHorn (r : Rule Pred Var Const) :
    FirstOrderHorn.Rule (language Pred Const) Var :=
  ⟨r.head.toFirstOrderHorn, r.body.toList.map Atom.toFirstOrderHorn⟩

open FirstOrder FirstOrder.Language in
private theorem subst_constTerm {α β : Type*} (c : Const) (σ : α → (language Pred Const).Term β) :
    (constTerm (Pred := Pred) (α := α) c).subst σ = constTerm c := by
  change Term.func (L := language Pred Const) (l := 0) c _ =
    Term.func (L := language Pred Const) (l := 0) c _
  exact congrArg _ (funext fun i => i.elim0)

open FirstOrder FirstOrder.Language in
private theorem relabel_constTerm {α β : Type*} (c : Const) (f : α → β) :
    (constTerm (Pred := Pred) (α := α) c).relabel f = constTerm c := by
  change Term.func (L := language Pred Const) (l := 0) c _ =
    Term.func (L := language Pred Const) (l := 0) c _
  exact congrArg _ (funext fun i => i.elim0)

open FirstOrder FirstOrder.Language in
private theorem constTerm_injective {α : Type*} :
    Function.Injective (constTerm (Pred := Pred) (Const := Const) (α := α)) := by
  intro a b h
  change Term.func (L := language Pred Const) (l := 0) a _ =
    Term.func (L := language Pred Const) (l := 0) b _ at h
  injection h

open FirstOrder FirstOrder.Language in
private theorem exists_constTerm_subst (c : Const) (t : (language Pred Const).Term Unit) :
    ∃ c', t.subst (fun _ => constTerm (Pred := Pred) (α := Unit) c) =
      constTerm (Pred := Pred) (α := Unit) c' := by
  cases t with
  | var x => exact ⟨c, rfl⟩
  | func f ts =>
    rename_i l
    cases l with
    | zero =>
      refine ⟨f, ?_⟩
      change Term.func (L := language Pred Const) (l := 0) f _ =
        Term.func (L := language Pred Const) (l := 0) f _
      exact congrArg _ (funext fun i => Fin.elim0 i)
    | succ n => exact (f : PEmpty).elim

open FirstOrder FirstOrder.Language in
private theorem term_subst_subst {α β γ : Type*} (t : (language Pred Const).Term α)
    (σ : α → (language Pred Const).Term β) (τ : β → (language Pred Const).Term γ) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t with
  | var x => rfl
  | func f ts ih => exact congrArg _ (funext ih)

private theorem atom_ext {α : Type*} {n m : ℕ} (r : Pred)
    (f : Fin n → (language Pred Const).Term α) (g : Fin m → (language Pred Const).Term α)
    (h : n = m) (hf : ∀ i, f i = g (Fin.cast h i)) :
    (⟨n, r, f⟩ : FirstOrderHorn.Atom (language Pred Const) α) = ⟨m, r, g⟩ := by
  subst h
  exact congrArg _ (funext hf)

private theorem heq_fin_fun {α : Type*} {n m : ℕ} (h : n = m) {f : Fin n → α} {g : Fin m → α}
    (hfg : HEq f g) (i : Fin n) : f i = g (Fin.cast h i) := by
  subst h
  exact congrFun (eq_of_heq hfg) i

private theorem toFO_injective {α : Type*} :
    Function.Injective (GroundAtom.toFirstOrderHorn (Pred := Pred) (Const := Const) (α := α)) := by
  rintro ⟨p, as⟩ ⟨q, bs⟩ h
  obtain ⟨h1, h2, h3⟩ := FirstOrderHorn.Atom.mk.inj h
  have hp : p = q := eq_of_heq h2
  subst hp
  have := heq_fin_fun h1 h3
  have hl : as = bs := List.ext_getElem h1 fun i hi hj => by
    exact constTerm_injective (this ⟨i, hi⟩)
  rw [hl]

open FirstOrder FirstOrder.Language in
private theorem subst_toFirstOrderHorn {β : Type*} (a : Atom Pred Var Const) (σ : Var → Const) :
    (a.toFirstOrderHorn.subst (fun x => constTerm (σ x)) :
        FirstOrderHorn.Atom (language Pred Const) β) = (a.subst σ).toFirstOrderHorn := by
  refine atom_ext a.pred _ _
    (by simp [Atom.toFirstOrderHorn, Atom.subst]) fun i => ?_
  have : ((a.args[i]).toFOTerm Pred).subst (fun x => constTerm (α := β) (σ x)) =
      constTerm (α := β) (a.args[i].subst σ) := by
    cases h : a.args[i] with
    | var x => rfl
    | const c => exact subst_constTerm c _
  refine this.trans ?_
  simp only [Atom.subst, Fin.getElem_fin, List.getElem_map]
  rfl

private theorem subst_groundAtom {α β : Type*} (g : GroundAtom Pred Const)
    (σ : α → (language Pred Const).Term β) :
    (g.toFirstOrderHorn : FirstOrderHorn.Atom (language Pred Const) α).subst σ =
      g.toFirstOrderHorn := by
  refine atom_ext g.pred _ _ rfl fun i => ?_
  exact subst_constTerm _ _

private theorem toHerbrand_toFirstOrderHorn (g : GroundAtom Pred Const) :
    FirstOrderHorn.GroundAtom.toHerbrand
      (g.toFirstOrderHorn : FirstOrderHorn.GroundAtom (language Pred Const)) =
      g.toFirstOrderHorn :=
  atom_ext g.pred _ _ rfl fun _ => relabel_constTerm _ _

/-- Function-free Horn programs embed in Horn programs over `language Pred Const`. `Const` must be
nonempty: a fact becomes a rule with an empty body, and with variables and no constants there are
no substitutions, so that rule has no instance. -/
noncomputable def toFirstOrderHorn (Pred Var Const : Type u) [Nonempty Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (FirstOrderHorn.entailmentSystem (language Pred Const) Var) where
  onTheory T :=
    ⟨Rule.toFirstOrderHorn '' ↑T.1.rules ∪
      (fun g => ⟨g.toFirstOrderHorn, []⟩) '' (↑T.2 : Set (GroundAtom Pred Const))⟩
  onQuery := GroundAtom.toFirstOrderHorn
  entails_iff T g := by
    obtain ⟨P, X⟩ := T
    refine (FirstOrderHorn.entails_iff_derives _ _).trans
      ((?_ : _ ↔ P.Derives X g).trans (entails_iff_derives P X g).symm)
    erw [toHerbrand_toFirstOrderHorn (Pred := Pred) (Const := Const) g]
    obtain ⟨c⟩ := (inferInstance : Nonempty Const)
    constructor
    · intro h
      suffices ∀ A, FirstOrderHorn.Program.Derives
          (⟨Rule.toFirstOrderHorn '' (↑P.rules : Set (Rule Pred Var Const)) ∪
          (fun g => ⟨g.toFirstOrderHorn, []⟩) '' (↑X : Set (GroundAtom Pred Const))⟩ :
            FirstOrderHorn.Program (language Pred Const) Var) A →
          ∃ g', A.subst (fun _ : Unit => constTerm (Pred := Pred) c) = g'.toFirstOrderHorn ∧
            P.Derives X g' by
        obtain ⟨g', hg', hd⟩ := this _ h
        have : g = g' := toFO_injective ((subst_groundAtom (α := Unit) (β := Unit) g
          (fun _ : Unit => constTerm (Pred := Pred) c)).symm.trans hg')
        exact this ▸ hd
      intro A hA
      induction hA with
      | @rule r hr σ _ ih =>
        rcases hr with ⟨r0, hr0, rfl⟩ | ⟨g0, hg0, rfl⟩
        · choose σ0 hσ0 using fun x => exists_constTerm_subst (Pred := Pred) c (σ x)
          have key : ∀ a : Atom Pred Var Const,
              ((a.toFirstOrderHorn.subst σ).subst (fun _ : Unit => constTerm (Pred := Pred) c) :
                FirstOrderHorn.Atom (language Pred Const) Unit) =
                (a.subst σ0).toFirstOrderHorn := by
            intro a
            rw [← subst_toFirstOrderHorn (β := Unit) a σ0]
            refine atom_ext a.pred _ _ rfl fun i => ?_
            exact (term_subst_subst _ _ _).trans (by simp only [hσ0]; rfl)
          refine ⟨r0.head.subst σ0, ?_, Program.Derives.rule hr0 σ0 fun b hb => ?_⟩
          · exact key r0.head
          · obtain ⟨g', hg', hd⟩ := ih (b.toFirstOrderHorn)
              (List.mem_map_of_mem (Finset.mem_toList.2 hb))
            have : b.subst σ0 = g' := toFO_injective ((key b).symm.trans hg')
            exact this ▸ hd
        · refine ⟨g0, ?_, Program.Derives.fact hg0⟩
          exact (congrArg (FirstOrderHorn.Atom.subst (fun _ : Unit => constTerm (Pred := Pred) c))
            (subst_groundAtom (β := Unit) g0 σ)).trans (subst_groundAtom g0 _)
    · intro h
      induction h with
      | fact hg =>
        have := FirstOrderHorn.Program.Derives.rule
          (P := ⟨Rule.toFirstOrderHorn '' (↑P.rules : Set (Rule Pred Var Const)) ∪
          (fun g => ⟨g.toFirstOrderHorn, []⟩) '' (↑X : Set (GroundAtom Pred Const))⟩)
          (r := ⟨_, []⟩) (Or.inr ⟨_, hg, rfl⟩) (fun _ => constTerm c) (by simp)
        rw [← subst_groundAtom (β := Unit) _ (fun _ : Var => constTerm (Pred := Pred) c)]
        exact this
      | @rule r hr σ _ ih =>
        have := FirstOrderHorn.Program.Derives.rule
          (P := ⟨Rule.toFirstOrderHorn '' (↑P.rules : Set (Rule Pred Var Const)) ∪
          (fun g => ⟨g.toFirstOrderHorn, []⟩) '' (↑X : Set (GroundAtom Pred Const))⟩)
          (r := r.toFirstOrderHorn) (Or.inl ⟨r, hr, rfl⟩) (fun x => constTerm (σ x))
          (by
            intro b hb
            obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
            rw [subst_toFirstOrderHorn]
            exact ih b0 (Finset.mem_toList.1 hb0))
        rw [Rule.toFirstOrderHorn, subst_toFirstOrderHorn] at this
        exact this

end Cslib.Logic.FunctionFreeHorn
