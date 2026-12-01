/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in first-order logic

## Main definitions

- `toFirstOrder` : rules become universally closed implications and facts become atomic
  sentences; a ground atom is entailed by the program exactly when its sentence is a first-order
  consequence of the translated theory.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u

open FirstOrder FirstOrder.Language Structure

section NoConstants

variable {Pred Var Const : Type u} [DecidableEq Var] [DecidableEq Const] [IsEmpty Const]

omit [DecidableEq Const] in
theorem GroundAtom.args_eq_nil (g : GroundAtom Pred Const) : g.args = [] := by
  cases h : g.args with
  | nil => rfl
  | cons c _ => exact isEmptyElim c

theorem Atom.args_eq_nil_of_vars_empty (a : Atom Pred Var Const) (h : a.vars = ∅) :
    a.args = [] := by
  cases ha : a.args with
  | nil => rfl
  | cons t ts =>
    cases t with
    | var x =>
      have : x ∈ a.vars := Atom.mem_vars.2 ⟨.var x, by simp [ha], by simp [Term.vars]⟩
      simp [h] at this
    | const c => exact isEmptyElim c

/-- The structure on one point in which only the nullary relations can hold, those in `S`. -/
@[instance_reducible]
def nullaryStructure (S : Set Pred) :
    (language Pred Const).Structure (ULift.{u} PUnit) where
  funMap := fun {n} f _ => match n, f with
    | 0, c => isEmptyElim (α := Const) c
    | _ + 1, f => PEmpty.elim f
  RelMap := fun {n} p _ => n = 0 ∧ p ∈ S

omit [DecidableEq Var] [DecidableEq Const] [IsEmpty Const] in
theorem realize_toFormula_nil {M : Type*} [(language Pred Const).Structure M]
    (a : Atom Pred Var Const) (ha : a.args = []) (v : Var → M) :
    a.toFormula.Realize v ↔ RelMap (L := language Pred Const) (n := 0) a.pred
      (default : Fin 0 → M) := by
  change RelMap (L := language Pred Const) (n := a.args.length) a.pred
      (fun i => ((a.args[i].toFOTerm Pred).relabel Sum.inl).realize
        (Sum.elim v (default : Fin 0 → M))) ↔ _
  exact relMap_congr (M := M) a.pred (by simp [ha]) fun i => absurd i.2 (by simp [ha])

omit [DecidableEq Const] in
theorem realize_toSentence_nil {M : Type*} [(language Pred Const).Structure M]
    (g : GroundAtom Pred Const) :
    M ⊨ g.toSentence ↔ RelMap (L := language Pred Const) (n := 0) g.pred
      (default : Fin 0 → M) := by
  change RelMap (L := language Pred Const) (n := g.args.length) g.pred
      (fun i => ((constTerm (Pred := Pred) (α := Empty) g.args[i]).relabel Sum.inl).realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M))) ↔ _
  exact relMap_congr (M := M) g.pred (by simp [g.args_eq_nil])
    fun i => absurd i.2 (by simp [g.args_eq_nil])

omit [DecidableEq Const] in
theorem realize_of_matchDerives {P : Program Pred Var Const} {X : Finset (GroundAtom Pred Const)}
    {M : Type*} [(language Pred Const).Structure M] [Nonempty M] (hM : M ⊨ P.theory X)
    {g : GroundAtom Pred Const} (h : P.MatchDerives X g) : M ⊨ g.toSentence := by
  induction h with
  | fact hg =>
    exact Theory.realize_sentence_of_mem (P.theory X)
      (Set.mem_union_right _ (Set.mem_image_of_mem _ hg))
  | @rule r g hr σ premise hmatch _ hhm ih =>
    have hr' := Theory.realize_sentence_of_mem (M := M) (P.theory X)
      (Set.mem_union_left _ (Set.mem_image_of_mem _ hr))
    rw [Rule.toSentence, realize_forallClosure] at hr'
    have := hr' (fun _ => Classical.arbitrary M)
    rw [Formula.realize_imp, Formula.realize_iInf] at this
    have nil : ∀ (a : Atom Pred Var Const) (g : GroundAtom Pred Const), a.Matches σ g →
        a.args = [] := fun a g hm => by
      have := hm.2
      rwa [g.args_eq_nil, List.forall₂_nil_right_iff] at this
    have hhead := this fun b => by
      have hm := hmatch b.1 b.2
      rw [realize_toFormula_nil _ (nil _ _ hm)]
      have := ih b.1 b.2
      rw [realize_toSentence_nil] at this
      rwa [hm.1]
    have hm := hhm
    rw [realize_toFormula_nil _ (nil _ _ hm), hm.1] at hhead
    rwa [realize_toSentence_nil]

theorem models_toSentence_iff_matchDerives_of_isEmpty (P : Program Pred Var Const) (hP : P.Safe)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    P.theory X ⊨ᵇ g.toSentence ↔ P.MatchDerives X g := by
  have key : ∀ g : GroundAtom Pred Const, g = ⟨g.pred, []⟩ := fun g => by
    cases g with | mk p a => cases a with | nil => rfl | cons c _ => exact isEmptyElim c
  constructor
  · intro h
    let S : Set Pred := {p | P.MatchDerives X ⟨p, []⟩}
    let _ := nullaryStructure (Const := Const) S
    have hM : (ULift.{u} PUnit) ⊨ P.theory X := by
      refine ⟨fun φ hφ => ?_⟩
      rcases hφ with ⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩
      · rw [Rule.toSentence, realize_forallClosure]
        intro v
        rw [Formula.realize_imp]
        intro hbody
        rw [Formula.realize_iInf] at hbody
        have hb : ∀ b ∈ r.body, b.args = [] ∧ b.pred ∈ S := fun b hb => by
          have : b.args.length = 0 ∧ b.pred ∈ S := hbody ⟨b, hb⟩
          exact ⟨List.length_eq_zero_iff.1 this.1, this.2⟩
        have hbv : ∀ b ∈ r.body, b.vars = ∅ := fun b hb' => by simp [Atom.vars, (hb b hb').1]
        have hhv : r.head.vars = ∅ := Finset.subset_empty.1
          ((hP r hr).trans (Finset.biUnion_subset.2 fun b hb' => (hbv b hb').le))
        have hh := r.head.args_eq_nil_of_vars_empty hhv
        change r.head.args.length = 0 ∧ r.head.pred ∈ S
        refine ⟨by simp [hh], ?_⟩
        refine Program.MatchDerives.rule hr (fun _ => none) (fun b _ => ⟨b.pred, []⟩)
          (fun b hb' => ⟨rfl, by simp [(hb b hb').1]⟩) (fun b hb' => (hb b hb').2)
          ⟨rfl, by simp [hh]⟩
      · rw [realize_toSentence_nil]
        refine ⟨rfl, ?_⟩
        have := Program.MatchDerives.fact (P := P) hg
        rwa [key g] at this
    have := h (Theory.ModelType.of (P.theory X) (ULift.{u} PUnit)) default default
    have h2 : g.pred ∈ S := ((realize_toSentence_nil g).1 this).2
    rw [key g]
    exact h2
  · intro h M v xs
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact realize_of_matchDerives M.is_model h

end NoConstants

/-- Function-free Horn programs embed in first-order logic over `language Pred Const`. -/
noncomputable def toFirstOrder (Pred Var Const : Type u) [DecidableEq Var] [DecidableEq Const] :
    (entailmentSystem Pred Var Const).ConservativeTranslation
      (firstOrderEntailmentSystem (language Pred Const)) where
  onTheory T := T.program.theory T.facts
  onQuery := GroundAtom.toSentence
  entails_iff T g := by
    rcases isEmpty_or_nonempty Const with hC | hC
    · exact (models_toSentence_iff_matchDerives_of_isEmpty T.program T.safe T.facts g).trans
        (entails_iff_matchDerives T g).symm
    · exact (Program.models_toSentence_iff_derives T.program T.facts g).trans
        (entails_iff_derives T g).symm

end Cslib.Logic.FunctionFreeHorn
