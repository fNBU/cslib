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

- `toFirstOrder` : rules become universally closed implications and facts become atomic sentences; a ground atom is entailed by the program exactly when its sentence is a first-order consequence of the translated theory.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

open FirstOrder FirstOrder.Language Structure

section NoConstants

variable {Pred : Type u} {Var : Type v} {Const : Type w} {arity : Pred → ℕ}
  [DecidableEq Var] [DecidableEq Const] [IsEmpty Const]

omit [DecidableEq Var] [DecidableEq Const] in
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

omit [DecidableEq Var] [DecidableEq Const] in
theorem GroundAtom.wellFormed_iff_of_isEmpty (g : GroundAtom Pred Const) :
    g.WellFormed arity ↔ arity g.pred = 0 := by
  simp [GroundAtom.WellFormed, g.args_eq_nil, eq_comm]

omit [DecidableEq Var] [DecidableEq Const] [IsEmpty Const] in
theorem Atom.wellFormed_iff_of_args_eq_nil (a : Atom Pred Var Const) (hargs : a.args = []) :
    a.WellFormed arity ↔ arity a.pred = 0 := by
  simp [Atom.WellFormed, hargs, eq_comm]

omit [DecidableEq Var] [DecidableEq Const] [IsEmpty Const] in
/-- Relations depend on the tuple only through its entries, across equal arities. -/
theorem relMap_congr {M : Type*} [(language arity Const).Structure M] {n m : ℕ}
    (p : (language arity Const).Relations n) (q : (language arity Const).Relations m) (h : n = m)
    (hpq : p.1 = q.1) {v : Fin n → M} {v' : Fin m → M} (hv : ∀ i, v i = v' (Fin.cast h i)) :
    RelMap (L := language arity Const) (n := n) p v ↔ RelMap (L := language arity Const) (n := m) q v' := by
  subst h
  rw [Subtype.ext hpq, show v = v' from funext hv]

/-- The structure on one point in which only the nullary relations can hold, those in `S`. -/
@[instance_reducible]
def nullaryStructure (arity : Pred → ℕ) (S : Set Pred) :
    (language arity Const).Structure (ULift.{max u w} PUnit) where
  funMap := fun {n} f _ => match n, f with
    | 0, c => isEmptyElim (α := Const) c
    | _ + 1, f => PEmpty.elim f
  RelMap := fun {n} p _ => n = 0 ∧ p.1 ∈ S

omit [DecidableEq Var] [DecidableEq Const] [IsEmpty Const] in
theorem realize_toFormula_nil {M : Type*} [(language arity Const).Structure M]
    (a : Atom Pred Var Const) (hargs : a.args = []) (h0 : arity a.pred = 0) (v : Var → M) :
    (a.toFormula arity).Realize v ↔ RelMap (L := language arity Const) (n := 0)
      (⟨a.pred, h0⟩ : (language arity Const).Relations 0) (default : Fin 0 → M) := by
  have h : a.args.length = arity a.pred := by simp [hargs, h0]
  rw [Atom.toFormula, dite_eq_left_of_eq_true (eq_true h)]
  change RelMap (L := language arity Const) (n := a.args.length) ⟨a.pred, h.symm⟩
      (fun i => ((a.args[i].toFOTerm arity).relabel Sum.inl).realize
        (Sum.elim v (default : Fin 0 → M))) ↔ _
  exact relMap_congr (M := M) _ _ (by simp [hargs] : a.args.length = 0) rfl
    fun i => absurd i.2 (by simp [hargs])

omit [DecidableEq Var] [DecidableEq Const] in
theorem realize_toSentence_nil {M : Type*} [(language arity Const).Structure M]
    (g : GroundAtom Pred Const) (h0 : arity g.pred = 0) :
    M ⊨ g.toSentence arity ↔ RelMap (L := language arity Const) (n := 0)
      (⟨g.pred, h0⟩ : (language arity Const).Relations 0) (default : Fin 0 → M) := by
  have h : g.args.length = arity g.pred := by simp [g.args_eq_nil, h0]
  rw [GroundAtom.toSentence, dite_eq_left_of_eq_true (eq_true h)]
  change RelMap (L := language arity Const) (n := g.args.length) ⟨g.pred, h.symm⟩
      (fun i => ((constTerm (arity := arity) (α := Empty) g.args[i]).relabel Sum.inl).realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M))) ↔ _
  exact relMap_congr (M := M) _ _ (by simp [g.args_eq_nil] : g.args.length = 0) rfl
    fun i => absurd i.2 (by simp [g.args_eq_nil])

omit [DecidableEq Const] in
theorem realize_of_matchDerives {P : Program Pred Var Const} (hP : P.WellFormed arity)
    {X : Finset (GroundAtom Pred Const)} (hX : ∀ g ∈ X, g.WellFormed arity)
    {M : Type*} [(language arity Const).Structure M] [Nonempty M] (hM : M ⊨ P.theory arity X)
    {g : GroundAtom Pred Const} (h : P.MatchDerives X g) :
    g.WellFormed arity ∧ M ⊨ g.toSentence arity := by
  induction h with
  | fact hg =>
    exact ⟨hX _ hg, Theory.realize_sentence_of_mem (P.theory arity X)
      (Set.mem_union_right _ (Set.mem_image_of_mem _ hg))⟩
  | @rule r g hr σ premise hmatch _ hhm ih =>
    have hr' := Theory.realize_sentence_of_mem (M := M) (P.theory arity X)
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
      have hb0 := (b.1.wellFormed_iff_of_args_eq_nil (nil _ _ hm)).1 ((hP r hr).2 b.1 b.2)
      rw [realize_toFormula_nil _ (nil _ _ hm) hb0]
      have := (ih b.1 b.2).2
      rw [realize_toSentence_nil _ (hm.1 ▸ hb0)] at this
      simpa [hm.1] using this
    have hm := hhm
    have hh0 := (r.head.wellFormed_iff_of_args_eq_nil (nil _ _ hm)).1 (hP r hr).1
    have hg0 : arity g.pred = 0 := hm.1 ▸ hh0
    refine ⟨(g.wellFormed_iff_of_isEmpty).2 hg0, ?_⟩
    rw [realize_toFormula_nil _ (nil _ _ hm) hh0] at hhead
    rw [realize_toSentence_nil _ hg0]
    simpa [hm.1] using hhead

theorem models_toSentence_iff_matchDerives_of_isEmpty (P : Program Pred Var Const)
    (hW : P.WellFormed arity) (hP : P.Safe)
    (X : Finset (GroundAtom Pred Const)) (hX : ∀ g ∈ X, g.WellFormed arity)
    (g : GroundAtom Pred Const) (hg : g.WellFormed arity) :
    P.theory arity X ⊨ᵇ g.toSentence arity ↔ P.MatchDerives X g := by
  have key : ∀ g : GroundAtom Pred Const, g = ⟨g.pred, []⟩ := fun g => by
    cases g with | mk p a => cases a with | nil => rfl | cons c _ => exact isEmptyElim c
  have hg0 : arity g.pred = 0 := (g.wellFormed_iff_of_isEmpty).1 hg
  constructor
  · intro h
    let S : Set Pred := {p | P.MatchDerives X ⟨p, []⟩}
    let _ := nullaryStructure (Const := Const) arity S
    have hM : (ULift.{max u w} PUnit) ⊨ P.theory arity X := by
      refine ⟨fun φ hφ => ?_⟩
      rcases hφ with ⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩
      · rw [Rule.toSentence, realize_forallClosure]
        intro v
        rw [Formula.realize_imp]
        intro hbody
        rw [Formula.realize_iInf] at hbody
        have hb : ∀ b ∈ r.body, b.args = [] ∧ b.pred ∈ S := fun b hb => by
          have hbw : b.args.length = arity b.pred := (hW r hr).2 b hb
          have := hbody ⟨b, hb⟩
          rw [Atom.toFormula, dite_eq_left_of_eq_true (eq_true hbw)] at this
          have : b.args.length = 0 ∧ b.pred ∈ S := this
          exact ⟨List.length_eq_zero_iff.1 this.1, this.2⟩
        have hbv : ∀ b ∈ r.body, b.vars = ∅ := fun b hb' => by simp [Atom.vars, (hb b hb').1]
        have hhv : r.head.vars = ∅ := Finset.subset_empty.1
          ((hP r hr).trans (Finset.biUnion_subset.2 fun b hb' => (hbv b hb').le))
        have hh := r.head.args_eq_nil_of_vars_empty hhv
        have hh0 : arity r.head.pred = 0 :=
          (r.head.wellFormed_iff_of_args_eq_nil hh).1 (hW r hr).1
        rw [realize_toFormula_nil _ hh hh0]
        refine ⟨rfl, ?_⟩
        refine Program.MatchDerives.rule hr (fun _ => none) (fun b _ => ⟨b.pred, []⟩)
          (fun b hb' => ⟨rfl, by simp [(hb b hb').1]⟩) (fun b hb' => (hb b hb').2)
          ⟨rfl, by simp [hh]⟩
      · rw [realize_toSentence_nil _ ((g.wellFormed_iff_of_isEmpty).1 (hX g hg))]
        refine ⟨rfl, ?_⟩
        have := Program.MatchDerives.fact (P := P) hg
        rwa [key g] at this
    have := h (Theory.ModelType.of (P.theory arity X) (ULift.{max u w} PUnit)) default default
    have h2 : g.pred ∈ S := ((realize_toSentence_nil g hg0).1 this).2
    rw [key g]
    exact h2
  · intro h M v xs
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (realize_of_matchDerives hW hX M.is_model h).2

end NoConstants

/-- Function-free Horn programs embed in first-order logic over `language arity Const`. -/
noncomputable def toFirstOrder (arity : Pred → ℕ) (Var : Type v) (Const : Type w) [DecidableEq Var]
    [DecidableEq Const] :
    (entailmentSystem arity Var Const).ConservativeTranslation
      (firstOrderEntailmentSystem (language arity Const)) where
  onTheory T := T.program.theory arity T.facts
  onQuery g := g.1.toSentence arity
  entails_iff T g := by
    rcases isEmpty_or_nonempty Const with hC | hC
    · exact (models_toSentence_iff_matchDerives_of_isEmpty T.program T.wellFormed T.safe T.facts
        T.factsWellFormed g.1 g.2).trans (entails_iff_matchDerives T g).symm
    · exact (Program.models_toSentence_iff_derives T.wellFormed T.factsWellFormed g.2).trans
        (entails_iff_derives T g).symm

end Cslib.Logic.FunctionFreeHorn
