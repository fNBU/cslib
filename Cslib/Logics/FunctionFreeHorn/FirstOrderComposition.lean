/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrderHorn.FirstOrder
public import Cslib.Logics.FunctionFreeHorn.FirstOrderEmbedding
public import Cslib.Logics.FunctionFreeHorn.FirstOrderHornEmbedding

/-! # The two embeddings of function-free Horn programs in first-order logic agree

Translating a function-free Horn program to a Horn program with function symbols and then to first-order logic gives a theory with the same first-order consequences as translating it to first-order logic directly.

## Main statements

- `toFirstOrderHorn_trans_toFirstOrder_agrees` : the composite embedding agrees with `toFirstOrder`.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder

universe u v w

instance {Pred : Type u} {arity : Pred → ℕ} {Const : Type w} [Nonempty Const] :
    Nonempty ((language arity Const).Term Empty) :=
  ⟨constTerm (Classical.arbitrary Const)⟩

open FirstOrder FirstOrder.Language in
private theorem entails_congr {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    (h : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T₁ ↔ M ⊨ T₂) (q : L.Sentence) :
    T₁ ⊨ᵇ q ↔ T₂ ⊨ᵇ q := by
  constructor
  · intro hq N v xs
    have : N.Carrier ⊨ T₁ := (h N.Carrier).2 N.is_model
    exact hq (Theory.ModelType.of T₁ N.Carrier) v xs
  · intro hq N v xs
    have : N.Carrier ⊨ T₂ := (h N.Carrier).1 N.is_model
    exact hq (Theory.ModelType.of T₂ N.Carrier) v xs

open FirstOrder FirstOrder.Language in
private theorem entails_query_congr {L : Language.{u, v}} {T : L.Theory} {q₁ q₂ : L.Sentence}
    (h : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ q₁ ↔ M ⊨ q₂) :
    T ⊨ᵇ q₁ ↔ T ⊨ᵇ q₂ := by
  constructor
  · intro hq N v xs
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (h N.Carrier).1 (hq N default default)
  · intro hq N v xs
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (h N.Carrier).2 (hq N default default)

open FirstOrder FirstOrder.Language Structure in
private theorem realize_constTerm {Pred : Type u} {arity : Pred → ℕ} {Const : Type w} {M : Type*}
    [(language arity Const).Structure M] {α : Type*} (c : Const) (v : α → M) :
    (constTerm (arity := arity) (α := α) c).realize v = interp arity M c := by
  change funMap (L := language arity Const) (n := 0) c _ =
    funMap (L := language arity Const) (n := 0) c _
  exact congrArg _ (funext fun i => i.elim0)

open FirstOrder FirstOrder.Language Structure in
private theorem realize_groundAtom {Pred : Type u} {arity : Pred → ℕ} {Const : Type w} {M : Type*}
    [(language arity Const).Structure M] {α : Type*} (g : GroundAtom Pred Const)
    (hg : g.WellFormed arity) (v : α → M) :
    (FirstOrderHorn.Atom.toFormula
      (g.toFirstOrderHorn arity hg : FirstOrderHorn.Atom (language arity Const) α)).Realize v ↔
      M ⊨ g.toSentence arity := by
  have h2 : M ⊨ g.toSentence arity ↔
      (FirstOrderHorn.Atom.toFormula
        (g.toFirstOrderHorn arity hg : FirstOrderHorn.Atom (language arity Const) Empty)).Realize
          (default : Empty → M) := by
    rw [GroundAtom.toSentence, dite_eq_left_of_eq_true (eq_true hg.symm.symm)]
    exact Iff.rfl
  rw [h2, FirstOrderHorn.Atom.realize_toFormula, FirstOrderHorn.Atom.realize_toFormula]
  refine relMap_congr (M := M) (n := g.args.length) (m := g.args.length)
    ⟨g.pred, hg.symm⟩ ⟨g.pred, hg.symm⟩ rfl rfl fun i => ?_
  change Term.realize _ (constTerm g.args[i]) = Term.realize _ (constTerm g.args[i])
  rw [realize_constTerm, realize_constTerm]

open FirstOrder FirstOrder.Language Structure in
private theorem realize_atomToFOH {Pred : Type u} {Var : Type v} {arity : Pred → ℕ} {Const : Type w}
    {M : Type*} [(language arity Const).Structure M] (a : Atom Pred Var Const)
    (ha : a.WellFormed arity) (v : Var → M) :
    (FirstOrderHorn.Atom.toFormula (a.toFirstOrderHorn arity ha)).Realize v ↔
      (a.toFormula arity).Realize v := by
  have hd : a.args.length = arity a.pred := ha
  rw [Atom.toFormula, dite_eq_left_of_eq_true (eq_true hd), FirstOrderHorn.Atom.realize_toFormula]
  exact (Formula.realize_rel).symm

open FirstOrder FirstOrder.Language Structure in
private theorem realize_ruleToFOH {Pred : Type u} {Var : Type v} {arity : Pred → ℕ} {Const : Type w}
    [DecidableEq Var] {M : Type*} [(language arity Const).Structure M] [Nonempty M]
    (r : Rule Pred Var Const) (hr : r.WellFormed arity) :
    M ⊨ (r.toFirstOrderHorn arity hr).toSentence ↔ M ⊨ r.toSentence arity := by
  rw [FirstOrderHorn.realize_toSentence_iff, Rule.toSentence, realize_forallClosure]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, Formula.realize_iInf]
  refine imp_congr ?_ (realize_atomToFOH _ hr.1 v)
  constructor
  · intro h b
    exact (realize_atomToFOH _ (hr.2 b.1 b.2) v).1
      (h _ (List.mem_pmap.2 ⟨b.1, Finset.mem_toList.2 b.2, rfl⟩))
  · intro h b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_pmap.1 hb
    exact (realize_atomToFOH _ _ v).2 (h ⟨b0, Finset.mem_toList.1 hb0⟩)

open FirstOrder FirstOrder.Language Structure in
private theorem models_iff {Pred : Type u} {Var : Type v} {arity : Pred → ℕ} {Const : Type w}
    [DecidableEq Var] {M : Type*} [(language arity Const).Structure M] [Nonempty M]
    (P : Program Pred Var Const) (hP : P.WellFormed arity) (X : Finset (GroundAtom Pred Const))
    (hX : ∀ g ∈ X, g.WellFormed arity) :
    M ⊨ FirstOrderHorn.Program.theory (Program.toFirstOrderHorn arity P X hP hX) ↔
      M ⊨ P.theory arity X := by
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · rintro h φ (⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact (realize_ruleToFOH r (hP r hr)).1 (h _ ⟨_, Or.inl ⟨r, hr, rfl⟩, rfl⟩)
    · have := h _ ⟨_, Or.inr ⟨g, hg, rfl⟩, rfl⟩
      rw [FirstOrderHorn.realize_toSentence_iff] at this
      obtain ⟨c⟩ := (inferInstance : Nonempty M)
      exact (realize_groundAtom g (hX g hg) (fun _ : Var => c)).1 (this _ (by simp))
  · rintro h φ ⟨_, (⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩), rfl⟩
    · exact (realize_ruleToFOH r (hP r hr)).2 (h _ (Or.inl ⟨r, hr, rfl⟩))
    · rw [FirstOrderHorn.realize_toSentence_iff]
      intro v _
      exact (realize_groundAtom g (hX g hg) v).2 (h _ (Or.inr ⟨g, hg, rfl⟩))

/-- Function-free Horn → Horn with function symbols → first-order logic agrees with the direct embedding function-free Horn → first-order logic. -/
theorem toFirstOrderHorn_trans_toFirstOrder_agrees {Pred : Type u} (arity : Pred → ℕ)
    (Var : Type v) (Const : Type w) [DecidableEq Var] [DecidableEq Const] :
    ((toFirstOrderHorn arity Var Const).trans
      (FirstOrderHorn.toFirstOrder (language arity Const) Var)).Agrees
      (toFirstOrder arity Var Const) := by
  refine ⟨fun T q => ?_, fun T q => ?_⟩
  · change _ ⊨ᵇ _ ↔ _ ⊨ᵇ _
    exact entails_congr (fun M _ _ => models_iff T.program T.wellFormed T.facts T.factsWellFormed) _
  · exact entails_query_congr (fun M _ _ => realize_groundAtom q.1 q.2 default)
end Cslib.Logic.FunctionFreeHorn
