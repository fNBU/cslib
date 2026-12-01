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

Translating a function-free Horn program to a Horn program with function symbols and then to
first-order logic gives a theory with the same first-order consequences as translating it to
first-order logic directly.

## Main statements

- `toFirstOrderHorn_trans_toFirstOrder_agrees` : the composite embedding agrees with
  `toFirstOrder`.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder

universe u

instance {Pred Const : Type u} [Nonempty Const] : Nonempty ((language Pred Const).Term Empty) :=
  ⟨constTerm (Classical.arbitrary Const)⟩

open FirstOrder FirstOrder.Language in
private theorem entails_congr {L : Language.{u, u}} {T₁ T₂ : L.Theory}
    (h : ∀ (M : Type u) [L.Structure M] [Nonempty M], M ⊨ T₁ ↔ M ⊨ T₂) (q : L.Sentence) :
    T₁ ⊨ᵇ q ↔ T₂ ⊨ᵇ q := by
  constructor
  · intro hq N v xs
    have : N.Carrier ⊨ T₁ := (h N.Carrier).2 N.is_model
    exact hq (Theory.ModelType.of T₁ N.Carrier) v xs
  · intro hq N v xs
    have : N.Carrier ⊨ T₂ := (h N.Carrier).1 N.is_model
    exact hq (Theory.ModelType.of T₂ N.Carrier) v xs

open FirstOrder FirstOrder.Language Structure in
private theorem realize_constTerm {Pred Const : Type u} {M : Type*}
    [(language Pred Const).Structure M] {α : Type*} (c : Const) (v : α → M) :
    (constTerm (Pred := Pred) (α := α) c).realize v = interp (Pred := Pred) M c := by
  change funMap (L := language Pred Const) (n := 0) c _ =
    funMap (L := language Pred Const) (n := 0) c _
  exact congrArg _ (funext fun i => i.elim0)

open FirstOrder FirstOrder.Language Structure in
private theorem realize_groundAtom {Pred Const : Type u} {M : Type*}
    [(language Pred Const).Structure M] {α : Type*} (g : GroundAtom Pred Const) (v : α → M) :
    (FirstOrderHorn.Atom.toFormula
      (g.toFirstOrderHorn : FirstOrderHorn.Atom (language Pred Const) α)).Realize v ↔
      M ⊨ g.toSentence := by
  have h2 : M ⊨ g.toSentence ↔
      (FirstOrderHorn.Atom.toFormula
        (g.toFirstOrderHorn : FirstOrderHorn.Atom (language Pred Const) Empty)).Realize default :=
    Iff.rfl
  rw [h2, FirstOrderHorn.Atom.realize_toFormula, FirstOrderHorn.Atom.realize_toFormula]
  refine relMap_congr (M := M) g.pred rfl fun i => ?_
  change Term.realize _ (constTerm g.args[i]) = Term.realize _ (constTerm g.args[i])
  rw [realize_constTerm, realize_constTerm]

open FirstOrder FirstOrder.Language Structure in
private theorem realize_ruleToFOH {Pred Var Const : Type u} [DecidableEq Var] {M : Type*}
    [(language Pred Const).Structure M] [Nonempty M] (r : Rule Pred Var Const) :
    M ⊨ r.toFirstOrderHorn.toSentence ↔ M ⊨ r.toSentence := by
  rw [FirstOrderHorn.realize_toSentence_iff, Rule.toSentence, realize_forallClosure]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, Formula.realize_iInf]
  refine imp_congr ?_ Iff.rfl
  constructor
  · intro h b
    exact h _ (List.mem_map_of_mem (Finset.mem_toList.2 b.2))
  · intro h b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact h ⟨b0, Finset.mem_toList.1 hb0⟩

open FirstOrder FirstOrder.Language Structure in
private theorem models_iff {Pred Var Const : Type u} [DecidableEq Var] {M : Type*}
    [(language Pred Const).Structure M] [Nonempty M] (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) :
    M ⊨ (FirstOrderHorn.Program.theory
      (⟨Rule.toFirstOrderHorn '' (↑P.rules : Set (Rule Pred Var Const)) ∪
          (fun g => ⟨g.toFirstOrderHorn, []⟩) '' (↑X : Set (GroundAtom Pred Const))⟩ :
            FirstOrderHorn.Program (language Pred Const) Var)) ↔ M ⊨ P.theory X := by
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · rintro h φ (⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact (realize_ruleToFOH r).1 (h _ ⟨_, Or.inl ⟨r, hr, rfl⟩, rfl⟩)
    · have := h _ ⟨_, Or.inr ⟨g, hg, rfl⟩, rfl⟩
      rw [FirstOrderHorn.realize_toSentence_iff] at this
      obtain ⟨c⟩ := (inferInstance : Nonempty M)
      exact (realize_groundAtom g (fun _ : Var => c)).1 (this _ (by simp))
  · rintro h φ ⟨_, (⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩), rfl⟩
    · exact (realize_ruleToFOH r).2 (h _ (Or.inl ⟨r, hr, rfl⟩))
    · rw [FirstOrderHorn.realize_toSentence_iff]
      intro v _
      exact (realize_groundAtom g v).2 (h _ (Or.inr ⟨g, hg, rfl⟩))

/-- Function-free Horn → Horn with function symbols → first-order logic agrees with the direct
embedding function-free Horn → first-order logic. -/
theorem toFirstOrderHorn_trans_toFirstOrder_agrees (Pred Var Const : Type u) [DecidableEq Var]
    [DecidableEq Const] :
    ((toFirstOrderHorn Pred Var Const).trans
      (FirstOrderHorn.toFirstOrder (language Pred Const) Var)).Agrees
      (toFirstOrder Pred Var Const) := by
  refine ⟨fun T q => ?_, fun T q => Iff.rfl⟩
  obtain ⟨P, X⟩ := T
  change _ ⊨ᵇ q ↔ _ ⊨ᵇ q
  exact entails_congr (fun M _ _ => models_iff P X) q

end Cslib.Logic.FunctionFreeHorn
