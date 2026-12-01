/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.HornEquality.FirstOrder
public import Cslib.Logics.HornEquality.FirstOrderHorn

/-! # The two embeddings of Horn programs with function symbols in first-order logic agree

Reading a program as Horn clauses with equality and then translating to first-order logic gives a
theory with the same consequences as `FirstOrderHorn.toFirstOrder`.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder

universe u v w

private theorem entails_congr {L : Language.{u, v}} {T : L.Theory} {σ τ : L.Sentence}
    (h : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ σ ↔ M ⊨ τ) :
    T ⊨ᵇ σ ↔ T ⊨ᵇ τ := by
  constructor
  · intro hq N v xs
    have := hq.realize_sentence N.Carrier
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (h N.Carrier).1 this
  · intro hq N v xs
    have := hq.realize_sentence N.Carrier
    rw [Subsingleton.elim v default, Subsingleton.elim xs default]
    exact (h N.Carrier).2 this

private theorem ofRule_toSentence {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (r : FirstOrderHorn.Rule L Var) :
    Rule.toSentence (ofRule r) = FirstOrderHorn.Rule.toSentence r := by
  simp only [Rule.toSentence, FirstOrderHorn.Rule.toSentence, ofRule, List.map_map]
  rfl

/-- Horn with function symbols → Horn with equality → first-order logic agrees with the direct
embedding Horn with function symbols → first-order logic. -/
theorem ofFirstOrderHorn_trans_toFirstOrder_agrees (L : Language.{u, v}) (Var : Type w)
    [DecidableEq Var] [Nonempty (L.Term Empty)] :
    ((ofFirstOrderHorn L Var).trans (toFirstOrder L Var)).Agrees
      (FirstOrderHorn.toFirstOrder L Var) := by
  refine ⟨fun T q => ?_, fun T q => ?_⟩
  · have : (Rule.toSentence '' (ofRule '' T.rules)) = FirstOrderHorn.Program.theory T := by
      rw [Set.image_image]
      exact Set.image_congr fun r _ => ofRule_toSentence r
    change Language.Theory.ModelsBoundedFormula (Rule.toSentence '' (ofRule '' T.rules)) q ↔
      Language.Theory.ModelsBoundedFormula (FirstOrderHorn.Program.theory T) q
    rw [this]
  · change Language.Theory.ModelsBoundedFormula T
      (FunctionFreeHorn.forallClosure (ofGroundAtom q).toFormula)
      ↔ Language.Theory.ModelsBoundedFormula T (FirstOrderHorn.Atom.toFormula q)
    refine entails_congr fun M _ _ => ?_
    rw [FunctionFreeHorn.realize_forallClosure]
    obtain ⟨c⟩ := (inferInstance : Nonempty M)
    have key : ∀ (q : FirstOrderHorn.GroundAtom L) (v : Var → M),
        (ofGroundAtom q : Atom L Var).toFormula.Realize v ↔
        (FirstOrderHorn.Atom.toFormula q).Realize (default : Empty → M) := fun q v => by
      rw [FirstOrderHorn.Atom.realize_toFormula]
      change Language.Structure.RelMap _ _ ↔ _
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      change Language.Term.realize (Sum.elim v (default : Fin 0 → M))
          (Language.Term.relabel Sum.inl (Language.Term.relabel Empty.elim (q.args i))) =
        Language.Term.realize (default : Empty → M) (q.args i)
      simp only [Language.Term.realize_relabel]
      exact congrArg (fun w => Language.Term.realize w (q.args i)) (Subsingleton.elim _ _)
    exact ⟨fun h => (key q fun _ => c).1 (h _), fun h v => (key q v).2 h⟩

end Cslib.Logic.HornEquality
