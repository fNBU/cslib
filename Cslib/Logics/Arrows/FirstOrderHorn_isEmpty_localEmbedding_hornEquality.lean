/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderHorn.isEmpty_localEmbedding_hornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

/-- Equality is not locally eliminable from Horn clauses. The empty theory entails the reflexive equation `t = t` in Horn logic with equality, but the empty program entails no atom, and a local embedding sends the empty theory to the empty theory. Needs a term of `L.Term Var`. -/
theorem FirstOrderHorn.isEmpty_localEmbedding_hornEquality (L : Language.{u, u}) (Var : Type u)
    (hTerm : Nonempty (L.Term Var)) :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic L Var)
      (FirstOrderHorn.syntacticLogic L Var)) := by
  obtain ⟨t⟩ := hTerm
  refine ⟨fun e => ?_⟩
  have hq : (HornEquality.syntacticLogic L Var).Entails
      (∅ : Set (Closed (HornEquality.signature L Var) .rule))
      (HornEquality.quoteAtom (.eq t t)) := by
    intro M _ _ _ v
    simp [HornEquality.denote_quoteAtom, HornEquality.Atom.Holds, HornEquality.Atom.toFormula]
  have h := (e.entails_iff ∅ _ trivial).2 hq
  rw [Set.image_empty] at h
  have hmodel : (∅ : Set (HerbrandAtom L)) ∈
      (⟨FirstOrderHorn.denote '' (∅ : Set (Closed (FirstOrderHorn.signature L Var) .rule))⟩ :
        Program L Var).models := by
    intro r hr
    exact absurd (Set.image_empty _ ▸ hr) (Set.notMem_empty r)
  exact h ∅ hmodel (fun _ => .var ())

end Cslib.Logic
