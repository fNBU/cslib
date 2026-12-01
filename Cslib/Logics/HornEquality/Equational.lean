/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.Equational.Basic
public import Cslib.Logics.HornEquality.Basic

/-! # Equational theories embed in Horn clauses with equality

An equation becomes a rule with an empty body whose head is the equation.
-/

@[expose] public section

namespace Cslib.Logic.HornEquality

open FirstOrder

universe u v w

/-- Equational theories over `L` embed in Horn clauses with equality over `L`. -/
def ofEquational (L : Language.{u, v}) (Var : Type w) :
    (Equational.entailmentSystem L Var).ConservativeTranslation (entailmentSystem L Var) where
  onTheory E := (fun e => ⟨.eq e.lhs e.rhs, []⟩) '' E
  onQuery e := .eq e.lhs e.rhs
  entails_iff E e := by
    have key : ∀ (M : Type _) [L.Structure M] (e' : Equational.Equation L Var),
        ((⟨.eq e'.lhs e'.rhs, []⟩ : Rule L Var).Holds M) ↔ e'.Holds M := by
      intro M _ e'
      simp [Rule.Holds, Atom.Holds, Atom.toFormula, Equational.Equation.Holds]
    constructor
    · intro h M _ hM v
      have : Nonempty M := ⟨e.lhs.realize v⟩
      have := h M (by
        rintro r ⟨e', he', rfl⟩
        exact (key M e').2 (hM e' he')) v
      simpa [Atom.Holds, Atom.toFormula] using this
    · intro h M _ _ hM v
      have := h M (fun e' he' => (key M e').1 (hM _ ⟨e', he', rfl⟩)) v
      simpa [Atom.Holds, Atom.toFormula] using this

end Cslib.Logic.HornEquality
