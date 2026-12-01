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

/-- Horn programs with function symbols over `L` embed in Horn clauses with equality over `L`. -/
def ofFirstOrderHorn (L : Language.{u, v}) (Var : Type w) :
    (FirstOrderHorn.entailmentSystem L Var).ConservativeTranslation (entailmentSystem L Var) where
  onTheory P := ofRule '' P.rules
  onQuery := ofGroundAtom
  entails_iff P g := by
    sorry

end Cslib.Logic.HornEquality
