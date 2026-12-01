/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Basic
public import Mathlib.Order.Closure
public import Mathlib.Data.Set.Lattice.Bounded

/-! # Least-model semantics of function-free Horn programs

A *model* of a program is a set of ground atoms closed under every rule instance, for substitutions
ranging over all constants (not only the active domain). Models are closed under arbitrary
intersection, so every set of facts is contained in a least model. This file defines that least
model as a closure operator and proves that it equals the set of derivable facts, mirroring
`Cslib.Logics.Propositional.Horn.Closure` (e.g. the least Herbrand model of a Datalog program,
van Emden–Kowalski 1976).

## Main definitions

- `Program.models` : the sets of ground atoms closed under every rule instance.
- `Program.closure` : the closure operator whose closed sets are the models.

## Main statements

- `Program.sInter_mem_models` : models are closed under arbitrary intersection.
- `Program.closure_eq_setOf_derives` : the least model containing `X` is the set of facts
  derivable from `X`. No safety assumption is needed.
- `Program.coe_eval` : for safe programs, evaluation computes the least model.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

namespace Program

variable {Pred Var Const : Type*}

/-- The sets of ground atoms closed under every instance of every rule of `P`. -/
def models (P : Program Pred Var Const) : Set (Set (GroundAtom Pred Const)) :=
  {M | ∀ r ∈ P.rules, ∀ σ : Var → Const, (∀ b ∈ r.body, b.subst σ ∈ M) → r.head.subst σ ∈ M}

theorem sInter_mem_models (P : Program Pred Var Const)
    {F : Set (Set (GroundAtom Pred Const))} (hF : F ⊆ P.models) : ⋂₀ F ∈ P.models :=
  fun r hr σ hbody => Set.mem_sInter.2 fun M hM =>
    hF hM r hr σ fun b hb => Set.mem_sInter.1 (hbody b hb) M hM

/-- The closure operator of `P`: `P.closure Y` is the least model of `P` containing `Y`. -/
def closure (P : Program Pred Var Const) : ClosureOperator (Set (GroundAtom Pred Const)) :=
  ClosureOperator.ofCompletePred (· ∈ P.models) fun _ hs => P.sInter_mem_models hs

theorem isClosed_closure_iff (P : Program Pred Var Const) {M : Set (GroundAtom Pred Const)} :
    P.closure.IsClosed M ↔ M ∈ P.models :=
  Iff.rfl

theorem setOf_derives_mem_models (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) : {g | P.Derives X g} ∈ P.models :=
  fun _ hr σ hbody => Derives.rule hr σ hbody

theorem derives_mem_of_mem_models (P : Program Pred Var Const)
    {X : Finset (GroundAtom Pred Const)} {M : Set (GroundAtom Pred Const)}
    (hM : M ∈ P.models) (hXM : ↑X ⊆ M) {g : GroundAtom Pred Const}
    (h : P.Derives X g) : g ∈ M := by
  induction h with
  | fact hg => exact hXM hg
  | rule hr σ _ ih => exact hM _ hr σ ih

/-- **Least-model semantics equals derivability.** -/
theorem closure_eq_setOf_derives (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) :
    P.closure ↑X = {g | P.Derives X g} := by
  apply le_antisymm
  · exact ClosureOperator.closure_min (fun _ hg => Derives.fact hg)
      ((P.isClosed_closure_iff).2 (P.setOf_derives_mem_models X))
  · intro g hg
    exact P.derives_mem_of_mem_models
      ((P.isClosed_closure_iff).1 (P.closure.isClosed_closure _))
      (P.closure.le_closure _) hg

/-- **Evaluation computes the least model** of a safe program. -/
theorem coe_eval [DecidableEq Pred] [DecidableEq Var] [DecidableEq Const] [Inhabited Const]
    {P : Program Pred Var Const} (hP : P.Safe) (X : Finset (GroundAtom Pred Const)) :
    (↑(P.eval X) : Set (GroundAtom Pred Const)) = P.closure ↑X := by
  rw [closure_eq_setOf_derives]
  ext g
  exact mem_eval_iff hP X g

end Program

end Cslib.Logic.FunctionFreeHorn
