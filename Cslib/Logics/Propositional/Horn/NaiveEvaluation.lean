/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.Propositional.Horn.Closure
public import Mathlib.Data.Finset.Card

/-! # Naive evaluation of finite definite Horn programs

Naive evaluation computes the least model containing `X` from below: start at `X` and add the heads of all clauses whose bodies hold, until nothing changes (Kleene iteration of the immediate-consequence operator). `Program.closure` defines the same set from above, as the intersection of all models containing `X` (Knaster–Tarski).

## Main definitions

- `FinProgram` : a program with a `Finset` of clauses.
- `FinProgram.step` : the immediate-consequence operator `S ↦ S ∪ {c.head | c.body ⊆ S}`.
- `FinProgram.naiveEval` : `step` iterated `heads.card + 1` times from `X`.

## Main statements

- `FinProgram.step_naiveEval` : naive evaluation reaches a fixed point.
- `FinProgram.mem_naiveEval_iff` : naive evaluation computes exactly the derivable atoms.
- `FinProgram.coe_naiveEval` : naive evaluation computes the least model containing `X`.
-/

@[expose] public section

namespace Cslib.Logic.Horn

variable {Atom : Type*} [DecidableEq Atom]

/-- A definite Horn program with finitely many clauses. -/
structure FinProgram (Atom : Type*) where
  /-- The clauses of the program. -/
  clauses : Finset (DefiniteClause Atom)

namespace FinProgram

/-- The underlying `Program`. -/
def toProgram (P : FinProgram Atom) : Program Atom :=
  ⟨↑P.clauses⟩

/-- The heads of all clauses: the only atoms naive evaluation can add. -/
def heads (P : FinProgram Atom) : Finset Atom :=
  P.clauses.image DefiniteClause.head

/-- The immediate-consequence operator, keeping its input (inflationary form). -/
def step (P : FinProgram Atom) (S : Finset Atom) : Finset Atom :=
  S ∪ (P.clauses.filter fun c => c.body ⊆ S).image DefiniteClause.head

theorem mem_step {P : FinProgram Atom} {S : Finset Atom} {a : Atom} :
    a ∈ P.step S ↔ a ∈ S ∨ ∃ c ∈ P.clauses, c.body ⊆ S ∧ c.head = a := by
  simp [step, and_assoc]

theorem subset_step (P : FinProgram Atom) (S : Finset Atom) : S ⊆ P.step S :=
  Finset.subset_union_left

/-- `n` rounds of naive evaluation from `X`. -/
def iter (P : FinProgram Atom) (X : Finset Atom) (n : ℕ) : Finset Atom :=
  P.step^[n] X

theorem iter_succ (P : FinProgram Atom) (X : Finset Atom) (n : ℕ) :
    P.iter X (n + 1) = P.step (P.iter X n) :=
  Function.iterate_succ_apply' _ _ _

theorem subset_iter (P : FinProgram Atom) (X : Finset Atom) (n : ℕ) : X ⊆ P.iter X n := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => rw [iter_succ]; exact ih.trans (P.subset_step _)

theorem iter_subset (P : FinProgram Atom) (X : Finset Atom) (n : ℕ) :
    P.iter X n ⊆ X ∪ P.heads := by
  induction n with
  | zero => exact Finset.subset_union_left
  | succ n ih =>
    rw [iter_succ]
    intro a ha
    rcases mem_step.1 ha with ha | ⟨c, hc, _, rfl⟩
    · exact ih ha
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)

/-- After `n` rounds, either a fixed point is reached or `n` atoms were added to `X`. -/
theorem step_iter_eq_or_le_card (P : FinProgram Atom) (X : Finset Atom) (n : ℕ) :
    P.step (P.iter X n) = P.iter X n ∨ X.card + n ≤ (P.iter X n).card := by
  induction n with
  | zero => exact Or.inr le_rfl
  | succ n ih =>
    by_cases hfix : P.step (P.iter X n) = P.iter X n
    · left; rw [iter_succ, hfix, hfix]
    · right
      have hcard := ih.resolve_left hfix
      have hss : P.iter X n ⊂ P.iter X (n + 1) := by
        rw [iter_succ]
        exact Finset.ssubset_iff_subset_ne.2 ⟨P.subset_step _, Ne.symm hfix⟩
      have := Finset.card_lt_card hss
      omega

/-- Naive evaluation: iterate `step` from `X` for `heads.card + 1` rounds. -/
def naiveEval (P : FinProgram Atom) (X : Finset Atom) : Finset Atom :=
  P.iter X (P.heads.card + 1)

/-- Naive evaluation reaches a fixed point of `step`. -/
theorem step_naiveEval (P : FinProgram Atom) (X : Finset Atom) :
    P.step (P.naiveEval X) = P.naiveEval X := by
  refine (P.step_iter_eq_or_le_card X _).resolve_right fun h => ?_
  have h₁ := Finset.card_le_card (P.iter_subset X (P.heads.card + 1))
  have h₂ := Finset.card_union_le X P.heads
  omega

/-- Soundness: every round contains only derivable atoms. -/
theorem derives_of_mem_iter (P : FinProgram Atom) {X : Finset Atom} (n : ℕ) {a : Atom}
    (h : a ∈ P.iter X n) : P.toProgram.Derives ↑X a := by
  induction n generalizing a with
  | zero => exact Program.Derives.hyp h
  | succ n ih =>
    rw [iter_succ] at h
    rcases mem_step.1 h with h | ⟨c, hc, hbody, rfl⟩
    · exact ih h
    · exact Program.Derives.rule hc fun b hb => ih (hbody hb)

/-- Completeness: every derivable atom is in the result of naive evaluation. -/
theorem mem_naiveEval_of_derives (P : FinProgram Atom) {X : Finset Atom} {a : Atom}
    (h : P.toProgram.Derives ↑X a) : a ∈ P.naiveEval X := by
  induction h with
  | hyp ha => exact P.subset_iter X _ ha
  | rule hc _ ih =>
    rw [← P.step_naiveEval X]
    exact mem_step.2 (Or.inr ⟨_, hc, fun b hb => ih b hb, rfl⟩)

/-- **Correctness of naive evaluation**: it computes exactly the atoms derivable from `X`. -/
theorem mem_naiveEval_iff (P : FinProgram Atom) (X : Finset Atom) (a : Atom) :
    a ∈ P.naiveEval X ↔ P.toProgram.Derives ↑X a :=
  ⟨P.derives_of_mem_iter _, P.mem_naiveEval_of_derives⟩

/-- Naive evaluation computes the least model containing `X`. -/
theorem coe_naiveEval (P : FinProgram Atom) (X : Finset Atom) :
    (↑(P.naiveEval X) : Set Atom) = P.toProgram.closure ↑X := by
  rw [Program.closure_eq_setOf_derives]
  ext a
  exact P.mem_naiveEval_iff X a

end FinProgram

end Cslib.Logic.Horn
