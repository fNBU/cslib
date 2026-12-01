/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.LeastModel

/-! # Matches of function-free Horn rules

A match of a rule assigns constants to the variables of the rule. It is represented by a partial
assignment `Var → Option Const`: an atom matches a ground atom under the assignment when they have
the same predicate and each argument denotes the corresponding constant, where a variable denotes
the constant assigned to it and a constant denotes itself. A variable that is not assigned denotes
nothing, so a match of a rule necessarily assigns every variable that occurs in the rule and may
leave the others unassigned.

A set of ground atoms is a model of a program when, for every rule and every assignment under
which all body atoms match members of the set, every ground atom matched by the head is a member.
This is the definition of Krötzsch, Definitions 7.4 and 7.7. It differs from
`Program.models`, which uses total assignments `Var → Const`, exactly when there are no constants:
then no total assignment exists, although rules without variables still have matches.

## Main definitions

- `Term.Denotes`, `Atom.Matches` : matching under a partial assignment.
- `Program.matchModels` : the Herbrand models.
- `Program.MatchDerives` : derivability by matches.

## Main statements

- `Program.matchDerives_iff_forall_mem_matchModels` : derivability is membership in every model
  containing the input facts.
- `Program.matchDerives_iff_derives`, `Program.mem_matchModels_iff_mem_models` : when there is a
  constant, matches and total assignments give the same derivability and the same models.

## References

* Markus Krötzsch, *Knowledge Graphs*, lecture 7 (Datalog), TU Dresden, 2025, Definitions 7.4
  and 7.7.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w}

/-- Under the partial assignment `σ`, the term denotes the constant `c`. -/
def Term.Denotes (σ : Var → Option Const) : Term Var Const → Const → Prop
  | .var x, c => σ x = some c
  | .const c', c => c' = c

/-- Under the partial assignment `σ`, the atom matches the ground atom `g`. -/
def Atom.Matches (σ : Var → Option Const) (a : Atom Pred Var Const) (g : GroundAtom Pred Const) :
    Prop :=
  a.pred = g.pred ∧ List.Forall₂ (Term.Denotes σ) a.args g.args

/-- A total assignment, as a partial assignment, matches an atom with its instance. -/
theorem Atom.matches_subst (σ : Var → Const) (a : Atom Pred Var Const) :
    a.Matches (fun x => some (σ x)) (a.subst σ) := by
  refine ⟨rfl, ?_⟩
  change List.Forall₂ _ a.args (a.args.map (Term.subst σ))
  generalize a.args = l
  induction l with
  | nil => exact List.Forall₂.nil
  | cons t ts ih =>
    refine List.Forall₂.cons ?_ ih
    cases t <;> rfl

/-- If an atom matches a ground atom under `σ`, the ground atom is the instance of the atom under
every total assignment that agrees with `σ` where `σ` is defined. -/
theorem Atom.Matches.subst_eq {σ : Var → Option Const} {a : Atom Pred Var Const}
    {g : GroundAtom Pred Const} (h : a.Matches σ g) (τ : Var → Const)
    (hτ : ∀ x c, σ x = some c → τ x = c) : a.subst τ = g := by
  obtain ⟨hp, hargs⟩ := h
  have : a.args.map (Term.subst τ) = g.args := by
    generalize a.args = l at hargs
    generalize g.args = l' at hargs ⊢
    induction hargs with
    | nil => rfl
    | @cons t c ts cs ht _ ih =>
      refine congrArg₂ List.cons ?_ ih
      cases t with
      | var x => exact hτ x c ht
      | const c' => exact ht
  cases a; cases g
  simp only [Atom.subst] at *
  rw [hp, this]

namespace Program

/-- The Herbrand models: the sets of ground atoms closed under every match of every rule. -/
def matchModels (P : Program Pred Var Const) : Set (Set (GroundAtom Pred Const)) :=
  {M | ∀ r ∈ P.rules, ∀ σ : Var → Option Const,
    (∀ b ∈ r.body, ∃ g ∈ M, b.Matches σ g) → ∀ g, r.head.Matches σ g → g ∈ M}

/-- Derivability from input facts `X` by matches of rules. -/
inductive MatchDerives (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    GroundAtom Pred Const → Prop
  | fact {g : GroundAtom Pred Const} : g ∈ X → MatchDerives P X g
  | rule {r : Rule Pred Var Const} {g : GroundAtom Pred Const} : r ∈ P.rules →
      (σ : Var → Option Const) → (premise : ∀ b ∈ r.body, GroundAtom Pred Const) →
      (∀ b (hb : b ∈ r.body), b.Matches σ (premise b hb)) →
      (∀ b (hb : b ∈ r.body), MatchDerives P X (premise b hb)) →
      r.head.Matches σ g → MatchDerives P X g

/-- Derivability is membership in every Herbrand model containing the input facts. -/
theorem matchDerives_iff_forall_mem_matchModels (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    P.MatchDerives X g ↔ ∀ M ∈ P.matchModels, ↑X ⊆ M → g ∈ M := by
  constructor
  · intro h M hM hXM
    induction h with
    | fact hg => exact hXM hg
    | rule hr σ premise hmatch _ hhead ih =>
      exact hM _ hr σ (fun b hb => ⟨_, ih b hb, hmatch b hb⟩) _ hhead
  · intro h
    refine h {g | P.MatchDerives X g} ?_ (fun g hg => MatchDerives.fact hg)
    intro r hr σ hbody g hg
    choose prem hprem using hbody
    exact MatchDerives.rule hr σ (fun b hb => prem b hb) (fun b hb => (hprem b hb).2)
      (fun b hb => (hprem b hb).1) hg

/-- When there is a constant, matches and total assignments give the same models. -/
theorem mem_matchModels_iff_mem_models [Nonempty Const] (P : Program Pred Var Const)
    (M : Set (GroundAtom Pred Const)) : M ∈ P.matchModels ↔ M ∈ P.models := by
  constructor
  · intro h r hr σ hbody
    exact h r hr (fun x => some (σ x)) (fun b hb => ⟨_, hbody b hb, Atom.matches_subst σ b⟩) _
      (Atom.matches_subst σ r.head)
  · intro h r hr σ hbody g hg
    let τ : Var → Const := fun x => (σ x).getD (Classical.arbitrary Const)
    have hτ : ∀ x c, σ x = some c → τ x = c := fun x c hc => by simp [τ, hc]
    have := h r hr τ (fun b hb => by
      obtain ⟨g', hg', hm⟩ := hbody b hb
      rwa [hm.subst_eq τ hτ])
    rwa [hg.subst_eq τ hτ] at this

/-- When there is a constant, matches and total assignments give the same derivability. -/
theorem matchDerives_iff_derives [Nonempty Const] (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    P.MatchDerives X g ↔ P.Derives X g := by
  constructor
  · intro h
    induction h with
    | fact hg => exact Derives.fact hg
    | @rule r g hr σ premise hmatch _ hhead ih =>
      let τ : Var → Const := fun x => (σ x).getD (Classical.arbitrary Const)
      have hτ : ∀ x c, σ x = some c → τ x = c := fun x c hc => by simp [τ, hc]
      rw [← hhead.subst_eq τ hτ]
      exact Derives.rule hr τ (fun b hb => by
        rw [(hmatch b hb).subst_eq τ hτ]; exact ih b hb)
  · intro h
    induction h with
    | fact hg => exact MatchDerives.fact hg
    | rule hr σ _ ih =>
      exact MatchDerives.rule hr (fun x => some (σ x)) (fun b _ => b.subst σ)
        (fun b _ => Atom.matches_subst σ b) ih (Atom.matches_subst σ _)

end Program

end Cslib.Logic.FunctionFreeHorn
