/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.ConstrainedHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in constrained Horn clauses

The background structure is the set of constants, each constant symbol denoting itself. Rules become clauses with the constraint `⊤`, and input facts become clauses with an empty body.

`Const` must be nonempty: with variables and no constants there are no assignments, so a clause for an input fact with no arguments constrains nothing.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open FirstOrder

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w} {arity : Pred → ℕ}

/-- The constants as a structure for `language arity Const`: each constant denotes itself. No relation holds; constrained Horn clauses read only the terms. -/
@[instance_reducible]
def constantsStructure (arity : Pred → ℕ) (Const : Type w) :
    (language arity Const).Structure Const where
  funMap := fun {n} => match n with
    | 0 => fun c _ => c
    | _ + 1 => fun f _ => PEmpty.elim f
  RelMap := fun _ _ => False

/-- An atom as a constrained-Horn atom. -/
def Atom.toConstrainedHorn (a : Atom Pred Var Const) :
    ConstrainedHorn.Atom (language arity Const) Pred Var :=
  ⟨a.pred, a.args.map (Term.toFOTerm arity)⟩

/-- A ground atom as a constrained-Horn atom with variables in `α`. -/
def GroundAtom.toConstrainedHorn {α : Type*} (g : GroundAtom Pred Const) :
    ConstrainedHorn.Atom (language arity Const) Pred α :=
  ⟨g.pred, g.args.map constTerm⟩

/-- A rule as a clause with the constraint `⊤`. -/
noncomputable def Rule.toConstrainedHorn (r : Rule Pred Var Const) :
    ConstrainedHorn.Clause (language arity Const) Pred Var :=
  ⟨r.head.toConstrainedHorn, r.body.toList.map Atom.toConstrainedHorn, ⊤⟩


attribute [local instance] constantsStructure

private theorem realize_constTerm {α : Type*} (v : α → Const) (c : Const) :
    (constTerm (arity := arity) (α := α) c).realize (M := Const) v = c := rfl

private theorem realize_toFOTerm_constants (σ : Var → Const) (t : Term Var Const) :
    (t.toFOTerm arity).realize (M := Const) σ =
      t.subst σ := by
  cases t <;> rfl

private theorem atom_eval (σ : Var → Const) (a : Atom Pred Var Const) :
    (a.toConstrainedHorn (arity := arity)).eval σ =
      ((a.subst σ).pred, (a.subst σ).args) := by
  simp only [Atom.toConstrainedHorn, ConstrainedHorn.Atom.eval, Atom.subst, List.map_map]
  refine Prod.ext rfl (List.map_congr_left fun t _ => ?_)
  exact realize_toFOTerm_constants σ t

private theorem ground_eval {α : Type*} (v : α → Const) (g : GroundAtom Pred Const) :
    (g.toConstrainedHorn (arity := arity) (α := α)).eval v =
      (g.pred, g.args) := by
  simp only [GroundAtom.toConstrainedHorn, ConstrainedHorn.Atom.eval, List.map_map]
  refine Prod.ext rfl ?_
  exact (List.map_congr_left fun c _ => realize_constTerm v c).trans (List.map_id _)

/-- Function-free Horn logic embeds in constrained Horn clauses over the structure of constants. -/
noncomputable def toConstrainedHorn (arity : Pred → ℕ) (Var : Type v) (Const : Type w)
    [DecidableEq Var] [DecidableEq Const] [Nonempty Const] :
    (entailmentSystem arity Var Const).ConservativeTranslation
      (@ConstrainedHorn.entailmentSystem (language arity Const) Const
        (constantsStructure arity Const) Pred Var) where
  onTheory T :=
    (Rule.toConstrainedHorn '' ↑T.program.rules ∪
      (fun g => ⟨g.toConstrainedHorn, [], ⊤⟩) '' (↑T.facts : Set (GroundAtom Pred Const)) :
      Set (ConstrainedHorn.Clause (language arity Const) Pred Var))
  onQuery g := g.1.toConstrainedHorn
  entails_iff T g := by
    obtain ⟨P, X, _, _⟩ := T
    have key : ∀ I : Set (Pred × List Const),
        (∀ c ∈ (Rule.toConstrainedHorn '' ↑P.rules ∪
          (fun g => ⟨g.toConstrainedHorn, [], ⊤⟩) '' (↑X : Set (GroundAtom Pred Const)) :
          Set (ConstrainedHorn.Clause (language arity Const) Pred Var)), c.Holds I) ↔
        ({g | (g.pred, g.args) ∈ I} ∈ P.models ∧
          ↑X ⊆ {g : GroundAtom Pred Const | (g.pred, g.args) ∈ I}) := by
      intro I
      constructor
      · intro h
        refine ⟨fun r hr σ hb => ?_, fun g hg => ?_⟩
        · have := h _ (Or.inl ⟨r, hr, rfl⟩) σ (by simp [Rule.toConstrainedHorn]) (fun b hb0 => by
            obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb0
            rw [atom_eval]
            exact hb b' (Finset.mem_toList.1 hb'))
          rwa [Rule.toConstrainedHorn, ConstrainedHorn.Clause.head, atom_eval] at this
        · have := h _ (Or.inr ⟨g, hg, rfl⟩) (fun _ => Classical.arbitrary Const) (by simp)
            (fun b hb => absurd hb (List.not_mem_nil))
          rwa [ground_eval] at this
      · rintro ⟨hM, hX⟩ c hc v _ hb
        rcases hc with ⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩
        · have := hM r hr v (fun b hb' => by
            have := hb (b.toConstrainedHorn) (List.mem_map.2 ⟨b, Finset.mem_toList.2 hb', rfl⟩)
            rwa [atom_eval] at this)
          rw [Rule.toConstrainedHorn, ConstrainedHorn.Clause.head, atom_eval]
          exact this
        · rw [ground_eval]
          exact hX hg
    change (∀ I, _ → _) ↔ ∀ M ∈ P.matchModels, ↑X ⊆ M → g.1 ∈ M
    constructor
    · intro h M hM hXM
      have := h {p | (⟨p.1, p.2⟩ : GroundAtom Pred Const) ∈ M}
        ((key _).2 ⟨(Program.mem_matchModels_iff_mem_models _ _).1 hM, hXM⟩)
      have e := ground_eval (arity := arity) (default : Empty → Const) g.1
      rw [e] at this
      exact this
    · intro h I hI
      obtain ⟨hM, hX⟩ := (key I).1 hI
      have := h _ ((Program.mem_matchModels_iff_mem_models _ _).2 hM) hX
      have e := ground_eval (arity := arity) (default : Empty → Const) g.1
      rw [e]
      exact this

end Cslib.Logic.FunctionFreeHorn
