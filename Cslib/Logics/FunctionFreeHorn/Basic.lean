/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.Propositional.Horn.NaiveEvaluation
public import Mathlib.Data.Finset.Pi

/-! # Function-free Horn programs: syntax, derivability, and evaluation by grounding

A function-free Horn program (e.g. a Datalog program) is a finite set of rules `h :- b₁, …, bₙ` over atoms `p(t₁, …, tₖ)` whose terms are variables or constants (no function symbols). Given input facts `X`, a ground atom is derivable if it is in `X` or is the head of a rule instance, under any substitution, whose body atoms are derivable.

Evaluation grounds the program over the *active domain* (the constants of `X` and of the program) and runs propositional naive evaluation (`FinProgram.naiveEval`) on the result. For *safe* programs (every head variable occurs in the body) this computes exactly the derivable facts. Unsafe programs can derive facts over constants outside the active domain, so the restriction is needed.

## Main definitions

- `Term`, `Atom`, `GroundAtom`, `Rule`, `Program` : syntax.
- `Program.Derives` : derivability under arbitrary substitutions `Var → Const`.
- `Program.Safe` : every head variable of every rule occurs in its body.
- `Atom.WellFormed`, `GroundAtom.WellFormed`, `Rule.WellFormed`, `Program.WellFormed` : every atom has as many arguments as the arity of its predicate.
- `Program.ground` : all instances of the rules with variables assigned in a given domain.
- `Program.eval` : naive evaluation of the program grounded over the active domain.

## Main statements

- `Program.args_mem_domain` : for safe programs, derived facts use only active-domain constants.
- `Program.ground_derives_iff` : for safe programs, grounding preserves derivability.
- `Program.mem_eval_iff` : for safe programs, `g ∈ P.eval X ↔ P.Derives X g`.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open Cslib.Logic.Horn (DefiniteClause FinProgram)

/-- A term: a variable or a constant. -/
inductive Term (Var Const : Type*) where
  | var (x : Var)
  | const (c : Const)
deriving DecidableEq

/-- An atom `p(t₁, …, tₖ)`, possibly containing variables. -/
structure Atom (Pred Var Const : Type*) where
  /-- The predicate symbol. -/
  pred : Pred
  /-- The arguments. -/
  args : List (Term Var Const)
deriving DecidableEq

/-- A ground atom (fact) `p(c₁, …, cₖ)`. -/
structure GroundAtom (Pred Const : Type*) where
  /-- The predicate symbol. -/
  pred : Pred
  /-- The arguments. -/
  args : List Const
deriving DecidableEq

/-- A rule `head :- body₁, …, bodyₙ`. -/
structure Rule (Pred Var Const : Type*) where
  /-- The conclusion. -/
  head : Atom Pred Var Const
  /-- The premises. -/
  body : Finset (Atom Pred Var Const)
deriving DecidableEq

/-- A function-free Horn program. -/
structure Program (Pred Var Const : Type*) where
  /-- The rules of the program. -/
  rules : Finset (Rule Pred Var Const)

variable {Pred Var Const : Type*}

/-! ### Arities -/

/-- The atom has as many arguments as the arity of its predicate. -/
def Atom.WellFormed (arity : Pred → ℕ) (a : Atom Pred Var Const) : Prop :=
  a.args.length = arity a.pred

/-- The ground atom has as many arguments as the arity of its predicate. -/
def GroundAtom.WellFormed (arity : Pred → ℕ) (g : GroundAtom Pred Const) : Prop :=
  g.args.length = arity g.pred

/-- Every atom of the rule is well-formed. -/
def Rule.WellFormed (arity : Pred → ℕ) (r : Rule Pred Var Const) : Prop :=
  r.head.WellFormed arity ∧ ∀ b ∈ r.body, b.WellFormed arity

/-- Every rule of the program is well-formed. -/
def Program.WellFormed (arity : Pred → ℕ) (P : Program Pred Var Const) : Prop :=
  ∀ r ∈ P.rules, r.WellFormed arity

/-! ### Variables, constants, substitution -/

namespace Term

/-- The variables of a term. -/
def vars : Term Var Const → Finset Var
  | var x => {x}
  | const _ => ∅

/-- The constants of a term. -/
def consts : Term Var Const → Finset Const
  | var _ => ∅
  | const c => {c}

/-- Apply a substitution, giving a constant. -/
def subst (σ : Var → Const) : Term Var Const → Const
  | var x => σ x
  | const c => c

theorem subst_congr {σ τ : Var → Const} :
    ∀ {t : Term Var Const}, (∀ x ∈ t.vars, σ x = τ x) → t.subst σ = t.subst τ
  | var x, h => h x (Finset.mem_singleton_self x)
  | const _, _ => rfl

end Term

namespace Atom

variable [DecidableEq Var] [DecidableEq Const]

/-- The variables of an atom. -/
def vars (a : Atom Pred Var Const) : Finset Var :=
  a.args.toFinset.biUnion Term.vars

/-- The constants of an atom. -/
def consts (a : Atom Pred Var Const) : Finset Const :=
  a.args.toFinset.biUnion Term.consts

omit [DecidableEq Var] [DecidableEq Const] in
/-- Apply a substitution, giving a ground atom. -/
def subst (σ : Var → Const) (a : Atom Pred Var Const) : GroundAtom Pred Const :=
  ⟨a.pred, a.args.map (Term.subst σ)⟩

theorem mem_vars {a : Atom Pred Var Const} {x : Var} :
    x ∈ a.vars ↔ ∃ t ∈ a.args, x ∈ t.vars := by
  simp [vars]

theorem subst_congr {σ τ : Var → Const} {a : Atom Pred Var Const}
    (h : ∀ x ∈ a.vars, σ x = τ x) : a.subst σ = a.subst τ :=
  congrArg (GroundAtom.mk a.pred) <| List.map_congr_left fun t ht =>
    Term.subst_congr fun x hx => h x (mem_vars.2 ⟨t, ht, hx⟩)

/-- The value of a variable of `a` occurs among the arguments of `a.subst σ`. -/
theorem subst_mem_args {σ : Var → Const} {a : Atom Pred Var Const} {x : Var}
    (hx : x ∈ a.vars) : σ x ∈ (a.subst σ).args := by
  obtain ⟨t, ht, hxt⟩ := mem_vars.1 hx
  cases t with
  | var y =>
    rw [Finset.mem_singleton.1 hxt]
    exact List.mem_map_of_mem ht
  | const _ => exact absurd hxt (Finset.notMem_empty x)

/-- Each argument of `a.subst σ` is the value of a variable of `a` or a constant of `a`. -/
theorem mem_args_subst {σ : Var → Const} {a : Atom Pred Var Const} {c : Const}
    (hc : c ∈ (a.subst σ).args) : (∃ x ∈ a.vars, σ x = c) ∨ c ∈ a.consts := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  cases t with
  | var x => exact Or.inl ⟨x, mem_vars.2 ⟨_, ht, Finset.mem_singleton_self x⟩, rfl⟩
  | const c => exact Or.inr (by simpa [consts] using ⟨_, ht, Finset.mem_singleton_self c⟩)

end Atom

namespace Rule

variable [DecidableEq Var] [DecidableEq Const]

/-- The variables of a rule. -/
def vars (r : Rule Pred Var Const) : Finset Var :=
  r.head.vars ∪ r.body.biUnion Atom.vars

/-- The constants of a rule. -/
def consts (r : Rule Pred Var Const) : Finset Const :=
  r.head.consts ∪ r.body.biUnion Atom.consts

/-- Every variable of the head occurs in the body (range restriction). -/
def Safe (r : Rule Pred Var Const) : Prop :=
  r.head.vars ⊆ r.body.biUnion Atom.vars

/-- Every variable of a safe rule occurs in some body atom. -/
theorem Safe.exists_body {r : Rule Pred Var Const} (hr : r.Safe) {x : Var} (hx : x ∈ r.vars) :
    ∃ b ∈ r.body, x ∈ b.vars := by
  rcases Finset.mem_union.1 hx with hx | hx
  · exact Finset.mem_biUnion.1 (hr hx)
  · exact Finset.mem_biUnion.1 hx

end Rule

namespace Program

/-- Derivability from input facts `X`, under arbitrary substitutions. -/
inductive Derives (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    GroundAtom Pred Const → Prop
  | fact {g : GroundAtom Pred Const} : g ∈ X → Derives P X g
  | rule {r : Rule Pred Var Const} : r ∈ P.rules → (σ : Var → Const) →
      (∀ b ∈ r.body, Derives P X (b.subst σ)) → Derives P X (r.head.subst σ)

variable [DecidableEq Var] [DecidableEq Const]

/-- Every rule of the program is safe. -/
def Safe (P : Program Pred Var Const) : Prop :=
  ∀ r ∈ P.rules, r.Safe

/-- The active domain: the constants of the input facts and of the program. -/
def domain (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) : Finset Const :=
  X.biUnion (fun g => g.args.toFinset) ∪ P.rules.biUnion Rule.consts

/-- For safe programs, derived facts mention only active-domain constants. -/
theorem args_mem_domain {P : Program Pred Var Const} (hP : P.Safe)
    {X : Finset (GroundAtom Pred Const)} {g : GroundAtom Pred Const} (h : P.Derives X g) :
    ∀ c ∈ g.args, c ∈ P.domain X := by
  induction h with
  | fact hg =>
    exact fun c hc => Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨_, hg, List.mem_toFinset.2 hc⟩)
  | @rule r hr σ _ ih =>
    intro c hc
    rcases Atom.mem_args_subst hc with ⟨x, hx, rfl⟩ | hc
    · obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 (hP r hr hx)
      exact ih b hb _ (Atom.subst_mem_args hxb)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_union_left _ hc⟩)

/-! ### Grounding -/

/-- The ground instance of rule `r` under `σ`. -/
def groundRule [DecidableEq Pred] (r : Rule Pred Var Const) (σ : Var → Const) :
    DefiniteClause (GroundAtom Pred Const) :=
  ⟨r.body.image (Atom.subst σ), r.head.subst σ⟩

theorem groundRule_congr [DecidableEq Pred] {r : Rule Pred Var Const} {σ τ : Var → Const}
    (h : ∀ x ∈ r.vars, σ x = τ x) : groundRule r σ = groundRule r τ := by
  unfold groundRule
  rw [Atom.subst_congr fun x hx => h x (Finset.mem_union_left _ hx),
    Finset.image_congr fun b hb => Atom.subst_congr fun x hx =>
      h x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, hx⟩))]

variable [Inhabited Const]

/-- Extend an assignment of the variables in `s` to all variables, sending others to `default`. -/
def extend (s : Finset Var) (f : ∀ x ∈ s, Const) : Var → Const :=
  fun x => if h : x ∈ s then f x h else default

variable [DecidableEq Pred]

/-- All ground instances of the rules, with variables assigned in `dom`. -/
def ground (P : Program Pred Var Const) (dom : Finset Const) :
    FinProgram (GroundAtom Pred Const) :=
  ⟨P.rules.biUnion fun r => (r.vars.pi fun _ => dom).image fun f => groundRule r (extend _ f)⟩

/-- For safe programs, grounding over the active domain preserves derivability. -/
theorem ground_derives_iff {P : Program Pred Var Const} (hP : P.Safe)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    (P.ground (P.domain X)).toProgram.Derives ↑X g ↔ P.Derives X g := by
  constructor
  · intro h
    induction h with
    | hyp hg => exact Derives.fact hg
    | rule hc _ ih =>
      obtain ⟨r, hr, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hc
      exact Derives.rule hr _ fun b hb => ih _ (Finset.mem_image_of_mem _ hb)
  · intro h
    induction h with
    | fact hg => exact Horn.Program.Derives.hyp hg
    | @rule r hr τ hbody ih =>
      have hdom : ∀ x ∈ r.vars, τ x ∈ P.domain X := fun x hx => by
        obtain ⟨b, hb, hxb⟩ := (hP r hr).exists_body hx
        exact args_mem_domain hP (hbody b hb) _ (Atom.subst_mem_args hxb)
      have hf : (fun x _ => τ x) ∈ r.vars.pi fun _ => P.domain X := Finset.mem_pi.2 hdom
      have hagree : ∀ x ∈ r.vars, extend r.vars (fun x _ => τ x) x = τ x :=
        fun x hx => by simp [extend, hx]
      have hc : groundRule r τ ∈ (P.ground (P.domain X)).clauses := by
        rw [← groundRule_congr hagree]
        exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image_of_mem _ hf⟩
      refine Horn.Program.Derives.rule (c := groundRule r τ) hc fun b hb => ?_
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      exact ih b' hb'

/-! ### Evaluation -/

/-- Evaluation: ground over the active domain, then run naive evaluation. -/
def eval (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) :
    Finset (GroundAtom Pred Const) :=
  (P.ground (P.domain X)).naiveEval X

/-- **Correctness of evaluation**: for a safe program, evaluation returns exactly the derivable facts. -/
theorem mem_eval_iff {P : Program Pred Var Const} (hP : P.Safe)
    (X : Finset (GroundAtom Pred Const)) (g : GroundAtom Pred Const) :
    g ∈ P.eval X ↔ P.Derives X g :=
  (FinProgram.mem_naiveEval_iff _ X g).trans (ground_derives_iff hP X g)

end Program

end Cslib.Logic.FunctionFreeHorn
