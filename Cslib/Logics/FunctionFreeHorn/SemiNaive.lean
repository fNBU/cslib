/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Basic
public import Mathlib.Data.Multiset.MapFold

/-! # Semi-naive evaluation of function-free Horn programs

This file formalizes evaluation the way bottom-up engines (e.g. Datalog engines) do it: rules are
applied by *matching* body atoms against derived facts and *joining* the resulting partial
substitutions, without grounding the program; and each round after the first uses *semi-naive*
delta rules, which only consider rule instances with at least one body atom among the facts that
were new in the previous round.

## Representation

- A partial substitution (`Binding`) is a finite set of pairs `(x, c)`. Matching an atom against a
  fact yields the pairs it requires (`atomPairs`); extending a binding succeeds iff the union is
  functional. Because union is commutative, joining body atoms in any order gives the same result,
  so the join is a fold over the body's multiset (`Multiset.foldr`, with a `LeftCommutative`
  proof). At runtime this walks the body's underlying list.
- Delta rules are order-free: for each body atom `b`, one version matches `b` against the new facts
  `Δ` and every other body atom against all facts `S`.

## Main definitions

- `Program.ruleStep` : one round of rule-level naive evaluation (match and join, no grounding).
- `Program.semiNaive` : one naive round, then `n` semi-naive rounds, stopping early when `Δ = ∅`.

## Main statements

- `Program.mem_instances` : for a safe rule, the join produces exactly the heads of the rule
  instances whose body atoms are present.
- `Program.union_deltaConsequences` : under the semi-naive invariant, one semi-naive round equals
  one naive round.
- `Program.semiNaive_eq` : `n` semi-naive rounds equal `n + 1` rule-level naive rounds.
- `Program.iterate_ruleStep` : rule-level naive rounds equal naive rounds of the grounded program.
- `Program.semiNaive_eq_eval`, `Program.mem_semiNaive_iff` : with enough rounds, semi-naive
  evaluation returns `P.eval X`, i.e. exactly the derivable facts.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

open Cslib.Logic.Horn (FinProgram)

variable {Pred Var Const : Type*}

/-! ### Bindings -/

/-- A partial substitution, as a finite set of variable–constant pairs. -/
abbrev Binding (Var Const : Type*) := Finset (Var × Const)

namespace Binding

/-- No variable is bound to two constants. -/
def Functional (θ : Binding Var Const) : Prop :=
  ∀ p ∈ θ, ∀ q ∈ θ, p.1 = q.1 → p.2 = q.2

/-- The total substitution `σ` extends `θ`. -/
def Agrees (σ : Var → Const) (θ : Binding Var Const) : Prop :=
  ∀ p ∈ θ, σ p.1 = p.2

variable {σ : Var → Const} {θ θ' : Binding Var Const}

theorem Functional.mono (h : Functional θ) (hsub : θ' ⊆ θ) : Functional θ' :=
  fun p hp q hq => h p (hsub hp) q (hsub hq)

theorem Agrees.functional (h : Agrees σ θ) : Functional θ :=
  fun p hp q hq hpq => by rw [← h p hp, ← h q hq, hpq]

theorem Agrees.mono (h : Agrees σ θ) (hsub : θ' ⊆ θ) : Agrees σ θ' :=
  fun p hp => h p (hsub hp)

theorem agrees_empty : Agrees σ (∅ : Binding Var Const) :=
  fun _ h => absurd h (Finset.notMem_empty _)

variable [DecidableEq Var] [DecidableEq Const]

instance : DecidablePred (Functional (Var := Var) (Const := Const)) :=
  fun θ => by unfold Functional; infer_instance

theorem Agrees.union (h : Agrees σ θ) (h' : Agrees σ θ') : Agrees σ (θ ∪ θ') := by
  intro p hp
  rcases Finset.mem_union.1 hp with hp | hp
  · exact h p hp
  · exact h' p hp

theorem agrees_insert {p : Var × Const} : Agrees σ (insert p θ) ↔ σ p.1 = p.2 ∧ Agrees σ θ := by
  simp [Agrees]

variable [Inhabited Const]

/-- The constant bound to `x`, or `default` if there is none or more than one. -/
def lookup (θ : Binding Var Const) (x : Var) : Const :=
  if h : ∃ p ∈ θ, p.1 = x ∧ ∀ q ∈ θ, q.1 = x → q = p then
    (θ.choose (fun p => p.1 = x) <| by
      obtain ⟨p, hp, hpx, huniq⟩ := h
      exact ⟨p, ⟨hp, hpx⟩, fun q hq => huniq q hq.1 hq.2⟩).2
  else default

theorem lookup_eq (hθ : Functional θ) {p : Var × Const} (hp : p ∈ θ) : θ.lookup p.1 = p.2 := by
  unfold lookup
  split
  · have hu : ∃! a, a ∈ θ ∧ a.1 = p.1 :=
      ⟨p, ⟨hp, rfl⟩, fun q hq => Prod.ext hq.2 (hθ q hq.1 p hp hq.2)⟩
    have hc := Finset.choose_spec (fun q : Var × Const => q.1 = p.1) θ hu
    exact hθ _ hc.1 p hp hc.2
  · rename_i h
    exact absurd ⟨p, hp, rfl, fun q hq hqx => Prod.ext hqx (hθ q hq p hp hqx)⟩ h

theorem agrees_lookup (hθ : Functional θ) : Agrees θ.lookup θ :=
  fun _ hp => lookup_eq hθ hp

theorem Agrees.lookup_eq (h : Agrees σ θ) {p : Var × Const} (hp : p ∈ θ) :
    θ.lookup p.1 = σ p.1 :=
  (Binding.lookup_eq h.functional hp).trans (h p hp).symm

end Binding

open Binding

variable [DecidableEq Pred] [DecidableEq Var] [DecidableEq Const]

/-! ### Matching -/

/-- The pairs required to match argument terms against constants, if the match can succeed. -/
def argPairs : List (Term Var Const) → List Const → Option (Binding Var Const)
  | [], [] => some ∅
  | .var x :: ts, c :: cs => (argPairs ts cs).map (insert (x, c))
  | .const d :: ts, c :: cs => if d = c then argPairs ts cs else none
  | _, _ => none

theorem argPairs_spec (σ : Var → Const) :
    ∀ (ts : List (Term Var Const)) (cs : List Const),
      ts.map (Term.subst σ) = cs ↔ ∃ P, argPairs ts cs = some P ∧ Agrees σ P
  | [], [] => ⟨fun _ => ⟨∅, rfl, agrees_empty⟩, fun _ => rfl⟩
  | [], _ :: _ => by simp [argPairs]
  | _ :: _, [] => by simp [argPairs]
  | .var x :: ts, c :: cs => by
    rw [List.map_cons, List.cons.injEq, argPairs_spec σ ts cs]
    simp only [argPairs, Term.subst]
    constructor
    · rintro ⟨hx, P, hP, ha⟩
      exact ⟨insert (x, c) P, by rw [hP]; rfl, agrees_insert.2 ⟨hx, ha⟩⟩
    · rintro ⟨P, hP, ha⟩
      cases h : argPairs ts cs with
      | none => rw [h] at hP; exact absurd hP (by simp)
      | some P₀ =>
        rw [h] at hP
        obtain rfl := Option.some.inj hP
        exact ⟨(agrees_insert.1 ha).1, P₀, rfl, (agrees_insert.1 ha).2⟩
  | .const d :: ts, c :: cs => by
    rw [List.map_cons, List.cons.injEq, argPairs_spec σ ts cs]
    simp only [argPairs, Term.subst]
    by_cases hdc : d = c <;> simp [hdc]

theorem argPairs_vars : ∀ {ts : List (Term Var Const)} {cs : List Const} {P : Binding Var Const},
    argPairs ts cs = some P → ∀ t ∈ ts, ∀ x ∈ t.vars, ∃ c, (x, c) ∈ P
  | [], [], _, _, _, ht, _, _ => absurd ht List.not_mem_nil
  | .var y :: ts, c :: cs, P, h, t, ht, x, hx => by
    simp only [argPairs] at h
    cases h' : argPairs ts cs with
    | none => rw [h'] at h; exact absurd h (by simp)
    | some P₀ =>
      rw [h'] at h
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.1 ht with rfl | ht
      · rw [Finset.mem_singleton.1 hx]
        exact ⟨c, Finset.mem_insert_self _ _⟩
      · obtain ⟨c', hc'⟩ := argPairs_vars h' t ht x hx
        exact ⟨c', Finset.mem_insert_of_mem hc'⟩
  | .const d :: ts, c :: cs, P, h, t, ht, x, hx => by
    simp only [argPairs] at h
    split at h
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd hx (Finset.notMem_empty x)
      · exact argPairs_vars h t ht x hx
    · exact absurd h (by simp)
  | [], _ :: _, _, h, _, _, _, _ => by simp [argPairs] at h
  | .var _ :: _, [], _, h, _, _, _, _ => by simp [argPairs] at h
  | .const _ :: _, [], _, h, _, _, _, _ => by simp [argPairs] at h

/-- The pairs required to match atom `a` against fact `g`, if the match can succeed. -/
def atomPairs (a : Atom Pred Var Const) (g : GroundAtom Pred Const) : Option (Binding Var Const) :=
  if a.pred = g.pred then argPairs a.args g.args else none

theorem atomPairs_spec (σ : Var → Const) (a : Atom Pred Var Const) (g : GroundAtom Pred Const) :
    a.subst σ = g ↔ ∃ P, atomPairs a g = some P ∧ Agrees σ P := by
  obtain ⟨q, cs⟩ := g
  simp only [Atom.subst, GroundAtom.mk.injEq, atomPairs]
  by_cases hq : a.pred = q
  · simp only [hq, true_and, ↓reduceIte]
    exact argPairs_spec σ a.args cs
  · simp [hq]

theorem atomPairs_vars {a : Atom Pred Var Const} {g : GroundAtom Pred Const}
    {P : Binding Var Const} (h : atomPairs a g = some P) {x : Var} (hx : x ∈ a.vars) :
    ∃ c, (x, c) ∈ P := by
  unfold atomPairs at h
  split at h
  · obtain ⟨t, ht, hxt⟩ := Atom.mem_vars.1 hx
    exact argPairs_vars h t ht x hxt
  · exact absurd h (by simp)

/-! ### Joins -/

/-- The bindings extending `θ` by a match of `b` against `g`. -/
def extend (b : Atom Pred Var Const) (g : GroundAtom Pred Const) (θ : Binding Var Const) :
    Finset (Binding Var Const) :=
  (atomPairs b g).elim ∅ fun P => if (θ ∪ P).Functional then {θ ∪ P} else ∅

theorem mem_extend {b : Atom Pred Var Const} {g : GroundAtom Pred Const}
    {θ θ' : Binding Var Const} :
    θ' ∈ extend b g θ ↔ ∃ P, atomPairs b g = some P ∧ (θ ∪ P).Functional ∧ θ' = θ ∪ P := by
  unfold extend
  cases h : atomPairs b g with
  | none => simp
  | some P =>
    simp only [Option.elim_some]
    split_ifs with hf <;> simp [hf]

/-- One join step: extend every binding by a match of `b` against the facts `F b`. -/
def joinStep (F : Atom Pred Var Const → Finset (GroundAtom Pred Const))
    (b : Atom Pred Var Const) (Θ : Finset (Binding Var Const)) : Finset (Binding Var Const) :=
  Θ.biUnion fun θ => (F b).biUnion fun g => extend b g θ

theorem mem_joinStep {F : Atom Pred Var Const → Finset (GroundAtom Pred Const)}
    {b : Atom Pred Var Const} {Θ : Finset (Binding Var Const)} {θ' : Binding Var Const} :
    θ' ∈ joinStep F b Θ ↔ ∃ θ ∈ Θ, ∃ g ∈ F b, ∃ P, atomPairs b g = some P ∧
      (θ ∪ P).Functional ∧ θ' = θ ∪ P := by
  simp only [joinStep, Finset.mem_biUnion, mem_extend]

theorem joinStep_comm_aux {F : Atom Pred Var Const → Finset (GroundAtom Pred Const)}
    {b₁ b₂ : Atom Pred Var Const} {Θ : Finset (Binding Var Const)} {θ' : Binding Var Const}
    (h : θ' ∈ joinStep F b₁ (joinStep F b₂ Θ)) : θ' ∈ joinStep F b₂ (joinStep F b₁ Θ) := by
  obtain ⟨θ₂, h₂, g₁, hg₁, P₁, hP₁, hf₁, rfl⟩ := mem_joinStep.1 h
  obtain ⟨θ₀, h₀, g₂, hg₂, P₂, hP₂, _, rfl⟩ := mem_joinStep.1 h₂
  have heq : θ₀ ∪ P₂ ∪ P₁ = θ₀ ∪ P₁ ∪ P₂ := Finset.union_right_comm _ _ _
  rw [heq] at hf₁ ⊢
  refine mem_joinStep.2 ⟨θ₀ ∪ P₁, ?_, g₂, hg₂, P₂, hP₂, hf₁, rfl⟩
  exact mem_joinStep.2 ⟨θ₀, h₀, g₁, hg₁, P₁, hP₁, hf₁.mono Finset.subset_union_left, rfl⟩

instance (F : Atom Pred Var Const → Finset (GroundAtom Pred Const)) :
    LeftCommutative (joinStep F) :=
  ⟨fun _ _ _ => Finset.ext fun _ => ⟨joinStep_comm_aux, joinStep_comm_aux⟩⟩

/-- The join of the atoms `B`, each matched against its facts `F b`. -/
def join (F : Atom Pred Var Const → Finset (GroundAtom Pred Const))
    (B : Multiset (Atom Pred Var Const)) : Finset (Binding Var Const) :=
  B.foldr (joinStep F) {∅}

/-- Soundness of the join: every result is functional and contains a match of every atom. -/
theorem of_mem_join (F : Atom Pred Var Const → Finset (GroundAtom Pred Const))
    (B : Multiset (Atom Pred Var Const)) {θ : Binding Var Const} (h : θ ∈ join F B) :
    θ.Functional ∧ ∀ b ∈ B, ∃ g ∈ F b, ∃ P, atomPairs b g = some P ∧ P ⊆ θ := by
  induction B using Multiset.induction_on generalizing θ with
  | empty =>
    obtain rfl := Finset.mem_singleton.1 h
    exact ⟨fun _ hp => absurd hp (Finset.notMem_empty _), fun _ hb => absurd hb (by simp)⟩
  | cons b B ih =>
    rw [join, Multiset.foldr_cons] at h
    obtain ⟨θ₀, h₀, g, hg, P, hP, hf, rfl⟩ := mem_joinStep.1 h
    refine ⟨hf, fun b' hb' => ?_⟩
    rcases Multiset.mem_cons.1 hb' with rfl | hb'
    · exact ⟨g, hg, P, hP, Finset.subset_union_right⟩
    · obtain ⟨g', hg', P', hP', hsub⟩ := (ih h₀).2 b' hb'
      exact ⟨g', hg', P', hP', hsub.trans Finset.subset_union_left⟩

/-- Completeness of the join: every substitution whose instances are present extends a result. -/
theorem exists_mem_join (F : Atom Pred Var Const → Finset (GroundAtom Pred Const))
    (B : Multiset (Atom Pred Var Const)) {σ : Var → Const}
    (h : ∀ b ∈ B, b.subst σ ∈ F b) : ∃ θ ∈ join F B, Agrees σ θ := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨∅, Finset.mem_singleton_self _, agrees_empty⟩
  | cons b B ih =>
    obtain ⟨θ₀, h₀, ha₀⟩ := ih fun b' hb' => h b' (Multiset.mem_cons_of_mem hb')
    obtain ⟨P, hP, haP⟩ := (atomPairs_spec σ b _).1 rfl
    have ha := ha₀.union haP
    refine ⟨θ₀ ∪ P, ?_, ha⟩
    rw [join, Multiset.foldr_cons]
    exact mem_joinStep.2 ⟨θ₀, h₀, _, h b (Multiset.mem_cons_self _ _), P, hP, ha.functional, rfl⟩

/-! ### Rule instances -/

variable [Inhabited Const]

/-- Heads of the instances of rule `r` whose body atoms `b` match facts in `F b`. -/
def instances (F : Atom Pred Var Const → Finset (GroundAtom Pred Const))
    (r : Rule Pred Var Const) : Finset (GroundAtom Pred Const) :=
  (join F r.body.val).image fun θ => r.head.subst θ.lookup

/-- **Correctness of matching and joining** for a safe rule. -/
theorem mem_instances {F : Atom Pred Var Const → Finset (GroundAtom Pred Const)}
    {r : Rule Pred Var Const} (hr : r.Safe) {g : GroundAtom Pred Const} :
    g ∈ instances F r ↔
      ∃ σ : Var → Const, (∀ b ∈ r.body, b.subst σ ∈ F b) ∧ r.head.subst σ = g := by
  constructor
  · intro h
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hf, hmatch⟩ := of_mem_join F _ hθ
    refine ⟨θ.lookup, fun b hb => ?_, rfl⟩
    obtain ⟨g, hg, P, hP, hsub⟩ := hmatch b hb
    rw [(atomPairs_spec _ b g).2 ⟨P, hP, (agrees_lookup hf).mono hsub⟩]
    exact hg
  · rintro ⟨σ, hbody, rfl⟩
    obtain ⟨θ, hθ, ha⟩ := exists_mem_join F r.body.val fun b hb => hbody b hb
    refine Finset.mem_image.2 ⟨θ, hθ, Atom.subst_congr fun x hx => ?_⟩
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 (hr hx)
    obtain ⟨g, _, P, hP, hsub⟩ := (of_mem_join F _ hθ).2 b hb
    obtain ⟨c, hc⟩ := atomPairs_vars hP hxb
    exact ha.lookup_eq (hsub hc)

/-! ### Rule-level naive and semi-naive rounds -/

namespace Program

/-- All rule-instance heads whose body atoms are in `S`. -/
def consequences (P : Program Pred Var Const) (S : Finset (GroundAtom Pred Const)) :
    Finset (GroundAtom Pred Const) :=
  P.rules.biUnion (instances fun _ => S)

/-- One round of rule-level naive evaluation. -/
def ruleStep (P : Program Pred Var Const) (S : Finset (GroundAtom Pred Const)) :
    Finset (GroundAtom Pred Const) :=
  S ∪ P.consequences S

/-- Semi-naive delta rules: for each body atom `b`, match `b` against `Δ` and the rest against
`S`. -/
def deltaConsequences (P : Program Pred Var Const) (S Δ : Finset (GroundAtom Pred Const)) :
    Finset (GroundAtom Pred Const) :=
  P.rules.biUnion fun r => r.body.biUnion fun b => instances (fun b' => if b' = b then Δ else S) r

variable {P : Program Pred Var Const}

theorem mem_consequences (hP : P.Safe) {S : Finset (GroundAtom Pred Const)}
    {g : GroundAtom Pred Const} :
    g ∈ P.consequences S ↔
      ∃ r ∈ P.rules, ∃ σ : Var → Const, (∀ b ∈ r.body, b.subst σ ∈ S) ∧ r.head.subst σ = g := by
  simp only [consequences, Finset.mem_biUnion]
  exact exists_congr fun r => and_congr_right fun hr => mem_instances (hP r hr)

theorem mem_deltaConsequences (hP : P.Safe) {S Δ : Finset (GroundAtom Pred Const)}
    {g : GroundAtom Pred Const} :
    g ∈ P.deltaConsequences S Δ ↔ ∃ r ∈ P.rules, ∃ b ∈ r.body, ∃ σ : Var → Const,
      (∀ b' ∈ r.body, b'.subst σ ∈ if b' = b then Δ else S) ∧ r.head.subst σ = g := by
  simp only [deltaConsequences, Finset.mem_biUnion]
  exact exists_congr fun r => and_congr_right fun hr =>
    exists_congr fun b => and_congr_right fun _ => mem_instances (hP r hr)

/-- **One semi-naive round equals one naive round**, given the semi-naive invariant: `S` contains
`S_old` and every consequence of `S_old`, and `Δ = S \ S_old`. -/
theorem union_deltaConsequences (hP : P.Safe) {S_old S : Finset (GroundAtom Pred Const)}
    (_hsub : S_old ⊆ S) (hcl : P.consequences S_old ⊆ S) :
    S ∪ P.deltaConsequences S (S \ S_old) = P.ruleStep S := by
  ext g
  simp only [ruleStep, Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨r, hr, b, _, σ, hbody, rfl⟩ := (mem_deltaConsequences hP).1 h
      refine Or.inr ((mem_consequences hP).2 ⟨r, hr, σ, fun b' hb' => ?_, rfl⟩)
      have := hbody b' hb'
      split_ifs at this
      · exact (Finset.mem_sdiff.1 this).1
      · exact this
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨r, hr, σ, hbody, rfl⟩ := (mem_consequences hP).1 h
      by_cases hold : ∀ b ∈ r.body, b.subst σ ∈ S_old
      · exact Or.inl (hcl ((mem_consequences hP).2 ⟨r, hr, σ, hold, rfl⟩))
      · simp only [not_forall] at hold
        obtain ⟨b, hb, hbS⟩ := hold
        refine Or.inr ((mem_deltaConsequences hP).2 ⟨r, hr, b, hb, σ, fun b' hb' => ?_, rfl⟩)
        split_ifs with hbb
        · subst hbb
          exact Finset.mem_sdiff.2 ⟨hbody b' hb', hbS⟩
        · exact hbody b' hb'

/-- Semi-naive rounds: stop when `Δ` is empty; otherwise add the new delta consequences and make
them the next `Δ`. -/
def semiNaiveLoop (P : Program Pred Var Const) :
    ℕ → Finset (GroundAtom Pred Const) → Finset (GroundAtom Pred Const) →
      Finset (GroundAtom Pred Const)
  | 0, S, _ => S
  | n + 1, S, Δ =>
    if Δ = ∅ then S
    else P.semiNaiveLoop n (S ∪ (P.deltaConsequences S Δ \ S)) (P.deltaConsequences S Δ \ S)

/-- Semi-naive evaluation: one naive round (which also fires rules with empty bodies), then up to
`n` semi-naive rounds. -/
def semiNaive (P : Program Pred Var Const) (X : Finset (GroundAtom Pred Const)) (n : ℕ) :
    Finset (GroundAtom Pred Const) :=
  P.semiNaiveLoop n (P.ruleStep X) (P.ruleStep X \ X)

theorem semiNaiveLoop_eq (hP : P.Safe) :
    ∀ (n : ℕ) {S_old S : Finset (GroundAtom Pred Const)}, S_old ⊆ S → P.consequences S_old ⊆ S →
      P.semiNaiveLoop n S (S \ S_old) = (P.ruleStep)^[n] S
  | 0, _, _, _, _ => rfl
  | n + 1, S_old, S, hsub, hcl => by
    have hstep := union_deltaConsequences hP hsub hcl
    simp only [semiNaiveLoop]
    split
    · rename_i hΔ
      have hS : S = S_old := le_antisymm (Finset.sdiff_eq_empty_iff_subset.1 hΔ) hsub
      have hfix : P.ruleStep S = S := by
        rw [ruleStep, Finset.union_eq_left]
        exact hS ▸ hcl
      exact (Function.iterate_fixed hfix (n + 1)).symm
    · rw [Function.iterate_succ_apply, ← hstep, Finset.union_sdiff_self_eq_union]
      have hΔ' : P.deltaConsequences S (S \ S_old) \ S =
          (S ∪ P.deltaConsequences S (S \ S_old)) \ S := (Finset.union_sdiff_left _ _).symm
      rw [hΔ']
      exact semiNaiveLoop_eq hP n Finset.subset_union_left (by
        rw [hstep]
        exact Finset.subset_union_right)

/-- **`n` semi-naive rounds equal `n + 1` rule-level naive rounds.** -/
theorem semiNaive_eq (hP : P.Safe) (X : Finset (GroundAtom Pred Const)) (n : ℕ) :
    P.semiNaive X n = (P.ruleStep)^[n + 1] X := by
  have h := semiNaiveLoop_eq hP n (S_old := X) (S := P.ruleStep X) Finset.subset_union_left
    Finset.subset_union_right
  rw [semiNaive, h, Function.iterate_succ_apply]

/-! ### Connection to grounding -/

omit [DecidableEq Pred] [DecidableEq Const] [Inhabited Const] in
theorem groundRule_mem_ground [Inhabited Const] [DecidableEq Pred] [DecidableEq Const]
    {r : Rule Pred Var Const} (hr : r ∈ P.rules) {dom : Finset Const} {σ : Var → Const}
    (hdom : ∀ x ∈ r.vars, σ x ∈ dom) : groundRule r σ ∈ (P.ground dom).clauses := by
  have hf : (fun x _ => σ x) ∈ r.vars.pi fun _ => dom := Finset.mem_pi.2 hdom
  have hagree : ∀ x ∈ r.vars, extend r.vars (fun x _ => σ x) x = σ x :=
    fun x hx => by simp [Program.extend, hx]
  rw [← groundRule_congr hagree]
  exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image_of_mem _ hf⟩

/-- On facts over the active domain, a rule-level round equals a round of the grounded program. -/
theorem ruleStep_eq_step_ground (hP : P.Safe) (X : Finset (GroundAtom Pred Const))
    {S : Finset (GroundAtom Pred Const)} (hS : ∀ g ∈ S, ∀ c ∈ g.args, c ∈ P.domain X) :
    P.ruleStep S = (P.ground (P.domain X)).step S := by
  ext g
  rw [FinProgram.mem_step, ruleStep, Finset.mem_union, mem_consequences hP]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, hr, σ, hbody, rfl⟩
    have hdom : ∀ x ∈ r.vars, σ x ∈ P.domain X := fun x hx => by
      obtain ⟨b, hb, hxb⟩ := (hP r hr).exists_body hx
      exact hS _ (hbody b hb) _ (Atom.subst_mem_args hxb)
    refine ⟨groundRule r σ, groundRule_mem_ground hr hdom, fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hbody b hb
  · rintro ⟨c, hc, hbody, rfl⟩
    obtain ⟨r, hr, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨r, hr, _, fun b hb => hbody (Finset.mem_image_of_mem _ hb), rfl⟩

/-- **Rule-level naive rounds equal naive rounds of the grounded program.** -/
theorem iterate_ruleStep (hP : P.Safe) (X : Finset (GroundAtom Pred Const)) (n : ℕ) :
    (P.ruleStep)^[n] X = (P.ground (P.domain X)).iter X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, FinProgram.iter_succ]
    refine ruleStep_eq_step_ground hP X fun g hg => ?_
    exact args_mem_domain hP ((ground_derives_iff hP X g).1
      ((P.ground (P.domain X)).derives_of_mem_iter n hg))

/-- **Semi-naive evaluation computes `P.eval X`** once it has enough rounds. Since it stops as soon
as `Δ` is empty, a larger bound costs nothing. -/
theorem semiNaive_eq_eval (hP : P.Safe) (X : Finset (GroundAtom Pred Const)) {n : ℕ}
    (hn : (P.ground (P.domain X)).heads.card ≤ n) : P.semiNaive X n = P.eval X := by
  rw [semiNaive_eq hP, iterate_ruleStep hP, eval, FinProgram.naiveEval]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hfix := (P.ground (P.domain X)).step_naiveEval X
  rw [FinProgram.naiveEval] at hfix
  rw [show (P.ground (P.domain X)).heads.card + k + 1 =
      k + ((P.ground (P.domain X)).heads.card + 1) by omega,
    FinProgram.iter, Function.iterate_add_apply]
  exact Function.iterate_fixed hfix k

/-- **Correctness of semi-naive evaluation.** -/
theorem mem_semiNaive_iff (hP : P.Safe) (X : Finset (GroundAtom Pred Const)) {n : ℕ}
    (hn : (P.ground (P.domain X)).heads.card ≤ n) (g : GroundAtom Pred Const) :
    g ∈ P.semiNaive X n ↔ P.Derives X g := by
  rw [semiNaive_eq_eval hP X hn]
  exact mem_eval_iff hP X g

end Program

end Cslib.Logic.FunctionFreeHorn
