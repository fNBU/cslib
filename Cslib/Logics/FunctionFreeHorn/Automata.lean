/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FunctionFreeHorn.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Prod

/-! # Deterministic finite automata as function-free Horn programs

A DFA over alphabet `α` with states `σ` becomes a function-free Horn program (e.g. a Datalog
program) with one unary predicate per state. A word `w` becomes the facts `first(0)`,
`last(|w|)`, `succ(k, k+1)` and `letter_{w[k]}(k+1)`. The rules are

* `state_{start}(i) :- first(i)`,
* `state_{step q a}(j) :- state_q(i), succ(i, j), letter_a(j)` for every state `q` and letter `a`,
* `accept() :- state_q(i), last(i)` for every accepting state `q`.

## Main statements

- `DFAEncoding.derives_state_iff` : `state_q(k)` is derivable iff `k ≤ |w|` and `q` is the
  state after reading the first `k` letters.
- `DFAEncoding.derives_accept_iff` : `accept()` is derivable iff the DFA accepts `w`.
- `DFAEncoding.accept_mem_eval_iff` : the same for `Program.eval`, the evaluator.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

/-- Predicates of the encoding. -/
inductive DFAPred (α σ : Type*) where
  | state (q : σ)
  | letter (a : α)
  | succ
  | first
  | last
  | accept
deriving DecidableEq

/-- The two variables of the encoding. -/
inductive DFAVar where
  | i
  | j
deriving DecidableEq

namespace DFAEncoding

theorem evalFrom_take_succ {α σ : Type*} (M : _root_.DFA α σ) (w : List α) {k : ℕ}
    (hk : k < w.length) :
    M.evalFrom M.start (w.take (k + 1)) = M.step (M.evalFrom M.start (w.take k)) w[k] := by
  rw [List.take_succ_eq_append_getElem hk, _root_.DFA.evalFrom_append_singleton]

variable {α σ : Type*} [DecidableEq α] [DecidableEq σ]

/-- The variable `i` as a term. -/
abbrev vi : Term DFAVar ℕ := .var .i
/-- The variable `j` as a term. -/
abbrev vj : Term DFAVar ℕ := .var .j

/-- `state_{step q a}(j) :- state_q(i), succ(i, j), letter_a(j)`. -/
def transRule (M : _root_.DFA α σ) (q : σ) (a : α) : Rule (DFAPred α σ) DFAVar ℕ :=
  ⟨⟨.state (M.step q a), [vj]⟩, {⟨.state q, [vi]⟩, ⟨.succ, [vi, vj]⟩, ⟨.letter a, [vj]⟩}⟩

/-- `state_{start}(i) :- first(i)`. -/
def startRule (M : _root_.DFA α σ) : Rule (DFAPred α σ) DFAVar ℕ :=
  ⟨⟨.state M.start, [vi]⟩, {⟨.first, [vi]⟩}⟩

/-- `accept() :- state_q(i), last(i)`. -/
def acceptRule (q : σ) : Rule (DFAPred α σ) DFAVar ℕ :=
  ⟨⟨.accept, []⟩, {⟨.state q, [vi]⟩, ⟨.last, [vi]⟩}⟩

/-- The facts of a word. -/
def facts (w : List α) : Finset (GroundAtom (DFAPred α σ) ℕ) :=
  {⟨.first, [0]⟩, ⟨.last, [w.length]⟩} ∪
    (Finset.range w.length).image (fun k => ⟨.succ, [k, k + 1]⟩) ∪
    Finset.univ.image (fun k : Fin w.length => ⟨.letter w[k], [k.1 + 1]⟩)

variable {w : List α}

theorem first_mem_facts {n : ℕ} :
    (⟨.first, [n]⟩ : GroundAtom (DFAPred α σ) ℕ) ∈ facts w ↔ n = 0 := by
  simp [facts]

theorem last_mem_facts {n : ℕ} :
    (⟨.last, [n]⟩ : GroundAtom (DFAPred α σ) ℕ) ∈ facts w ↔ n = w.length := by
  simp [facts]

theorem succ_mem_facts {m n : ℕ} :
    (⟨.succ, [m, n]⟩ : GroundAtom (DFAPred α σ) ℕ) ∈ facts w ↔ m < w.length ∧ n = m + 1 := by
  simp [facts, eq_comm]

theorem letter_mem_facts {a : α} {n : ℕ} :
    (⟨.letter a, [n]⟩ : GroundAtom (DFAPred α σ) ℕ) ∈ facts w ↔
      ∃ k : Fin w.length, w[k] = a ∧ n = k.1 + 1 := by
  simp [facts, eq_comm]

theorem state_not_mem_facts {q : σ} {args : List ℕ} :
    (⟨.state q, args⟩ : GroundAtom (DFAPred α σ) ℕ) ∉ facts w := by
  simp [facts]

theorem accept_not_mem_facts {args : List ℕ} :
    (⟨.accept, args⟩ : GroundAtom (DFAPred α σ) ℕ) ∉ facts w := by
  simp [facts]

variable (M : _root_.DFA α σ) [Fintype α] [Fintype σ] [DecidablePred (· ∈ M.accept)]

/-- The program of a DFA. -/
def program : Program (DFAPred α σ) DFAVar ℕ :=
  ⟨insert (startRule M) ((Finset.univ ×ˢ Finset.univ).image (fun p => transRule M p.1 p.2) ∪
    (Finset.univ.filter (· ∈ M.accept)).image acceptRule)⟩

theorem mem_program_rules {r : Rule (DFAPred α σ) DFAVar ℕ} :
    r ∈ (program M).rules ↔ r = startRule M ∨ (∃ q a, r = transRule M q a) ∨
      (∃ q ∈ M.accept, r = acceptRule q) := by
  simp only [program, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists]
  constructor
  · rintro (h | ⟨q, a, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q, a, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  · rintro (h | ⟨q, a, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q, a, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)

theorem program_safe : (program M).Safe := by
  intro r hr
  rcases (mem_program_rules M).1 hr with rfl | ⟨q, a, rfl⟩ | ⟨q, _, rfl⟩ <;>
    simp [Rule.Safe, startRule, transRule, acceptRule, Atom.vars, Term.vars, Finset.subset_iff]

/-! ### Soundness -/

/-- What a derivable fact means. -/
def Good (w : List α) (g : GroundAtom (DFAPred α σ) ℕ) : Prop :=
  match g.pred with
  | .state q => ∃ k ≤ w.length, g.args = [k] ∧ q = M.evalFrom M.start (w.take k)
  | .accept => g.args = [] ∧ M.eval w ∈ M.accept
  | _ => g ∈ facts (σ := σ) w

theorem good_of_derives {g : GroundAtom (DFAPred α σ) ℕ}
    (h : (program M).Derives (facts w) g) : Good M w g := by
  induction h with
  | @fact g hg =>
    obtain ⟨p, args⟩ := g
    cases p with
    | state q => exact absurd hg state_not_mem_facts
    | accept => exact absurd hg accept_not_mem_facts
    | _ => exact hg
  | @rule r hr τ _ ih =>
    rcases (mem_program_rules M).1 hr with rfl | ⟨q, a, rfl⟩ | ⟨q, hq, rfl⟩
    · have h1 : τ .i = 0 := first_mem_facts.1 (ih ⟨.first, [vi]⟩ (by simp [startRule]))
      exact ⟨0, Nat.zero_le _, by simp [Atom.subst, startRule, Term.subst, h1], by simp⟩
    · obtain ⟨k, hk, hτi, rfl⟩ : Good M w ⟨.state q, [τ .i]⟩ :=
        ih ⟨.state q, [vi]⟩ (by simp [transRule])
      obtain rfl : τ .i = k := by simpa using hτi
      obtain ⟨hk', hj⟩ : τ .i < w.length ∧ τ .j = τ .i + 1 :=
        succ_mem_facts.1 (ih ⟨.succ, [vi, vj]⟩ (by simp [transRule]))
      obtain ⟨k'', hk'', hj'⟩ : ∃ k : Fin w.length, w[k] = a ∧ τ .j = k.1 + 1 :=
        letter_mem_facts.1 (ih ⟨.letter a, [vj]⟩ (by simp [transRule]))
      have hkk : k''.1 = τ .i := by omega
      refine ⟨τ .i + 1, hk', by simp [Atom.subst, transRule, Term.subst, hj], ?_⟩
      rw [evalFrom_take_succ M w hk', ← hk'']
      simp only [Fin.getElem_fin, hkk]
    · obtain ⟨k, _, hτi, rfl⟩ : Good M w ⟨.state q, [τ .i]⟩ :=
        ih ⟨.state q, [vi]⟩ (by simp [acceptRule])
      obtain rfl : τ .i = k := by simpa using hτi
      have h2 : τ .i = w.length := last_mem_facts.1 (ih ⟨.last, [vi]⟩ (by simp [acceptRule]))
      refine ⟨rfl, ?_⟩
      rw [h2, List.take_length] at hq
      exact hq

/-! ### Completeness -/

theorem derives_state (w : List α) :
    ∀ k ≤ w.length, (program M).Derives (facts w)
      ⟨.state (M.evalFrom M.start (w.take k)), [k]⟩
  | 0, _ => by
    have := Program.Derives.rule (P := program M) (X := facts w)
      ((mem_program_rules M).2 (Or.inl rfl)) (fun _ => 0) fun b hb => by
        simp only [startRule, Finset.mem_singleton] at hb
        subst hb
        exact Program.Derives.fact (first_mem_facts.2 rfl)
    simpa [startRule, Atom.subst, Term.subst] using this
  | k + 1, hk => by
    have hk' : k < w.length := hk
    have ih := derives_state w k hk'.le
    have := Program.Derives.rule (P := program M) (X := facts w)
      ((mem_program_rules M).2 (Or.inr (Or.inl ⟨_, w[k], rfl⟩)))
      (fun v => match v with | .i => k | .j => k + 1) fun b hb => by
        simp only [transRule, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact ih
        · exact Program.Derives.fact (succ_mem_facts.2 ⟨hk', rfl⟩)
        · exact Program.Derives.fact (letter_mem_facts.2 ⟨⟨k, hk'⟩, rfl, rfl⟩)
    rw [evalFrom_take_succ M w hk']
    simpa [transRule, Atom.subst, Term.subst] using this

/-- **`state_q(k)` is derivable iff `q` is the state after the first `k` letters.** -/
theorem derives_state_iff (w : List α) (q : σ) (k : ℕ) :
    (program M).Derives (facts w) ⟨.state q, [k]⟩ ↔
      k ≤ w.length ∧ q = M.evalFrom M.start (w.take k) := by
  constructor
  · intro h
    obtain ⟨k', hk', hargs, rfl⟩ := good_of_derives M h
    obtain rfl : k = k' := by simpa using hargs
    exact ⟨hk', rfl⟩
  · rintro ⟨hk, rfl⟩
    exact derives_state M w k hk

/-- **`accept()` is derivable iff the DFA accepts `w`.** -/
theorem derives_accept_iff (w : List α) :
    (program M).Derives (facts w) ⟨.accept, []⟩ ↔ w ∈ M.accepts := by
  rw [_root_.DFA.mem_accepts]
  constructor
  · exact fun h => (good_of_derives M h).2
  · intro hacc
    have hst := derives_state M w w.length le_rfl
    rw [List.take_length] at hst
    have := Program.Derives.rule (P := program M) (X := facts w)
      ((mem_program_rules M).2 (Or.inr (Or.inr ⟨_, hacc, rfl⟩))) (fun _ => w.length)
      fun b hb => by
        simp only [acceptRule, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact hst
        · exact Program.Derives.fact (last_mem_facts.2 rfl)
    simpa [acceptRule, Atom.subst] using this

/-- **The evaluator decides acceptance**: `accept()` is in the output of `Program.eval` on the
facts of `w` iff the DFA accepts `w`. -/
theorem accept_mem_eval_iff (w : List α) :
    (⟨.accept, []⟩ : GroundAtom (DFAPred α σ) ℕ) ∈ (program M).eval (facts w) ↔
      w ∈ M.accepts :=
  (Program.mem_eval_iff (program_safe M) _ _).trans (derives_accept_iff M w)

end DFAEncoding

end Cslib.Logic.FunctionFreeHorn
