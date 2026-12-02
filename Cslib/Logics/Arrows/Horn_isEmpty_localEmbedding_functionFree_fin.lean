/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Horn.isEmpty_localEmbedding_functionFree_fin -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace Horn.NonLocal

/-- The shape of a phrase of sort atom: a hole or an atom constant. -/
theorem atom_shape {Atom : Type u} [DecidableEq Atom] {H : Horn.PhraseSort → Type}
    {s : Horn.PhraseSort} (hs : s = .atom) (t : Phrase (Horn.signature Atom) H s) :
    ∃ v : H .atom ⊕ Atom, ∀ f : ∀ r, H r → Closed (Horn.signature Atom) r,
      (Horn.denote ((t.bind f).castSort hs) : Atom) = Sum.elim (fun h => (Horn.denote (f .atom h) : Atom)) id v := by
  match s, t, hs with
  | _, .hole h, hs =>
    subst hs
    exact ⟨.inl h, fun f => rfl⟩
  | _, .con (Horn.Constructor.atom a) args, hs => exact ⟨.inr a, fun f => rfl⟩
  | _, .con (Horn.Constructor.clause m) args, hs => cases hs

/-- The shape of a phrase of sort clause: a clause constructor whose head and body atoms are holes or atom constants. -/
theorem clause_shape {Atom : Type u} [DecidableEq Atom] {H : Horn.PhraseSort → Type}
    (hH : H .clause → False) {s : Horn.PhraseSort} (hs : s = .clause)
    (t : Phrase (Horn.signature Atom) H s) :
    ∃ (m : ℕ) (slot : Option (Fin m) → H .atom ⊕ Atom),
      ∀ f : ∀ r, H r → Closed (Horn.signature Atom) r,
        (Horn.denote ((t.bind f).castSort hs) : DefiniteClause Atom) =
          ⟨Finset.univ.image fun j => Sum.elim (fun h => (Horn.denote (f .atom h) : Atom)) id (slot (some j)),
            Sum.elim (fun h => (Horn.denote (f .atom h) : Atom)) id (slot none)⟩ := by
  match s, t, hs with
  | _, .hole h, hs =>
    subst hs
    exact (hH h).elim
  | _, .con (Horn.Constructor.atom a) args, hs => cases hs
  | _, .con (Horn.Constructor.clause m) args, hs =>
      choose slot hslot using fun p => atom_shape (H := H) (Atom := Atom) rfl (args p)
      refine ⟨m, slot, fun f => ?_⟩
      show (⟨Finset.univ.image fun j => (Horn.denote ((args (some j)).bind f) : Atom),
        (Horn.denote ((args none).bind f) : Atom)⟩ : DefiniteClause Atom) = _
      congr 2
      · funext j
        exact hslot (some j) f
      · exact hslot none f

section Source

open FunctionFreeHorn hiding Atom

variable {Pred Var Const : Type u} {arity : Pred → ℕ}

/-- The rule with one body atom, given its head (`none`) and its body atom (`some 0`). -/
def rule₁ (a : Option (Fin 1) → Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom) :
    Closed (FunctionFreeHorn.signature Pred Var Const arity) .rule :=
  Phrase.con (S := FunctionFreeHorn.signature Pred Var Const arity) (FunctionFreeHorn.Constructor.rule 1) a


open scoped Classical

variable (arity) in
/-- The ground atom of `p` with every argument `c`. -/
def gnd (p : Pred) (c : Const) : GroundAtom Pred Const := ⟨p, List.replicate (arity p) c⟩

theorem gnd_wellFormed (p : Pred) (c : Const) : (gnd arity p c).WellFormed arity := by
  simp [GroundAtom.WellFormed, gnd]

variable (Var) in
/-- The closed atom of `p` with every argument the constant `c`. -/
def atomC (p : Pred) (c : Const) : Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom :=
  quoteAtom ((gnd arity p c).toAtom (Var := Var)) (GroundAtom.toAtom_wellFormed (gnd_wellFormed p c))

/-- The closed atom of `p` with every argument the variable `x`. -/
def atomX (p : Pred) (x : Var) : Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom :=
  quoteAtom (⟨p, List.replicate (arity p) (Term.var x)⟩ : FunctionFreeHorn.Atom Pred Var Const)
    (by simp [FunctionFreeHorn.Atom.WellFormed])

variable (Var) in
/-- The input fact `p(c, …, c)`. -/
noncomputable def factC (p : Pred) (c : Const) : Closed (FunctionFreeHorn.signature Pred Var Const arity) .rule :=
  quoteRule ((gnd arity p c).toRule (Var := Var)) (GroundAtom.toRule_wellFormed (gnd_wellFormed p c))

/-- The rule `p(c, …, c) :- p(x, …, x)`. -/
noncomputable def ruleC (p : Pred) (x : Var) (c : Const) : Closed (FunctionFreeHorn.signature Pred Var Const arity) .rule :=
  rule₁ fun | none => atomC Var p c | some _ => atomX p x

theorem denote_atomC (p : Pred) (c : Const) :
    (FunctionFreeHorn.denote (atomC (arity := arity) Var p c) : FunctionFreeHorn.Atom Pred Var Const) =
      (gnd arity p c).toAtom :=
  denote_quoteAtom _ _

theorem denote_atomX (p : Pred) (x : Var) :
    (FunctionFreeHorn.denote (atomX (arity := arity) (Const := Const) p x) : FunctionFreeHorn.Atom Pred Var Const) =
      ⟨p, List.replicate (arity p) (Term.var x)⟩ :=
  denote_quoteAtom _ _

theorem denote_factC (p : Pred) (c : Const) :
    (FunctionFreeHorn.denote (factC (arity := arity) Var p c) : FunctionFreeHorn.Rule Pred Var Const) =
      (gnd arity p c).toRule :=
  denote_quoteRule _ _

theorem denote_ruleC (p : Pred) (x : Var) (c : Const) :
    (FunctionFreeHorn.denote (ruleC (arity := arity) p x c) : FunctionFreeHorn.Rule Pred Var Const) =
      ⟨(gnd arity p c).toAtom, {⟨p, List.replicate (arity p) (Term.var x)⟩}⟩ := by
  change (⟨FunctionFreeHorn.denote (atomC (arity := arity) Var p c),
    Finset.univ.image fun _ : Fin 1 => FunctionFreeHorn.denote (atomX (arity := arity)
    (Const := Const) p x)⟩ : FunctionFreeHorn.Rule Pred Var Const) = _
  rw [denote_atomC, denote_atomX]
  simp


theorem forall₂_replicate_denotes (σ : Var → Option Const) (x : Var) (c : Const) (h : σ x = some c) (n : ℕ) :
    List.Forall₂ (Term.Denotes σ) (List.replicate n (Term.var x)) (List.replicate n c) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons h ih

theorem isTheory_fact (p : Pred) (c : Const) :
    (FunctionFreeHorn.syntacticLogic Pred Var Const arity).IsTheory {factC (arity := arity) Var p c} := by
  refine ⟨Set.finite_singleton _, ?_⟩
  rintro _ rfl
  show (FunctionFreeHorn.denote (factC (arity := arity) Var p c) : FunctionFreeHorn.Rule Pred Var Const).Safe
  rw [denote_factC]
  exact GroundAtom.toRule_safe _

theorem safe_ruleC (p : Pred) (x : Var) (c : Const) :
    (FunctionFreeHorn.denote (ruleC (arity := arity) p x c) : FunctionFreeHorn.Rule Pred Var Const).Safe := by
  rw [denote_ruleC]
  intro y hy
  simp [GroundAtom.toAtom, FunctionFreeHorn.Atom.vars, Term.vars] at hy

theorem isTheory_rule_fact (p : Pred) (x : Var) (a b : Const) :
    (FunctionFreeHorn.syntacticLogic Pred Var Const arity).IsTheory
      {ruleC (arity := arity) p x b, factC (arity := arity) Var p a} := by
  refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  rintro φ (rfl | rfl)
  · exact safe_ruleC p x b
  · show (FunctionFreeHorn.denote (factC (arity := arity) Var p a) : FunctionFreeHorn.Rule Pred Var Const).Safe
    rw [denote_factC]
    exact GroundAtom.toRule_safe _

theorem isTheory_rule (p : Pred) (x : Var) (b : Const) :
    (FunctionFreeHorn.syntacticLogic Pred Var Const arity).IsTheory {ruleC (arity := arity) p x b} :=
  ⟨Set.finite_singleton _, by rintro _ rfl; exact safe_ruleC p x b⟩

theorem closedUnder_fact (p : Pred) (c : Const) (M : Set (GroundAtom Pred Const)) :
    ClosedUnder M (FunctionFreeHorn.denote (factC (arity := arity) Var p c) : FunctionFreeHorn.Rule Pred Var Const) ↔
      gnd arity p c ∈ M := by
  rw [denote_factC]
  constructor
  · intro h
    exact h (fun _ => none) (fun _ hb => absurd hb (Finset.notMem_empty _)) _ ((GroundAtom.matches_toAtom _).2 rfl)
  · intro h σ _ g hg
    exact (GroundAtom.matches_toAtom σ).1 hg ▸ h

/-- A fact entails its own atom. -/
theorem entails_fact_self (p : Pred) (c : Const) :
    (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails {factC (arity := arity) Var p c}
      (atomC (arity := arity) Var p c) := by
  intro M hM σ g hg
  rw [denote_atomC] at hg
  have := (closedUnder_fact p c M).1 (hM _ rfl)
  exact (GroundAtom.matches_toAtom σ).1 hg ▸ this

/-- A fact does not entail the atom of another constant. -/
theorem not_entails_fact_other (p : Pred) (hp : 0 < arity p) {a b : Const} (hab : a ≠ b) :
    ¬ (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails {factC (arity := arity) Var p a}
      (atomC (arity := arity) Var p b) := by
  intro h
  have := h {gnd arity p a} (by
    rintro _ rfl
    exact (closedUnder_fact p a _).2 rfl) (fun _ => none) (gnd arity p b)
    (by rw [denote_atomC]; exact (GroundAtom.matches_toAtom _).2 rfl)
  have h2 : List.replicate (arity p) b = List.replicate (arity p) a := congrArg GroundAtom.args this
  have h3 : b ∈ List.replicate (arity p) a := h2 ▸ List.mem_replicate.2 ⟨hp.ne', rfl⟩
  exact hab (List.eq_of_mem_replicate h3).symm

/-- The rule alone entails nothing. -/
theorem not_entails_rule (p : Pred) (x : Var) (b : Const) :
    ¬ (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails {ruleC (arity := arity) p x b}
      (atomC (arity := arity) Var p b) := by
  intro h
  have := h ∅ (by
    rintro _ rfl σ hσ
    rw [denote_ruleC] at hσ
    obtain ⟨g, hg, _⟩ := hσ _ (Finset.mem_singleton_self _)
    exact absurd hg (Set.notMem_empty _)) (fun _ => none) (gnd arity p b)
    (by rw [denote_atomC]; exact (GroundAtom.matches_toAtom _).2 rfl)
  exact Set.notMem_empty _ this

/-- The rule and a fact entail the head of the rule. -/
theorem entails_rule_fact (p : Pred) (x : Var) (a b : Const) :
    (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails
      {ruleC (arity := arity) p x b, factC (arity := arity) Var p a} (atomC (arity := arity) Var p b) := by
  intro M hM σ g hg
  rw [denote_atomC] at hg
  have ha := (closedUnder_fact p a M).1 (hM _ (Or.inr rfl))
  have hr := hM _ (Or.inl rfl)
  rw [denote_ruleC] at hr
  have := hr (fun _ => some a) (by
    intro b' hb'
    rw [Finset.mem_singleton] at hb'
    subst hb'
    exact ⟨gnd arity p a, ha, rfl, forall₂_replicate_denotes _ x a rfl _⟩) (gnd arity p b)
    ((GroundAtom.matches_toAtom _).2 rfl)
  exact (GroundAtom.matches_toAtom σ).1 hg ▸ this

end Source

open FunctionFreeHorn

variable {Pred Var Const Atom : Type u} {arity : Pred → ℕ} [DecidableEq Atom]

/-- The translation of a rule with one body atom is a clause whose atoms are, in fixed positions, the translations of the head and
of the body or fixed atoms. -/
theorem rule₁_shape (e : LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity) (Horn.finSyntacticLogic Atom)) :
    ∃ (m : ℕ) (slot : Option (Fin m) → Option (Fin 1) ⊕ Atom),
      ∀ a : Option (Fin 1) → Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom,
        (Horn.denote (e.onSentence (rule₁ a)) : DefiniteClause Atom) =
          ⟨Finset.univ.image fun j => Sum.elim (fun i => (Horn.denote (e.onQuery (a i)) : Atom)) id (slot (some j)),
            Sum.elim (fun i => (Horn.denote (e.onQuery (a i)) : Atom)) id (slot none)⟩ := by
  obtain ⟨m, slot, h⟩ := clause_shape (Atom := Atom)
    (H := fun t => {q : (FunctionFreeHorn.signature Pred Var Const arity).Position
        (FunctionFreeHorn.Constructor.rule 1) //
      e.translation.onSort ((FunctionFreeHorn.signature Pred Var Const arity).argSort
        (FunctionFreeHorn.Constructor.rule 1) q) = t})
    (fun q => by
      have h1 := q.2
      have h2 : e.translation.onSort ((FunctionFreeHorn.signature Pred Var Const arity).argSort
          (FunctionFreeHorn.Constructor.rule 1) q.1) = .atom := e.onSort_query
      rw [h2] at h1
      cases h1)
    e.onSort_sentence (e.translation.template (FunctionFreeHorn.Constructor.rule 1))
  refine ⟨m, fun j => (slot j).elim (fun q => .inl q.1) .inr, fun a => ?_⟩
  have key : ∀ z : {q : Option (Fin 1) // e.translation.onSort ((FunctionFreeHorn.signature Pred Var Const arity).argSort
      (FunctionFreeHorn.Constructor.rule 1) q) = .atom} ⊕ Atom,
      Sum.elim (fun h => (Horn.denote (((e.translation.apply (a h.1)).castSort h.2) :
        Closed (Horn.signature Atom) .atom) : Atom)) id z =
        Sum.elim (fun i => (Horn.denote (e.onQuery (a i)) : Atom)) id (z.elim (fun q => .inl q.1) .inr) := by
    rintro (q | c) <;> rfl
  refine Eq.trans (h fun t i => (e.translation.apply (a i.1)).castSort i.2) ?_
  congr 1
  · exact Finset.image_congr fun j _ => key (slot (some j))
  · exact key (slot none)

/-- Entailment of the source is truth in every interpretation that satisfies the denoted clauses of the translated sentences. -/
theorem entails_iff_holds
    (e : LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity) (Horn.finSyntacticLogic Atom))
    (T : Set (Closed (FunctionFreeHorn.signature Pred Var Const arity) .rule))
    (hT : (FunctionFreeHorn.syntacticLogic Pred Var Const arity).IsTheory T)
    (q : Closed (FunctionFreeHorn.signature Pred Var Const arity) .atom) :
    (∀ I : Set Atom, (∀ φ ∈ T, (Horn.denote (e.onSentence φ) : DefiniteClause Atom).Holds I) →
      (Horn.denote (e.onQuery q) : Atom) ∈ I) ↔
      (FunctionFreeHorn.syntacticLogic Pred Var Const arity).Entails T q := by
  rw [← e.entails_iff T q hT]
  change _ ↔ ∀ I ∈ (Horn.Program.mk (Horn.denote '' (e.translation.applyCast e.onSort_sentence '' T))).models, _
  refine forall_congr' fun I => ?_
  refine imp_congr_left ⟨fun h c hc => ?_, fun h φ hφ => ?_⟩
  · obtain ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩ := hc
    exact h φ hφ
  · exact h _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩


/-- A clause that alone entails an atom has no body and that atom as its head. -/
theorem clause_of_entails {c : DefiniteClause Atom} {k : Atom} (h : ∀ I : Set Atom, c.Holds I → k ∈ I) :
    c = ⟨∅, k⟩ := by
  have hbody : c.body = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact h ∅ (fun hs => absurd (hs hz) (Set.notMem_empty _)) |> Set.notMem_empty _
  have hk : k = c.head := by
    have := h {c.head} (fun _ => rfl)
    exact this
  cases c
  simp_all

/-- The clause that, together with `⟨∅, ka⟩`, entails `kb ≠ ka`, but does not alone, is `ka → kb`. -/
theorem clause_of_entails_with_fact {c : DefiniteClause Atom} {ka kb : Atom} (hne : ka ≠ kb)
    (h : ∀ I : Set Atom, c.Holds I → (DefiniteClause.mk ∅ ka).Holds I → kb ∈ I)
    (h0 : ∃ I : Set Atom, c.Holds I ∧ kb ∉ I) : c = ⟨{ka}, kb⟩ := by
  obtain ⟨I0, hI0, hkb0⟩ := h0
  have hhead : c.head = kb := by
    by_contra hh
    have := h {ka, c.head} (fun _ => Or.inr rfl) (fun _ => Or.inl rfl)
    rcases this with h1 | h1
    · exact hne h1.symm
    · exact hh h1.symm
  have hsub : c.body ⊆ {ka} := by
    intro z hz
    by_contra hz'
    have hz'' : z ∉ ({ka} : Finset Atom) := hz'
    have := h {ka} (fun hs => absurd (hs hz) (by simpa using hz'')) (fun _ => rfl)
    exact hne (Set.mem_singleton_iff.1 this).symm
  have hbody : c.body.Nonempty := by
    by_contra hemp
    have hb : c.body = ∅ := Finset.not_nonempty_iff_eq_empty.1 hemp
    have := hI0 (by simp [hb])
    exact hkb0 (hhead ▸ this)
  have hb : c.body = {ka} := (Finset.subset_singleton_iff.1 hsub).resolve_left hbody.ne_empty
  cases c
  simp only at hb hhead
  rw [hb, hhead]

/-- The translations of the rules `p(b, …, b) :- p(x, …, x)` and `p(a, …, a) :- p(x, …, x)` cannot both be clauses of the same
shape. -/
theorem false_of_localEmbedding
    (e : LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity) (Horn.finSyntacticLogic Atom))
    (p : Pred) (hp : 0 < arity p) (x : Var) {a b : Const} (hab : a ≠ b) : False := by
  let kt : Const → Atom := fun c => Horn.denote (e.onQuery (atomC (arity := arity) Var p c))
  have fact_clause : ∀ c : Const, (Horn.denote (e.onSentence (factC (arity := arity) Var p c)) : DefiniteClause Atom) =
      ⟨∅, kt c⟩ := fun c => by
    refine clause_of_entails fun I hI => ?_
    refine (entails_iff_holds e _ (isTheory_fact p c) _).2 (entails_fact_self p c) I ?_
    rintro _ rfl
    exact hI
  have hkt : ∀ {c d : Const}, c ≠ d → kt c ≠ kt d := fun {c d} hcd hk => by
    refine not_entails_fact_other p hp hcd ((entails_iff_holds e _ (isTheory_fact p c) _).1 fun I hI => ?_)
    have := (entails_iff_holds e _ (isTheory_fact p c) _).2 (entails_fact_self p c) I hI
    show kt d ∈ I
    exact hk ▸ this
  have rule_clause : ∀ {c d : Const}, c ≠ d →
      (Horn.denote (e.onSentence (ruleC (arity := arity) p x d)) : DefiniteClause Atom) = ⟨{kt c}, kt d⟩ := by
    intro c d hcd
    refine clause_of_entails_with_fact (hkt hcd) (fun I h1 h2 => ?_) ?_
    · refine (entails_iff_holds e _ (isTheory_rule_fact p x c d) _).2 (entails_rule_fact p x c d) I ?_
      rintro φ (rfl | rfl)
      · exact h1
      · rw [fact_clause]
        exact h2
    · by_contra hcon
      push Not at hcon
      exact not_entails_rule p x d ((entails_iff_holds e _ (isTheory_rule p x d) _).1 fun I hI =>
        hcon I (hI _ rfl))
  obtain ⟨m, slot, hshape⟩ := rule₁_shape (Atom := Atom) e
  have hb := hshape (fun | none => atomC (arity := arity) Var p b | some _ => atomX p x)
  have ha := hshape (fun | none => atomC (arity := arity) Var p a | some _ => atomX p x)
  change (Horn.denote (e.onSentence (ruleC (arity := arity) p x b)) : DefiniteClause Atom) = _ at hb
  change (Horn.denote (e.onSentence (ruleC (arity := arity) p x a)) : DefiniteClause Atom) = _ at ha
  rw [rule_clause hab] at hb
  rw [rule_clause hab.symm] at ha
  have hmem : kt a ∈ (⟨{kt a}, kt b⟩ : DefiniteClause Atom).body := Finset.mem_singleton_self _
  rw [hb] at hmem
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
  have hmem' : Sum.elim (fun i => (Horn.denote (e.onQuery
      ((fun | none => atomC (arity := arity) Var p a | some _ => atomX p x : Option (Fin 1) → _) i)) : Atom)) id
      (slot (some j)) ∈
      ({kt b} : Finset Atom) := by
    change _ ∈ (⟨{kt b}, kt a⟩ : DefiniteClause Atom).body
    rw [ha]
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  replace hmem' := Finset.mem_singleton.1 hmem'
  generalize slot (some j) = z at hj hmem'
  rcases z with (_ | i) | c
  · exact hkt hab.symm hj
  · exact hkt hab (hj.symm.trans hmem')
  · exact hkt hab (hj.symm.trans hmem')

end Horn.NonLocal

/-- No local embedding goes from function-free Horn programs to finite propositional Horn programs: a rule with variables has one clause as its translation, but stands for all its instances. Needs two constants, a variable and a predicate of positive arity. -/
theorem Horn.isEmpty_localEmbedding_functionFree_fin (Pred Var Const Atom : Type u) (arity : Pred → ℕ)
    [DecidableEq Atom] (hPred : ∃ p, 0 < arity p) (hConst : ∃ a b : Const, a ≠ b) (hVar : Nonempty Var) :
    IsEmpty (LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity) (Horn.finSyntacticLogic Atom)) := by
  obtain ⟨p, hp⟩ := hPred
  obtain ⟨a, b, hab⟩ := hConst
  obtain ⟨x⟩ := hVar
  exact ⟨fun e => NonLocal.false_of_localEmbedding e p hp x hab⟩

end Cslib.Logic
