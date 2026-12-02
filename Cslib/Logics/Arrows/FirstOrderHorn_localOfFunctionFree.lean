/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # FirstOrderHorn.localOfFunctionFree

Each constructor of function-free Horn programs is the constructor of the same name in Horn programs over `FunctionFreeHorn.language`, where a constant is a function symbol applied to no terms. Source theories consist of safe rules, so under the target semantics, in which the variables of a query are fresh constants, a query with a variable is entailed in neither logic, and a query without variables is entailed in one exactly when it is in the other.
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace FirstOrderHorn.OfFunctionFree
open FunctionFreeHorn

variable {Pred Var Const : Type u} {arity : Pred → ℕ}

/-- Terms of the target language read back as constants. -/
def readConst : {γ : Type u} → (language arity Const).Term γ → Option Const
  | _, .var _ => none
  | _, .func (l := 0) c _ => some c
  | _, .func (l := _ + 1) f _ => nomatch f

theorem readConst_constTerm {γ : Type u} (c : Const) :
    readConst (arity := arity) (constTerm (arity := arity) (α := γ) c) = some c := rfl

theorem constTerm_eq_of_readConst {γ : Type u} (t : (language arity Const).Term γ) (c : Const)
    (h : readConst t = some c) : t = constTerm c :=
  match t, h with
  | .var _, h => nomatch h
  | .func (l := 0) f ts, h => by
    have e : f = c := Option.some.inj h
    rw [← e]
    change Term.func f ts = Term.func f _
    congr 1
    funext i
    exact i.elim0
  | .func (l := _ + 1) f _, _ => nomatch f

theorem constTerm_injective {γ : Type u} {c d : Const}
    (h : constTerm (arity := arity) (α := γ) c = constTerm d) : c = d := by
  have := congrArg readConst h
  rw [readConst_constTerm, readConst_constTerm] at this
  exact Option.some.inj this

/-- The target atom `b` is the translation of the source atom `a`: the same predicate and the same arguments, with each constant a function symbol applied to no terms. -/
def AtomCorr (arity : Pred → ℕ) (a : FunctionFreeHorn.Atom Pred Var Const)
    (b : Atom (language arity Const) Var) : Prop :=
  a.pred = b.rel.1 ∧ a.args.length = b.arity ∧
    ∀ i : Fin b.arity, ∃ t, a.args[i.1]? = some t ∧ b.args i = t.toFOTerm arity

/-- The target rule `r'` is the translation of the source rule `r`. -/
def RuleCorr (arity : Pred → ℕ) (r : FunctionFreeHorn.Rule Pred Var Const)
    (r' : FirstOrderHorn.Rule (language arity Const) Var) : Prop :=
  AtomCorr arity r.head r'.head ∧ (∀ b ∈ r.body, ∃ b' ∈ r'.body, AtomCorr arity b b') ∧
    ∀ b' ∈ r'.body, ∃ b ∈ r.body, AtomCorr arity b b'

/-- The target atom `b` is the translation of the source atom `a` with its variables replaced by constants, read as the ground atom `g`. -/
def GroundAtomCorr (g : FunctionFreeHorn.GroundAtom Pred Const) {γ : Type u} (b : Atom (language arity Const) γ) : Prop :=
  g.pred = b.rel.1 ∧ g.args.length = b.arity ∧
    ∀ i : Fin b.arity, ∃ c, g.args[i.1]? = some c ∧ b.args i = constTerm c

/-- Every argument of the target atom is a constant. -/
def Closed' {γ : Type u} (b : Atom (language arity Const) γ) : Prop :=
  ∀ i, ∃ c, b.args i = constTerm (arity := arity) c


variable (Pred Var Const arity) in
/-- Source syntax. -/
abbrev SourceSignature := FunctionFreeHorn.signature Pred Var Const arity

variable (Pred Var Const arity) in
/-- Target syntax. -/
abbrev TargetSignature := FirstOrderHorn.signature (language arity Const) Var

variable (Pred Var Const arity) in
/-- Each constructor of function-free Horn programs is the constructor of the same name. -/
def translation : Translation (SourceSignature Pred Var Const arity) (TargetSignature Pred Var Const arity) where
  onSort
    | .term => .term
    | .atom => .atom
    | .rule => .rule
  template
    | .var x => Phrase.con (S := TargetSignature Pred Var Const arity) (FirstOrderHorn.Constructor.var x)
        fun p => p.elim
    | .const k => Phrase.con (S := TargetSignature Pred Var Const arity)
        (FirstOrderHorn.Constructor.func (n := 0) k) fun p => (p : Fin 0).elim0
    | .atom p => Phrase.con (S := TargetSignature Pred Var Const arity)
        (FirstOrderHorn.Constructor.rel (n := arity p) ⟨p, rfl⟩) fun i => .hole ⟨i, rfl⟩
    | .rule n => Phrase.con (S := TargetSignature Pred Var Const arity)
        (FirstOrderHorn.Constructor.rule n) fun i => .hole ⟨i, rfl⟩

/-- The denotation of the translation of a phrase corresponds to the denotation of the phrase. -/
def DenotationCorr : (s : FunctionFreeHorn.PhraseSort) → FunctionFreeHorn.Denotation Pred Var Const s →
    FirstOrderHorn.Denotation (language arity Const) Var ((translation Pred Var Const arity).onSort s) → Prop
  | .term, d, d' => d' = d.toFOTerm arity
  | .atom, d, d' => AtomCorr arity d d'
  | .rule, d, d' => RuleCorr arity d d'

theorem denote_apply {s : FunctionFreeHorn.PhraseSort} (φ : Closed (SourceSignature Pred Var Const arity) s) :
    DenotationCorr (arity := arity) s (FunctionFreeHorn.denote φ)
      (FirstOrderHorn.denote ((translation Pred Var Const arity).apply φ)) := by
  classical
  refine Closed.induction (motive := fun s φ => DenotationCorr (arity := arity) s (FunctionFreeHorn.denote φ)
      (FirstOrderHorn.denote ((translation Pred Var Const arity).apply φ))) ?_ φ
  intro c args ih
  cases c with
  | var x => rfl
  | const k =>
    change Term.func _ _ = Term.func _ _
    congr 1
    funext i
    exact i.elim0
  | atom p =>
    change AtomCorr arity (⟨p, List.ofFn fun i => FunctionFreeHorn.denote (args i)⟩ :
        FunctionFreeHorn.Atom Pred Var Const)
      (⟨arity p, ⟨p, rfl⟩, fun i => FirstOrderHorn.denote (L := language arity Const) (Var := Var) (s := .term)
        ((translation Pred Var Const arity).apply (args i))⟩ : FirstOrderHorn.Atom (language arity Const) Var)
    refine ⟨rfl, List.length_ofFn, fun (i : Fin (arity p)) => ⟨FunctionFreeHorn.denote (args i), ?_, ih i⟩⟩
    exact List.getElem?_ofFn.trans (by simp)
  | rule n =>
    change RuleCorr arity (⟨FunctionFreeHorn.denote (args none),
        Finset.univ.image fun j => FunctionFreeHorn.denote (args (some j))⟩ : FunctionFreeHorn.Rule Pred Var Const)
      (⟨FirstOrderHorn.denote (L := language arity Const) (Var := Var) (s := .atom)
        ((translation Pred Var Const arity).apply (args none)),
        List.ofFn fun i => FirstOrderHorn.denote (L := language arity Const) (Var := Var) (s := .atom)
          ((translation Pred Var Const arity).apply (args (some i)))⟩ :
        FirstOrderHorn.Rule (language arity Const) Var)
    refine ⟨ih none, fun b hb => ?_, fun b' hb' => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, ih (some j)⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb'
      exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ih (some j)⟩


theorem subst_constTerm {α β : Type u} (c : Const) (σ : α → (language arity Const).Term β) :
    (constTerm (arity := arity) (α := α) c).subst σ = constTerm c := by
  change Term.func (L := language arity Const) (l := 0) c _ = Term.func (L := language arity Const) (l := 0) c _
  congr 1
  funext i
  exact i.elim0

theorem atom_ext {γ : Type u} {a b : Atom (language arity Const) γ} (hp : a.rel.1 = b.rel.1)
    (hn : a.arity = b.arity) (ha : ∀ i : Fin a.arity, a.args i = b.args (Fin.cast hn i)) : a = b := by
  obtain ⟨n, ⟨p, hpn⟩, as⟩ := a
  obtain ⟨m, ⟨q, hqm⟩, bs⟩ := b
  dsimp only at hp hn ha
  subst hn
  subst hp
  congr
  funext i
  exact ha i

theorem forall₂_getElem? {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : ℕ} {a : α} (ha : l₁[i]? = some a) : ∃ b, l₂[i]? = some b ∧ R a b := by
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  exact ⟨l₂[i]'(hlen ▸ hi), List.getElem?_eq_getElem _, hget i hi _⟩

theorem forall₂_of_getElem? {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length)
    (H : ∀ (i : ℕ) (a : α) (b : β), l₁[i]? = some a → l₂[i]? = some b → R a b) : List.Forall₂ R l₁ l₂ :=
  List.forall₂_iff_get.2 ⟨hlen, fun i h₁ h₂ =>
    H i _ _ (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem h₂)⟩

theorem groundAtomCorr_of_matches {a : FunctionFreeHorn.Atom Pred Var Const}
    {b : Atom (language arity Const) Var} (hab : AtomCorr arity a b) {σ : Var → Option Const}
    {γ : Type u} {σ' : Var → (language arity Const).Term γ}
    (hσ : ∀ x c, σ x = some c → σ' x = constTerm c) {g : FunctionFreeHorn.GroundAtom Pred Const}
    (h : a.Matches σ g) : GroundAtomCorr g (b.subst σ') := by
  obtain ⟨hp, hl, ha⟩ := hab
  obtain ⟨hpm, hF⟩ := h
  refine ⟨hpm.symm.trans hp, hF.length_eq.symm.trans hl, fun i => ?_⟩
  obtain ⟨t, ht, hbt⟩ := ha i
  obtain ⟨c, hc, hden⟩ := forall₂_getElem? hF ht
  refine ⟨c, hc, ?_⟩
  change (b.args i).subst σ' = constTerm c
  rw [hbt]
  cases t with
  | var x => exact hσ x c hden
  | const k =>
    change k = c at hden
    subst hden
    exact subst_constTerm _ _

theorem matches_of_groundAtomCorr {a : FunctionFreeHorn.Atom Pred Var Const}
    {b : Atom (language arity Const) Var} (hab : AtomCorr arity a b) {γ : Type u}
    {σ : Var → (language arity Const).Term γ} {σ₀ : Var → Option Const}
    (hσ : ∀ x c, readConst (σ x) = some c → σ₀ x = some c) {g : FunctionFreeHorn.GroundAtom Pred Const}
    (h : GroundAtomCorr g (b.subst σ)) : a.Matches σ₀ g := by
  obtain ⟨hp, hl, ha⟩ := hab
  obtain ⟨hpg, hlg, hg⟩ := h
  refine ⟨(hpg.trans hp.symm).symm, forall₂_of_getElem? (hl.trans hlg.symm) fun i t c ht hc => ?_⟩
  have hi : i < b.arity := by
    have := (List.getElem?_eq_some_iff.1 ht).1
    omega
  obtain ⟨t', ht', hbt⟩ := ha ⟨i, hi⟩
  obtain ⟨c', hc', hsub⟩ := hg ⟨i, hi⟩
  have e1 : t' = t := Option.some.inj (ht'.symm.trans ht)
  have e2 : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst e1 e2
  change (b.args ⟨i, hi⟩).subst σ = constTerm c' at hsub
  rw [hbt] at hsub
  cases t' with
  | var x => exact hσ x c' (congrArg readConst hsub)
  | const k =>
    change k = c'
    rw [show (Term.toFOTerm arity (FunctionFreeHorn.Term.const k) : (language arity Const).Term Var) =
      constTerm k from rfl, subst_constTerm] at hsub
    exact constTerm_injective hsub

theorem groundAtomCorr_unique {γ : Type u} {g : FunctionFreeHorn.GroundAtom Pred Const} {b b' : Atom (language arity Const) γ}
    (h : GroundAtomCorr g b) (h' : GroundAtomCorr g b') : b = b' := by
  obtain ⟨hp, hl, ha⟩ := h
  obtain ⟨hp', hl', ha'⟩ := h'
  refine atom_ext (hp.symm.trans hp') (hl.symm.trans hl') fun i => ?_
  obtain ⟨c, hc, e⟩ := ha i
  obtain ⟨c', hc', e'⟩ := ha' (Fin.cast (hl.symm.trans hl') i)
  have : c = c' := Option.some.inj (hc.symm.trans hc')
  rw [e, e', this]

theorem exists_groundAtomCorr {γ : Type u} {b : Atom (language arity Const) γ} (h : Closed' b) :
    ∃ g : FunctionFreeHorn.GroundAtom Pred Const, GroundAtomCorr g b := by
  choose c hc using h
  refine ⟨⟨b.rel.1, List.ofFn c⟩, rfl, List.length_ofFn, fun i => ⟨c i, ?_, hc i⟩⟩
  exact List.getElem?_ofFn.trans (by simp)

theorem closed'_of_groundAtomCorr {γ : Type u} {g : FunctionFreeHorn.GroundAtom Pred Const} {b : Atom (language arity Const) γ}
    (h : GroundAtomCorr g b) : Closed' b := fun i => by
  obtain ⟨c, -, hc⟩ := h.2.2 i
  exact ⟨c, hc⟩


open scoped Classical in
theorem closed'_head {γ : Type u} {r : FunctionFreeHorn.Rule Pred Var Const}
    {r' : FirstOrderHorn.Rule (language arity Const) Var} (hs : r.Safe) (hr : RuleCorr arity r r')
    (σ : Var → (language arity Const).Term γ) (hb : ∀ b' ∈ r'.body, Closed' (b'.subst σ)) :
    Closed' (r'.head.subst σ) := fun i => by
  obtain ⟨-, -, ha⟩ := hr.1
  obtain ⟨t, ht, hbt⟩ := ha i
  change ∃ c, (r'.head.args i).subst σ = constTerm c
  rw [hbt]
  cases t with
  | const k => exact ⟨k, subst_constTerm _ _⟩
  | var x =>
    have hmem : FunctionFreeHorn.Term.var x ∈ r.head.args := List.mem_of_getElem? ht
    have hx : x ∈ r.head.vars := Atom.mem_vars.2 ⟨_, hmem, by simp [FunctionFreeHorn.Term.vars]⟩
    obtain ⟨b, hb1, hxb⟩ := Finset.mem_biUnion.1 (hs hx)
    obtain ⟨t', ht', hx'⟩ := Atom.mem_vars.1 hxb
    have ht'v : t' = FunctionFreeHorn.Term.var x := by
      cases t' with
      | var y => simpa [FunctionFreeHorn.Term.vars, eq_comm] using hx'
      | const k => simp [FunctionFreeHorn.Term.vars] at hx'
    subst ht'v
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht'
    obtain ⟨b', hb', -, hl2, ha2⟩ := hr.2.1 b hb1
    have hj' : j < b'.arity := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      omega
    obtain ⟨t2, ht2, hbt2⟩ := ha2 ⟨j, hj'⟩
    have e : t2 = FunctionFreeHorn.Term.var x := Option.some.inj (ht2.symm.trans hj)
    subst e
    obtain ⟨c, hc⟩ := hb b' hb' ⟨j, hj'⟩
    change (b'.args ⟨j, hj'⟩).subst σ = constTerm c at hc
    rw [hbt2] at hc
    exact ⟨c, hc⟩

open scoped Classical in
theorem exists_groundAtomCorr_derives {R : Set (FirstOrderHorn.Rule (language arity Const) Var)}
    {M : Set (FunctionFreeHorn.GroundAtom Pred Const)}
    (hR : ∀ r' ∈ R, ∃ r : FunctionFreeHorn.Rule Pred Var Const,
      ClosedUnder M r ∧ r.Safe ∧ RuleCorr arity r r')
    {a : Atom (language arity Const) (Var ⊕ Unit)} (h : FirstOrderHorn.ExtendedDerives R a) :
    ∃ g ∈ M, GroundAtomCorr g a := by
  induction h with
  | @rule r' hr' σ _ ih =>
    obtain ⟨r, hcl, hsafe, hrc⟩ := hR r' hr'
    have hground : ∀ b' ∈ r'.body, Closed' (b'.subst σ) := fun b' hb' => by
      obtain ⟨g, -, hg⟩ := ih b' hb'
      exact closed'_of_groundAtomCorr hg
    obtain ⟨g, hg⟩ := exists_groundAtomCorr (closed'_head hsafe hrc σ hground)
    refine ⟨g, hcl (fun x => readConst (σ x)) (fun b hb => ?_) g
      (matches_of_groundAtomCorr hrc.1 (fun _ _ h => h) hg), hg⟩
    obtain ⟨b', hb', hbb'⟩ := hrc.2.1 b hb
    obtain ⟨g', hg'M, hg'⟩ := ih b' hb'
    exact ⟨g', hg'M, matches_of_groundAtomCorr hbb' (fun _ _ h => h) hg'⟩

theorem closedUnder_derivable {R : Set (FirstOrderHorn.Rule (language arity Const) Var)}
    {r : FunctionFreeHorn.Rule Pred Var Const} {r' : FirstOrderHorn.Rule (language arity Const) Var}
    (hr' : r' ∈ R) (hrc : RuleCorr arity r r') :
    ClosedUnder {g | ∃ b, GroundAtomCorr g b ∧ FirstOrderHorn.ExtendedDerives R b} r := by
  intro σ hbody g hg
  let σ' : Var → (language arity Const).Term (Var ⊕ Unit) := fun x => match σ x with
    | some c => constTerm c
    | none => .var (.inr ())
  have hσ : ∀ x c, σ x = some c → σ' x = constTerm c := fun x c h => by simp [σ', h]
  refine ⟨_, groundAtomCorr_of_matches hrc.1 hσ hg, FirstOrderHorn.ExtendedDerives.rule hr' σ' fun b' hb' => ?_⟩
  obtain ⟨b, hb, hbb'⟩ := hrc.2.2 b' hb'
  obtain ⟨g', ⟨b₀, hb₀, hd₀⟩, hm⟩ := hbody b hb
  rw [groundAtomCorr_unique hb₀ (groundAtomCorr_of_matches hbb' hσ hm)] at hd₀
  exact hd₀

end FirstOrderHorn.OfFunctionFree

open FirstOrderHorn.OfFunctionFree in
/-- A constant becomes a function symbol applied to no terms. -/
noncomputable def FirstOrderHorn.localOfFunctionFree (Pred Var Const : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (FunctionFreeHorn.syntacticLogic Pred Var Const arity)
      (FirstOrderHorn.syntacticLogic (FunctionFreeHorn.language arity Const) Var) where
  translation := translation Pred Var Const arity
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q hT := by
    classical
    refine (FirstOrderHorn.entails_iff_extendedDerives _ _).trans ?_
    have hq : AtomCorr arity (FunctionFreeHorn.denote q : FunctionFreeHorn.Atom Pred Var Const)
        (FirstOrderHorn.denote (L := FunctionFreeHorn.language arity Const) (Var := Var) (s := .atom)
          ((translation Pred Var Const arity).apply q)) := denote_apply q
    have hmem : ∀ r' : FirstOrderHorn.Rule (FunctionFreeHorn.language arity Const) Var,
        r' ∈ FirstOrderHorn.denote '' ((translation Pred Var Const arity).applyCast rfl '' T) ↔
          ∃ φ ∈ T, r' = FirstOrderHorn.denote ((translation Pred Var Const arity).apply φ) := by
      intro r'
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨φ, hφ, rfl⟩
      · rintro ⟨φ, hφ, rfl⟩
        exact ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    constructor
    · intro hD M hM σ
      obtain ⟨g, hgM, hg⟩ := exists_groundAtomCorr_derives (M := M) (fun r' hr' => by
        obtain ⟨φ, hφ, rfl⟩ := (hmem r').1 hr'
        exact ⟨_, hM φ hφ, hT.2 φ hφ, denote_apply φ⟩) hD
      exact ⟨g, hgM, matches_of_groundAtomCorr hq (fun x c h => by cases h) hg⟩
    · intro hE
      have hcl : ∀ φ ∈ T, FunctionFreeHorn.ClosedUnder {g | ∃ b, GroundAtomCorr g b ∧ FirstOrderHorn.ExtendedDerives
          (FirstOrderHorn.denote '' ((translation Pred Var Const arity).applyCast rfl '' T)) b}
          (FunctionFreeHorn.denote φ : FunctionFreeHorn.Rule Pred Var Const) := fun φ hφ =>
        closedUnder_derivable ((hmem _).2 ⟨φ, hφ, rfl⟩) (denote_apply φ)
      obtain ⟨g, ⟨b₀, hb₀, hd₀⟩, hm⟩ := hE _ hcl (fun _ => none)
      rw [groundAtomCorr_unique hb₀ (groundAtomCorr_of_matches hq (fun x c h => by cases h) hm)] at hd₀
      exact hd₀


end Cslib.Logic
