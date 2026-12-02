/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrderHorn.Basic
public import Cslib.Logics.FunctionFreeHorn.Consequence
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Function-free Horn programs embed in Horn programs with function symbols

A function-free program over predicates `Pred` with arities `arity` and constants `Const` is a Horn program over `language arity Const`, whose only function symbols are the constants. Input facts become rules with an empty body. An atom translates to an atom whose relation symbol carries the arity of its predicate, so the translation of an atom, rule or program takes a proof that it is well-formed.

## Main definitions

- `Atom.toFirstOrderHorn`, `GroundAtom.toFirstOrderHorn`, `Rule.toFirstOrderHorn`, `Program.toFirstOrderHorn` : the translation of syntax.
- `toFirstOrderHorn` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.FunctionFreeHorn

universe u v w

variable {Pred : Type u} {Var : Type v} {Const : Type w} {arity : Pred → ℕ}

/-- A well-formed atom as an atom over `language arity Const`. -/
def Atom.toFirstOrderHorn (arity : Pred → ℕ) (a : Atom Pred Var Const) (h : a.WellFormed arity) :
    FirstOrderHorn.Atom (language arity Const) Var :=
  ⟨a.args.length, ⟨a.pred, h.symm⟩, fun i => a.args[i].toFOTerm arity⟩

/-- A well-formed ground atom as an atom over `language arity Const` with variables in `α`. -/
def GroundAtom.toFirstOrderHorn {α : Type*} (arity : Pred → ℕ) (g : GroundAtom Pred Const)
    (h : g.WellFormed arity) : FirstOrderHorn.Atom (language arity Const) α :=
  ⟨g.args.length, ⟨g.pred, h.symm⟩, fun i => constTerm g.args[i]⟩

/-- A well-formed rule as a rule over `language arity Const`. -/
noncomputable def Rule.toFirstOrderHorn (arity : Pred → ℕ) (r : Rule Pred Var Const)
    (h : r.WellFormed arity) : FirstOrderHorn.Rule (language arity Const) Var :=
  ⟨r.head.toFirstOrderHorn arity h.1,
    r.body.toList.pmap (fun b hb => b.toFirstOrderHorn arity hb)
      fun b hb => h.2 b (Finset.mem_toList.1 hb)⟩

/-- The rules of a well-formed program, and its well-formed input facts as rules with an empty body, as a program over `language arity Const`. -/
def Program.toFirstOrderHorn (arity : Pred → ℕ) (P : Program Pred Var Const)
    (X : Finset (GroundAtom Pred Const)) (hP : P.WellFormed arity)
    (hX : ∀ g ∈ X, g.WellFormed arity) : FirstOrderHorn.Program (language arity Const) Var :=
  ⟨{r' | ∃ r, ∃ hr : r ∈ P.rules, r' = Rule.toFirstOrderHorn arity r (hP r hr)} ∪
    {r' | ∃ g, ∃ hg : g ∈ X, r' = ⟨GroundAtom.toFirstOrderHorn arity g (hX g hg), []⟩}⟩

private theorem wellFormed_subst {a : Atom Pred Var Const} (ha : a.WellFormed arity) (σ : Var → Const) :
    (a.subst σ).WellFormed arity := by
  simpa [GroundAtom.WellFormed, Atom.WellFormed, Atom.subst] using ha

open FirstOrder FirstOrder.Language in
private theorem subst_constTerm {α β : Type*} (c : Const) (σ : α → (language arity Const).Term β) :
    (constTerm (arity := arity) (α := α) c).subst σ = constTerm c := by
  change Term.func (L := language arity Const) (l := 0) c _ =
    Term.func (L := language arity Const) (l := 0) c _
  exact congrArg _ (funext fun i => i.elim0)

open FirstOrder FirstOrder.Language in
private theorem relabel_constTerm {α β : Type*} (c : Const) (f : α → β) :
    (constTerm (arity := arity) (α := α) c).relabel f = constTerm c := by
  change Term.func (L := language arity Const) (l := 0) c _ =
    Term.func (L := language arity Const) (l := 0) c _
  exact congrArg _ (funext fun i => i.elim0)

open FirstOrder FirstOrder.Language in
private theorem constTerm_injective {α : Type*} :
    Function.Injective (constTerm (arity := arity) (Const := Const) (α := α)) := by
  intro a b h
  change Term.func (L := language arity Const) (l := 0) a _ =
    Term.func (L := language arity Const) (l := 0) b _ at h
  injection h

open FirstOrder FirstOrder.Language in
private theorem exists_constTerm_subst (c : Const) (t : (language arity Const).Term Unit) :
    ∃ c', t.subst (fun _ => constTerm (arity := arity) (α := Unit) c) =
      constTerm (arity := arity) (α := Unit) c' := by
  cases t with
  | var x => exact ⟨c, rfl⟩
  | func f ts =>
    rename_i l
    cases l with
    | zero =>
      refine ⟨f, ?_⟩
      change Term.func (L := language arity Const) (l := 0) f _ =
        Term.func (L := language arity Const) (l := 0) f _
      exact congrArg _ (funext fun i => Fin.elim0 i)
    | succ n => exact (f : PEmpty).elim

open FirstOrder FirstOrder.Language in
private theorem term_subst_subst {α β γ : Type*} (t : (language arity Const).Term α)
    (σ : α → (language arity Const).Term β) (τ : β → (language arity Const).Term γ) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t with
  | var x => rfl
  | func f ts ih => exact congrArg _ (funext ih)

private theorem atom_ext {α : Type*} {n m : ℕ} (r : Pred) {hn : arity r = n} {hm : arity r = m}
    (f : Fin n → (language arity Const).Term α) (g : Fin m → (language arity Const).Term α)
    (h : n = m) (hf : ∀ i, f i = g (Fin.cast h i)) :
    (⟨n, ⟨r, hn⟩, f⟩ : FirstOrderHorn.Atom (language arity Const) α) = ⟨m, ⟨r, hm⟩, g⟩ := by
  subst h
  exact congrArg _ (funext hf)

private theorem heq_fin_fun {α : Type*} {n m : ℕ} (h : n = m) {f : Fin n → α} {g : Fin m → α}
    (hfg : HEq f g) (i : Fin n) : f i = g (Fin.cast h i) := by
  subst h
  exact congrFun (eq_of_heq hfg) i

private theorem subtype_val_eq_of_heq {n m : ℕ} (h : n = m) {p q : Pred} {hp : arity p = n}
    {hq : arity q = m}
    (e : HEq (⟨p, hp⟩ : {x // arity x = n}) (⟨q, hq⟩ : {x // arity x = m})) : p = q := by
  subst h
  exact congrArg Subtype.val (eq_of_heq e)

private theorem toFO_injective {α : Type*} {g h : GroundAtom Pred Const} (hg : g.WellFormed arity)
    (hh : h.WellFormed arity)
    (e : (g.toFirstOrderHorn arity hg : FirstOrderHorn.Atom (language arity Const) α) =
      h.toFirstOrderHorn arity hh) : g = h := by
  obtain ⟨p, as⟩ := g
  obtain ⟨q, bs⟩ := h
  obtain ⟨h1, h2, h3⟩ := FirstOrderHorn.Atom.mk.inj e
  have hp : p = q := subtype_val_eq_of_heq h1 h2
  subst hp
  have := heq_fin_fun h1 h3
  have hl : as = bs := List.ext_getElem h1 fun i hi hj => by
    exact constTerm_injective (this ⟨i, hi⟩)
  rw [hl]

open FirstOrder FirstOrder.Language in
private theorem subst_toFirstOrderHorn {β : Type*} (a : Atom Pred Var Const) (ha : a.WellFormed arity)
    (σ : Var → Const) :
    ((a.toFirstOrderHorn arity ha).subst (fun x => constTerm (σ x)) :
        FirstOrderHorn.Atom (language arity Const) β) =
      (a.subst σ).toFirstOrderHorn arity (wellFormed_subst ha σ) := by
  refine atom_ext a.pred _ _
    (by simp [Atom.toFirstOrderHorn, Atom.subst]) fun i => ?_
  have : ((a.args[i]).toFOTerm arity).subst (fun x => constTerm (α := β) (σ x)) =
      constTerm (α := β) (a.args[i].subst σ) := by
    cases h : a.args[i] with
    | var x => rfl
    | const c => exact subst_constTerm c _
  refine this.trans ?_
  simp only [Atom.subst, Fin.getElem_fin, List.getElem_map]
  rfl

private theorem subst_groundAtom {α β : Type*} (g : GroundAtom Pred Const) (hg : g.WellFormed arity)
    (σ : α → (language arity Const).Term β) :
    (g.toFirstOrderHorn arity hg : FirstOrderHorn.Atom (language arity Const) α).subst σ =
      g.toFirstOrderHorn arity hg := by
  refine atom_ext g.pred _ _ rfl fun i => ?_
  exact subst_constTerm _ _

private theorem toHerbrand_toFirstOrderHorn (g : GroundAtom Pred Const) (hg : g.WellFormed arity) :
    FirstOrderHorn.GroundAtom.toHerbrand
      (g.toFirstOrderHorn arity hg : FirstOrderHorn.GroundAtom (language arity Const)) =
      g.toFirstOrderHorn arity hg :=
  atom_ext g.pred _ _ rfl fun _ => relabel_constTerm _ _

open FirstOrder FirstOrder.Language in
private theorem inst_eq_of_args_nil {β : Type*} (a : Atom Pred Var Const) (ha : a.WellFormed arity)
    (g : GroundAtom Pred Const) (hg : g.WellFormed arity) (σ : Var → (language arity Const).Term β)
    (hp : a.pred = g.pred) (han : a.args = []) (hgn : g.args = []) :
    ((a.toFirstOrderHorn arity ha).subst σ : FirstOrderHorn.Atom (language arity Const) β) =
      g.toFirstOrderHorn arity hg := by
  obtain ⟨p, as⟩ := g
  simp only at hp hgn
  subst hp hgn
  refine atom_ext a.pred _ _ (by simp [Atom.toFirstOrderHorn, han]) fun i => ?_
  exact absurd i.2 (by simp [Atom.toFirstOrderHorn, han])

private theorem args_nil_of_matches [IsEmpty Const] {σ : Var → Option Const}
    {a : Atom Pred Var Const} {g : GroundAtom Pred Const} (h : a.Matches σ g) :
    a.args = [] ∧ g.args = [] := by
  have hg : g.args = [] := List.eq_nil_iff_forall_not_mem.2 fun c _ => isEmptyElim c
  refine ⟨?_, hg⟩
  have := h.2
  rw [hg] at this
  exact List.forall₂_nil_right_iff.1 this

/-- Without constants, derivability by matches coincides with first-order derivability. -/
private theorem emptyConst_iff [DecidableEq Var] [DecidableEq Const] [IsEmpty Const]
    (P : Program Pred Var Const) (hS : P.Safe) (hP : P.WellFormed arity)
    (X : Finset (GroundAtom Pred Const)) (hX : ∀ g ∈ X, g.WellFormed arity)
    (g : GroundAtom Pred Const) (hg : g.WellFormed arity) :
    FirstOrderHorn.Program.Derives (Program.toFirstOrderHorn arity P X hP hX)
      (g.toFirstOrderHorn arity hg : FirstOrderHorn.Atom (language arity Const) Unit) ↔
    P.MatchDerives X g := by
  have hnil : ∀ h : GroundAtom Pred Const, h.args = [] := fun h =>
    List.eq_nil_iff_forall_not_mem.2 fun c _ => isEmptyElim c
  let σu : Var → (language arity Const).Term Unit := fun _ => .var ()
  constructor
  · intro h
    suffices ∀ A, FirstOrderHorn.Program.Derives (Program.toFirstOrderHorn arity P X hP hX) A →
        ∃ g', ∃ hg' : g'.WellFormed arity, A = g'.toFirstOrderHorn arity hg' ∧
          P.MatchDerives X g' by
      obtain ⟨g', hg', e, hd⟩ := this _ h
      exact (toFO_injective hg hg' e) ▸ hd
    intro A hA
    induction hA with
    | @rule r hr σ _ ih =>
      rcases hr with ⟨r0, hr0, rfl⟩ | ⟨g0, hg0, rfl⟩
      · have hb : ∀ b (hb : b ∈ r0.body), ∃ g', ∃ hg' : g'.WellFormed arity,
            (b.toFirstOrderHorn arity ((hP r0 hr0).2 b hb)).subst σ = g'.toFirstOrderHorn arity hg' ∧
            P.MatchDerives X g' := fun b hb =>
          ih _ (List.mem_pmap.2 ⟨b, Finset.mem_toList.2 hb, rfl⟩)
        choose prem hprem hprem' using hb
        have hbnil : ∀ b (hb : b ∈ r0.body), b.args = [] := fun b hb' => by
          have := congrArg FirstOrderHorn.Atom.arity (hprem' b hb').1
          simp only [Atom.toFirstOrderHorn, FirstOrderHorn.Atom.subst] at this
          exact List.length_eq_zero_iff.1 (this.trans (congrArg List.length (hnil _)))
        have hhnil : r0.head.args = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun t ht => ?_
          cases t with
          | const c => exact isEmptyElim c
          | var x =>
            obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1
              (hS r0 hr0 (Atom.mem_vars.2 ⟨_, ht, Finset.mem_singleton_self x⟩))
            obtain ⟨t', ht', _⟩ := Atom.mem_vars.1 hxb
            simp [hbnil b hb] at ht'
        have hwf : (⟨r0.head.pred, []⟩ : GroundAtom Pred Const).WellFormed arity := by
          simpa [GroundAtom.WellFormed, Atom.WellFormed, hhnil] using (hP r0 hr0).1
        refine ⟨⟨r0.head.pred, []⟩, hwf, ?_,
          Program.MatchDerives.rule hr0 (fun _ => none) prem
          (fun b hb => ?_) (fun b hb => (hprem' b hb).2) ⟨rfl, by simp [hhnil]⟩⟩
        · exact inst_eq_of_args_nil _ (hP r0 hr0).1 _ _ _ rfl hhnil rfl
        · have := hbnil b hb
          have hl := (hprem' b hb).1
          have hp : b.pred = (prem b hb).pred :=
            subtype_val_eq_of_heq (by simp [this, hnil (prem b hb)])
              (FirstOrderHorn.Atom.mk.inj hl).2.1
          exact ⟨hp, by simp [this, hnil (prem b hb)]⟩
      · exact ⟨g0, hX g0 hg0, subst_groundAtom g0 _ σ, Program.MatchDerives.fact hg0⟩
  · intro h
    suffices ∀ g', P.MatchDerives X g' → ∀ hw : g'.WellFormed arity,
        FirstOrderHorn.Program.Derives (Program.toFirstOrderHorn arity P X hP hX)
          (g'.toFirstOrderHorn arity hw : FirstOrderHorn.Atom (language arity Const) Unit) from
      this g h hg
    intro g' h
    induction h with
    | fact hg =>
      intro hw
      have := FirstOrderHorn.Program.Derives.rule
        (P := Program.toFirstOrderHorn arity P X hP hX)
        (r := ⟨_, []⟩) (Or.inr ⟨_, hg, rfl⟩) σu (by simp)
      rw [← subst_groundAtom (β := Unit) _ hw σu]
      exact this
    | @rule r g hr σ prem hm _ hh ih =>
      intro hw
      have := FirstOrderHorn.Program.Derives.rule
        (P := Program.toFirstOrderHorn arity P X hP hX)
        (r := r.toFirstOrderHorn arity (hP r hr)) (Or.inl ⟨r, hr, rfl⟩) σu
        (by
          intro b hb
          obtain ⟨b0, hb0, rfl⟩ := List.mem_pmap.1 hb
          have hb0' := Finset.mem_toList.1 hb0
          obtain ⟨hn, hgn⟩ := args_nil_of_matches (hm b0 hb0')
          have hwp : (prem b0 hb0').WellFormed arity := by
            simpa [GroundAtom.WellFormed, Atom.WellFormed, hn, hgn, ← (hm b0 hb0').1] using
              (hP r hr).2 b0 hb0'
          rw [inst_eq_of_args_nil b0 _ (prem b0 hb0') hwp σu (hm b0 hb0').1 hn hgn]
          exact ih b0 hb0' hwp)
      obtain ⟨hn, hgn⟩ := args_nil_of_matches hh
      rw [Rule.toFirstOrderHorn, inst_eq_of_args_nil _ _ g hw σu hh.1 hn hgn] at this
      exact this

/-- Function-free Horn logic embeds in Horn programs over `language arity Const`. -/
noncomputable def toFirstOrderHorn (arity : Pred → ℕ) (Var : Type v) (Const : Type w)
    [DecidableEq Var] [DecidableEq Const] :
    (entailmentSystem arity Var Const).ConservativeTranslation
      (FirstOrderHorn.entailmentSystem (language arity Const) Var) where
  onTheory T := Program.toFirstOrderHorn arity T.program T.facts T.wellFormed T.factsWellFormed
  onQuery g := GroundAtom.toFirstOrderHorn arity g.1 g.2
  entails_iff T g := by
    rcases isEmpty_or_nonempty Const with hC | hC
    · refine (FirstOrderHorn.entails_iff_derives _ _).trans
        (Iff.trans ?_ (entails_iff_matchDerives T g).symm)
      erw [toHerbrand_toFirstOrderHorn g.1 g.2]
      exact emptyConst_iff T.program T.safe T.wellFormed T.facts T.factsWellFormed g.1 g.2
    refine (FirstOrderHorn.entails_iff_derives _ _).trans
      (Iff.trans ?_ (entails_iff_derives T g).symm)
    erw [toHerbrand_toFirstOrderHorn g.1 g.2]
    obtain ⟨c⟩ := (inferInstance : Nonempty Const)
    constructor
    · intro h
      suffices ∀ A, FirstOrderHorn.Program.Derives
          (Program.toFirstOrderHorn arity T.program T.facts T.wellFormed T.factsWellFormed) A →
          ∃ g', ∃ hg' : g'.WellFormed arity,
            A.subst (fun _ : Unit => constTerm (arity := arity) c) = g'.toFirstOrderHorn arity hg' ∧
            T.program.Derives T.facts g' by
        obtain ⟨g', hg', e, hd⟩ := this _ h
        have : g.1 = g' := toFO_injective g.2 hg' ((subst_groundAtom (α := Unit) (β := Unit) g.1 g.2
          (fun _ : Unit => constTerm (arity := arity) c)).symm.trans e)
        exact this ▸ hd
      intro A hA
      induction hA with
      | @rule r hr σ _ ih =>
        rcases hr with ⟨r0, hr0, rfl⟩ | ⟨g0, hg0, rfl⟩
        · choose σ0 hσ0 using fun x => exists_constTerm_subst (arity := arity) c (σ x)
          have key : ∀ (a : Atom Pred Var Const) (ha : a.WellFormed arity),
              (((a.toFirstOrderHorn arity ha).subst σ).subst
                  (fun _ : Unit => constTerm (arity := arity) c) :
                FirstOrderHorn.Atom (language arity Const) Unit) =
                (a.subst σ0).toFirstOrderHorn arity (wellFormed_subst ha σ0) := by
            intro a ha
            rw [← subst_toFirstOrderHorn (β := Unit) a ha σ0]
            refine atom_ext a.pred _ _ rfl fun i => ?_
            exact (term_subst_subst _ _ _).trans (by simp only [hσ0]; rfl)
          refine ⟨r0.head.subst σ0, wellFormed_subst (T.wellFormed r0 hr0).1 σ0,
            key r0.head (T.wellFormed r0 hr0).1, Program.Derives.rule hr0 σ0 fun b hb => ?_⟩
          obtain ⟨g', hg', e, hd⟩ := ih (b.toFirstOrderHorn arity ((T.wellFormed r0 hr0).2 b hb))
            (List.mem_pmap.2 ⟨b, Finset.mem_toList.2 hb, rfl⟩)
          have : b.subst σ0 = g' :=
            toFO_injective (wellFormed_subst ((T.wellFormed r0 hr0).2 b hb) σ0) hg'
              ((key b ((T.wellFormed r0 hr0).2 b hb)).symm.trans e)
          exact this ▸ hd
        · refine ⟨g0, T.factsWellFormed g0 hg0, ?_, Program.Derives.fact hg0⟩
          exact (congrArg (FirstOrderHorn.Atom.subst (fun _ : Unit => constTerm (arity := arity) c))
            (subst_groundAtom (β := Unit) g0 (T.factsWellFormed g0 hg0) σ)).trans
            (subst_groundAtom g0 _ _)
    · intro h
      suffices ∀ g', T.program.Derives T.facts g' → ∀ hw : g'.WellFormed arity,
          FirstOrderHorn.Program.Derives
            (Program.toFirstOrderHorn arity T.program T.facts T.wellFormed T.factsWellFormed)
            (g'.toFirstOrderHorn arity hw : FirstOrderHorn.Atom (language arity Const) Unit) from
        this g.1 h g.2
      intro g' h
      induction h with
      | fact hg =>
        intro hw
        have := FirstOrderHorn.Program.Derives.rule
          (P := Program.toFirstOrderHorn arity T.program T.facts T.wellFormed T.factsWellFormed)
          (r := ⟨_, []⟩) (Or.inr ⟨_, hg, rfl⟩) (fun _ => constTerm c) (by simp)
        rw [← subst_groundAtom (β := Unit) _ hw (fun _ : Var => constTerm (arity := arity) c)]
        exact this
      | @rule r hr σ _ ih =>
        intro hw
        have := FirstOrderHorn.Program.Derives.rule
          (P := Program.toFirstOrderHorn arity T.program T.facts T.wellFormed T.factsWellFormed)
          (r := r.toFirstOrderHorn arity (T.wellFormed r hr)) (Or.inl ⟨r, hr, rfl⟩)
          (fun x => constTerm (σ x))
          (by
            intro b hb
            obtain ⟨b0, hb0, rfl⟩ := List.mem_pmap.1 hb
            rw [subst_toFirstOrderHorn]
            exact ih b0 (Finset.mem_toList.1 hb0) _)
        rw [Rule.toFirstOrderHorn, subst_toFirstOrderHorn] at this
        exact this

end Cslib.Logic.FunctionFreeHorn
