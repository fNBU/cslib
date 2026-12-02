/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.ConstrainedHorn.Basic
public import Cslib.Logics.FirstOrder.Modulo
public import Cslib.Logics.FunctionFreeHorn.FirstOrder

/-! # Constrained Horn clauses embed in first-order logic modulo the background structure

Queries name elements of `D`, so the background language is `L[[D]]` (`L` with a constant for each element of `D`) and the background class is the `L[[D]]`-structures isomorphic to `D` with its self-constants (`withConstantsSelfStructure`). The free language has, for each arity `n`, the predicates of arity `n` as relation symbols. A clause is translated along `L.lhomWithConstants D` and becomes the universal closure of `constraint ⊓ body₁ ⊓ … ⊓ bodyₙ ⟹ head`, where a constraint head is the background formula itself; a closed atom becomes an atomic sentence. An atom whose argument count differs from the arity of its predicate translates to `⊥`; the theories and queries of the entailment system are well-formed.

## Main definitions

- `predicateLanguage` : the language of the uninterpreted predicates, by arity.
- `Atom.toFormula`, `Head.toFormula`, `Clause.toSentence` : the translation.
- `toModulo` : the embedding, a conservative translation into first-order logic modulo the structures isomorphic to `D`.
-/

@[expose] public section

namespace Cslib.Logic.ConstrainedHorn

open FirstOrder FirstOrder.Language

universe u v w x u' v'

/-- The language with no function symbols and, for each `n`, the predicates of arity `n` as relation symbols. -/
def predicateLanguage {Pred : Type w} (arity : Pred → ℕ) : Language.{0, w} where
  Functions _ := PEmpty
  Relations n := {p // arity p = n}

variable {L : Language.{u, v}} {Pred : Type w} {Var : Type x} {arity : Pred → ℕ}

/-- An atom as a formula of `L.sum (predicateLanguage arity)`; `⊥` if it is not well-formed. -/
def Atom.toFormula (arity : Pred → ℕ) (a : Atom L Pred Var) :
    (L.sum (predicateLanguage arity)).Formula Var :=
  if h : a.args.length = arity a.pred then
    Relations.formula (L := L.sum (predicateLanguage arity)) (n := a.args.length)
      (Sum.inr ⟨a.pred, h.symm⟩ : (L.sum (predicateLanguage arity)).Relations a.args.length)
      fun i => LHom.sumInl.onTerm a.args[i]
  else ⊥

/-- A clause head as a formula: an atom, or the background formula. -/
def Head.toFormula (arity : Pred → ℕ) : Head L Pred Var → (L.sum (predicateLanguage arity)).Formula Var
  | .atom a => a.toFormula arity
  | .constraint φ => LHom.sumInl.onFormula φ

/-- A clause as the universal closure of `constraint ⊓ body → head`. -/
noncomputable def Clause.toSentence [DecidableEq Var] (arity : Pred → ℕ) (c : Clause L Pred Var) :
    (L.sum (predicateLanguage arity)).Sentence :=
  FunctionFreeHorn.forallClosure
    (((c.body.map (Atom.toFormula arity)).foldr (· ⊓ ·) (LHom.sumInl.onFormula c.constraint)).imp
      (c.head.toFormula arity))

section Semantics

variable {M : Type*} [L.Structure M] [(predicateLanguage arity).Structure M]

private theorem Atom.realize_toFormula (a : Atom L Pred Var) (ha : a.WellFormed arity) (v : Var → M) :
    (a.toFormula arity).Realize v ↔
      Structure.RelMap (L := L.sum (predicateLanguage arity)) (n := a.args.length)
        (Sum.inr ⟨a.pred, ha.symm⟩) (fun i => (a.args[i]).realize v) := by
  have h : a.args.length = arity a.pred := ha
  unfold Atom.toFormula
  simp only [h, ↓reduceDIte]
  refine (Formula.realize_rel (L := L.sum (predicateLanguage arity))
    (R := (Sum.inr ⟨a.pred, h.symm⟩ : (L.sum (predicateLanguage arity)).Relations a.args.length))).trans ?_
  simp [LHom.realize_onTerm]

private theorem realize_body_foldr (φ : L.Formula Var) (bs : List (Atom L Pred Var))
    (v : Var → M) :
    ((bs.map (Atom.toFormula arity)).foldr (· ⊓ ·) (LHom.sumInl.onFormula φ)).Realize v ↔
      φ.Realize v ∧ ∀ b ∈ bs, (b.toFormula arity).Realize v := by
  induction bs with
  | nil => simp [LHom.realize_onFormula]
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, Formula.realize_inf, ih, List.mem_cons,
      forall_eq_or_imp]
    tauto

private theorem relMap_congr {n m : ℕ} (p : {p // arity p = n}) (q : {p // arity p = m}) (hp : p.1 = q.1)
    (h : n = m) {xs : Fin n → M} {ys : Fin m → M} (hxs : ∀ i, xs i = ys (Fin.cast h i)) :
    Structure.RelMap (L := L.sum (predicateLanguage arity)) (n := n) (Sum.inr p) xs ↔
      Structure.RelMap (L := L.sum (predicateLanguage arity)) (n := m) (Sum.inr q) ys := by
  subst h
  obtain ⟨p, _⟩ := p
  obtain ⟨q, _⟩ := q
  cases hp
  rw [show xs = ys from funext hxs]

end Semantics

/-- The structure on `D` for the predicates whose relations are the tuples in `I`. -/
@[instance_reducible]
private def interpretationStructure {D : Type*} (arity : Pred → ℕ) (I : Set (Pred × List D)) :
    (predicateLanguage arity).Structure D where
  funMap := fun {_} f => PEmpty.elim f
  RelMap := fun {_} p xs => (p.1, List.ofFn xs) ∈ I

private theorem realize_toFormula_interpretation {D : Type*} [L.Structure D] (I : Set (Pred × List D))
    {V : Type*} (a : Atom L Pred V) (ha : a.WellFormed arity) (v : V → D) :
    letI := interpretationStructure arity I
    (a.toFormula arity).Realize v ↔ a.eval v ∈ I := by
  let _ := interpretationStructure arity I
  rw [Atom.realize_toFormula a ha]
  change (a.pred, List.ofFn fun i : Fin a.args.length => a.args[i].realize v) ∈ I ↔ _
  rw [show (List.ofFn fun i : Fin a.args.length => a.args[i].realize v) =
    a.args.map fun t => t.realize v from List.ext_getElem (by simp) fun _ _ _ => by simp]
  rfl

private theorem realize_toFormula_iff_mem {D M : Type*} [L.Structure D] [L.Structure M]
    [(predicateLanguage arity).Structure M] (e : M ≃[L] D) {V : Type*} (a : Atom L Pred V)
    (ha : a.WellFormed arity) (v : V → M) :
    (a.toFormula arity).Realize v ↔ a.eval (e ∘ v) ∈
      {f : Pred × List D | ∃ h : f.2.length = arity f.1,
        Structure.RelMap (L := L.sum (predicateLanguage arity))
          (n := f.2.length) (Sum.inr ⟨f.1, h.symm⟩) fun i => e.symm f.2[i]} := by
  rw [Atom.realize_toFormula a ha]
  have hl : (a.eval (e ∘ v)).2.length = arity a.pred := by simpa [Atom.eval, Atom.WellFormed] using ha
  refine Iff.trans ?_ (exists_prop_of_true hl).symm
  refine relMap_congr (L := L) (arity := arity) (M := M) ⟨a.pred, ha.symm⟩ ⟨a.pred, hl.symm⟩ rfl ?_ ?_
  · simp [Atom.eval]
  · intro i
    simp [Atom.eval, HomClass.realize_term]
    rfl

private theorem Atom.wellFormed_onLanguage {L' : Language.{u', v'}} (φ : L →ᴸ L') {a : Atom L Pred Var}
    (ha : a.WellFormed arity) : (a.onLanguage φ).WellFormed arity := by
  simpa [Atom.WellFormed, Atom.onLanguage] using ha

private theorem Clause.wellFormed_onLanguage {L' : Language.{u', v'}} (φ : L →ᴸ L') {c : Clause L Pred Var}
    (hc : c.WellFormed arity) : (c.onLanguage φ).WellFormed arity := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', hmem⟩ : ∃ a', c.head = .atom a' ∧ a = a'.onLanguage φ := by
      revert ha
      unfold Clause.onLanguage
      cases c.head <;> simp_all [eq_comm]
    obtain ⟨hh, rfl⟩ := hmem
    exact Atom.wellFormed_onLanguage φ (h1 a' hh)
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact Atom.wellFormed_onLanguage φ (h2 b' hb')

private theorem Clause.holds_onLanguage {L' : Language.{u', v'}} {D : Type*} [L.Structure D] [L'.Structure D]
    (φ : L →ᴸ L') [φ.IsExpansionOn D] (c : Clause L Pred Var) (I : Set (Pred × List D)) :
    (c.onLanguage φ).Holds I ↔ c.Holds I := by
  have ha : ∀ a : Atom L Pred Var, ∀ v : Var → D, (a.onLanguage φ).eval v = a.eval v := fun a v => by
    simp [Atom.eval, Atom.onLanguage, LHom.realize_onTerm]
  unfold Clause.Holds
  refine forall_congr' fun v => ?_
  have hc : (c.onLanguage φ).constraint.Realize v ↔ c.constraint.Realize v := by
    simp [Clause.onLanguage, LHom.realize_onFormula]
  have hb : (∀ b ∈ (c.onLanguage φ).body, b.eval v ∈ I) ↔ ∀ b ∈ c.body, b.eval v ∈ I := by
    simp [Clause.onLanguage, ha]
  have hh : (c.onLanguage φ).head.Holds I v ↔ c.head.Holds I v := by
    unfold Clause.onLanguage
    cases c.head <;> simp [Head.Holds, ha, LHom.realize_onFormula]
  rw [hc, hb, hh]

private theorem realize_headToFormula_interpretation {D : Type*} [L.Structure D] (I : Set (Pred × List D))
    (h : Head L Pred Var) (hh : ∀ a, h = .atom a → a.WellFormed arity) (v : Var → D) :
    letI := interpretationStructure arity I
    (h.toFormula arity).Realize v ↔ h.Holds I v := by
  cases h with
  | atom a => exact realize_toFormula_interpretation I a (hh a rfl) v
  | constraint φ => simp [Head.toFormula, Head.Holds, LHom.realize_onFormula]

private theorem realize_headToFormula_iff {D M : Type*} [L.Structure D] [L.Structure M]
    [(predicateLanguage arity).Structure M] (e : M ≃[L] D) (h : Head L Pred Var)
    (hh : ∀ a, h = .atom a → a.WellFormed arity) (v : Var → M) :
    (h.toFormula arity).Realize v ↔ h.Holds
      {f : Pred × List D | ∃ h : f.2.length = arity f.1,
        Structure.RelMap (L := L.sum (predicateLanguage arity))
          (n := f.2.length) (Sum.inr ⟨f.1, h.symm⟩) fun i => e.symm f.2[i]} (e ∘ v) := by
  cases h with
  | atom a => exact realize_toFormula_iff_mem e a (hh a rfl) v
  | constraint φ =>
    simp only [Head.toFormula, Head.Holds, LHom.realize_onFormula]
    rw [← StrongHomClass.realize_formula e]

/-- Constrained Horn clauses over `D` embed in first-order logic modulo the `L[[D]]`-structures isomorphic to `D`. -/
noncomputable def toModulo (L : Language.{u, v}) (D : Type (max u v w)) [L.Structure D]
    [Nonempty D] {Pred : Type w} (arity : Pred → ℕ) (Var : Type x) [DecidableEq Var] :
    (entailmentSystem L D arity Var).ConservativeTranslation
      (moduloEntailmentSystem L[[D]] (predicateLanguage arity) fun M _ => Nonempty (M ≃[L[[D]]] D)) where
  onTheory T := (fun c => ((c.onLanguage (L.lhomWithConstants D)).toSentence arity)) '' T.1
  onQuery q := q.1.toFormula arity
  entails_iff T q := by
    classical
    constructor
    · intro h I hI
      let _ := interpretationStructure arity I
      have hq := h D ⟨FirstOrder.Language.Equiv.refl L[[D]] D⟩ ?_
      · exact (realize_toFormula_interpretation I q.1 q.2 default).1 hq
      · refine ⟨fun φ hφ => ?_⟩
        rcases hφ with ⟨c, hc, rfl⟩
        have hwf := Clause.wellFormed_onLanguage (L.lhomWithConstants D) (T.2 c hc)
        change D ⊨ Clause.toSentence arity _
        rw [Clause.toSentence, FunctionFreeHorn.realize_forallClosure]
        intro v
        rw [Formula.realize_imp, realize_body_foldr]
        rintro ⟨hφ, hb⟩
        refine (realize_headToFormula_interpretation I _ hwf.1 v).2
          ((Clause.holds_onLanguage (L.lhomWithConstants D) c I).2 (hI c hc) v hφ fun b hb' => ?_)
        exact (realize_toFormula_interpretation I b (hwf.2 b hb') v).1 (hb b hb')
    · intro h M _ _ _ ⟨e⟩ hM
      have hq := h {f : Pred × List D | ∃ h : f.2.length = arity f.1,
        Structure.RelMap (L := L[[D]].sum (predicateLanguage arity))
          (n := f.2.length) (Sum.inr ⟨f.1, h.symm⟩) fun i => e.symm f.2[i]} ?_
      · have hd : e ∘ (default : Empty → M) = default := Subsingleton.elim _ _
        have := (realize_toFormula_iff_mem e q.1 q.2 default).2 (by rw [hd]; exact hq)
        exact this
      · intro c hc
        refine (Clause.holds_onLanguage (L.lhomWithConstants D) c _).1 ?_
        have hwf := Clause.wellFormed_onLanguage (L.lhomWithConstants D) (T.2 c hc)
        have hcM := Theory.realize_sentence_of_mem (M := M) _
          (Set.mem_image_of_mem (fun c => (c.onLanguage (L.lhomWithConstants D)).toSentence arity) hc)
        rw [Clause.toSentence, FunctionFreeHorn.realize_forallClosure] at hcM
        intro v hφ hb
        have hv : e ∘ (e.symm ∘ v) = v := funext fun x => e.apply_symm_apply (v x)
        have := hcM (e.symm ∘ v)
        rw [Formula.realize_imp, realize_body_foldr] at this
        have hφ' : (c.onLanguage (L.lhomWithConstants D)).constraint.Realize (e.symm ∘ v) := by
          rw [← StrongHomClass.realize_formula e, hv]; exact hφ
        have := (realize_headToFormula_iff e _ hwf.1 (e.symm ∘ v)).1
          (this ⟨hφ', fun b hb' => (realize_toFormula_iff_mem e b (hwf.2 b hb') (e.symm ∘ v)).2
            (by rw [hv]; exact hb b hb')⟩)
        rwa [hv] at this

end Cslib.Logic.ConstrainedHorn
