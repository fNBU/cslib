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

The free language has every predicate as a relation symbol of every arity. A clause becomes the universal closure of `constraint ⊓ body₁ ⊓ … ⊓ bodyₙ ⟹ head`, and a closed atom becomes an atomic sentence. The background class is the structures isomorphic to `D`.

## Main definitions

- `predicateLanguage` : the language of the uninterpreted predicates.
- `Atom.toFormula`, `Clause.toSentence` : the translation.
- `toModulo` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.ConstrainedHorn

open FirstOrder FirstOrder.Language

universe u v w x

/-- The language with every predicate as a relation symbol of every arity and no function symbols. -/
def predicateLanguage (Pred : Type w) : Language.{0, w} where
  Functions _ := PEmpty
  Relations _ := Pred

variable {L : Language.{u, v}} {Pred : Type w} {Var : Type x}

/-- An atom as a formula of `L.sum (predicateLanguage Pred)`. -/
def Atom.toFormula (a : Atom L Pred Var) : (L.sum (predicateLanguage Pred)).Formula Var :=
  Relations.formula (L := L.sum (predicateLanguage Pred)) (n := a.args.length)
    (Sum.inr a.pred : (L.sum (predicateLanguage Pred)).Relations a.args.length)
    fun i => LHom.sumInl.onTerm a.args[i]

/-- A clause as the universal closure of `constraint ⊓ body → head`. -/
noncomputable def Clause.toSentence [DecidableEq Var] (c : Clause L Pred Var) :
    (L.sum (predicateLanguage Pred)).Sentence :=
  FunctionFreeHorn.forallClosure
    (((c.body.map Atom.toFormula).foldr (· ⊓ ·) (LHom.sumInl.onFormula c.constraint)).imp
      c.head.toFormula)


section Semantics

variable {M : Type*} [L.Structure M] [(predicateLanguage Pred).Structure M]

private theorem Atom.realize_toFormula (a : Atom L Pred Var) (v : Var → M) :
    a.toFormula.Realize v ↔
      Structure.RelMap (L := L.sum (predicateLanguage Pred)) (n := a.args.length)
        (Sum.inr a.pred) (fun i => (a.args[i]).realize v) := by
  unfold Atom.toFormula
  refine (Formula.realize_rel (L := L.sum (predicateLanguage Pred))
    (R := (Sum.inr a.pred : (L.sum (predicateLanguage Pred)).Relations a.args.length))).trans ?_
  simp [LHom.realize_onTerm]

private theorem realize_body_foldr (φ : L.Formula Var) (bs : List (Atom L Pred Var))
    (v : Var → M) :
    ((bs.map Atom.toFormula).foldr (· ⊓ ·) (LHom.sumInl.onFormula φ)).Realize v ↔
      φ.Realize v ∧ ∀ b ∈ bs, b.toFormula.Realize v := by
  induction bs with
  | nil => simp [LHom.realize_onFormula]
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, Formula.realize_inf, ih, List.mem_cons,
      forall_eq_or_imp]
    tauto


private theorem relMap_congr {n m : ℕ} (p : Pred) (h : n = m) {xs : Fin n → M} {ys : Fin m → M}
    (hxs : ∀ i, xs i = ys (Fin.cast h i)) :
    Structure.RelMap (L := L.sum (predicateLanguage Pred)) (n := n) (Sum.inr p) xs ↔
      Structure.RelMap (L := L.sum (predicateLanguage Pred)) (n := m) (Sum.inr p) ys := by
  subst h
  rw [show xs = ys from funext hxs]

end Semantics

/-- The structure on `D` for the predicates whose relations are the tuples in `I`. -/
@[instance_reducible]
private def interpretationStructure {D : Type*} (I : Set (Pred × List D)) :
    (predicateLanguage Pred).Structure D where
  funMap := fun {_} f => PEmpty.elim f
  RelMap := fun {_} p xs => (p, List.ofFn xs) ∈ I

private theorem realize_toFormula_interpretation {D : Type*} [L.Structure D]
    (I : Set (Pred × List D)) {V : Type*} (a : Atom L Pred V) (v : V → D) :
    letI := interpretationStructure I
    a.toFormula.Realize v ↔ a.eval v ∈ I := by
  let _ := interpretationStructure I
  rw [Atom.realize_toFormula]
  change (a.pred, List.ofFn fun i : Fin a.args.length => a.args[i].realize v) ∈ I ↔ _
  rw [show (List.ofFn fun i : Fin a.args.length => a.args[i].realize v) =
    a.args.map fun t => t.realize v from List.ext_getElem (by simp) fun _ _ _ => by simp]
  rfl

private theorem realize_toFormula_iff_mem {D M : Type*} [L.Structure D] [L.Structure M]
    [(predicateLanguage Pred).Structure M] (e : M ≃[L] D) {V : Type*} (a : Atom L Pred V)
    (v : V → M) :
    a.toFormula.Realize v ↔ a.eval (e ∘ v) ∈
      {f : Pred × List D | Structure.RelMap (L := L.sum (predicateLanguage Pred))
        (n := f.2.length) (Sum.inr f.1) fun i => e.symm f.2[i]} := by
  rw [Atom.realize_toFormula]
  refine (relMap_congr a.pred (List.length_map _).symm fun i => ?_).trans Iff.rfl
  simp [Atom.eval, HomClass.realize_term]


/-- Constrained Horn clauses over `D` embed in first-order logic modulo the structures isomorphic to `D`. -/
noncomputable def toModulo (L : Language.{u, v}) (D : Type (max u v w)) [L.Structure D]
    [Nonempty D] (Pred : Type w) (Var : Type x) [DecidableEq Var] :
    (entailmentSystem L D Pred Var).ConservativeTranslation
      (moduloEntailmentSystem L (predicateLanguage Pred) fun M _ => Nonempty (M ≃[L] D)) where
  onTheory T := Clause.toSentence '' T
  onQuery := Atom.toFormula
  entails_iff T q := by
    classical
    constructor
    · intro h I hI
      let _ := interpretationStructure I
      have hq := h D ⟨FirstOrder.Language.Equiv.refl L D⟩ ?_
      · exact (realize_toFormula_interpretation I q default).1 hq
      · refine ⟨fun φ hφ => ?_⟩
        rcases hφ with ⟨c, hc, rfl⟩
        rw [Clause.toSentence, FunctionFreeHorn.realize_forallClosure]
        intro v
        rw [Formula.realize_imp, realize_body_foldr]
        rintro ⟨hφ, hb⟩
        refine (realize_toFormula_interpretation I c.head v).2 (hI c hc v hφ fun b hb' => ?_)
        exact (realize_toFormula_interpretation I b v).1 (hb b hb')
    · intro h M _ _ _ ⟨e⟩ hM
      have hq := h {f : Pred × List D | Structure.RelMap (L := L.sum (predicateLanguage Pred))
        (n := f.2.length) (Sum.inr f.1) fun i => e.symm f.2[i]} ?_
      · have hd : e ∘ (default : Empty → M) = default := Subsingleton.elim _ _
        have := (realize_toFormula_iff_mem e q default).2 (by rw [hd]; exact hq)
        exact this
      · intro c hc v hφ hb
        have hcM := Theory.realize_sentence_of_mem (M := M) _
          (Set.mem_image_of_mem Clause.toSentence hc)
        rw [Clause.toSentence, FunctionFreeHorn.realize_forallClosure] at hcM
        have hv : e ∘ (e.symm ∘ v) = v := funext fun x => e.apply_symm_apply (v x)
        have := hcM (e.symm ∘ v)
        rw [Formula.realize_imp, realize_body_foldr] at this
        have hφ' : c.constraint.Realize (e.symm ∘ v) := by
          rw [← StrongHomClass.realize_formula e, hv]; exact hφ
        have := (realize_toFormula_iff_mem e c.head (e.symm ∘ v)).1
          (this ⟨hφ', fun b hb' => (realize_toFormula_iff_mem e b (e.symm ∘ v)).2
            (by rw [hv]; exact hb b hb')⟩)
        rwa [hv] at this

end Cslib.Logic.ConstrainedHorn
