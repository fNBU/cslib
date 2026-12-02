/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Modulo.localOfConstrainedHorn -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace Modulo.LocalOfConstrainedHorn

variable (L : Language.{u, u}) (Pred Var : Type u) (arity : Pred → ℕ)

/-- Terms go to terms; atoms, formulas, heads and clauses go to formulas. -/
def onSort : ConstrainedHorn.PhraseSort → FirstOrderLogic.PhraseSort
  | .term => .term
  | .atom => .formula
  | .formula => .formula
  | .head => .formula
  | .clause => .«axiom»

/-- The target syntax: first-order logic over the background language and the predicate language. -/
abbrev Target : Signature.{0, u} :=
  FirstOrderLogic.signature (L.sum (ConstrainedHorn.predicateLanguage arity)) Var

/-- A constructor of the target applied to arguments. -/
abbrev tcon {H : FirstOrderLogic.PhraseSort → Type}
    (c : FirstOrderLogic.Constructor (L.sum (ConstrainedHorn.predicateLanguage arity)) Var)
    (args : ∀ p : (Target L Pred Var arity).Position c, Phrase (Target L Pred Var arity) H
      ((Target L Pred Var arity).argSort c p)) :
    Phrase (Target L Pred Var arity) H ((Target L Pred Var arity).result c) :=
  Phrase.con (S := Target L Pred Var arity) c args

/-- The implication of two formulas. -/
def imp {H : FirstOrderLogic.PhraseSort → Type} (a b : Phrase (Target L Pred Var arity) H .formula) :
    Phrase (Target L Pred Var arity) H .formula :=
  tcon L Pred Var arity FirstOrderLogic.Constructor.imp fun | false => a | true => b

/-- The holes of the template of a constructor: its argument positions, at the sort they are translated to. -/
abbrev Holes (c : (ConstrainedHorn.signature L Pred Var arity).Constructor) : FirstOrderLogic.PhraseSort → Type :=
  fun t => {p : (ConstrainedHorn.signature L Pred Var arity).Position c //
    onSort ((ConstrainedHorn.signature L Pred Var arity).argSort c p) = t}

/-- The template of a constructor. A clause becomes `constraint → body₁ → … → bodyₙ → head`. -/
def template : (c : (ConstrainedHorn.signature L Pred Var arity).Constructor) →
    Phrase (Target L Pred Var arity) (Holes L Pred Var arity c)
      (onSort ((ConstrainedHorn.signature L Pred Var arity).result c))
  | .var x => tcon (H := Holes L Pred Var arity (.var x)) L Pred Var arity (FirstOrderLogic.Constructor.var x)
      fun p => p.elim
  | .func f => tcon (H := Holes L Pred Var arity (.func f)) L Pred Var arity
      (FirstOrderLogic.Constructor.func (Sum.inl f)) fun i => .hole ⟨i, rfl⟩
  | .atom p => tcon (H := Holes L Pred Var arity (.atom p)) L Pred Var arity
      (FirstOrderLogic.Constructor.rel (n := arity p) (Sum.inr ⟨p, rfl⟩)) fun i => .hole ⟨i, rfl⟩
  | .rel R => tcon (H := Holes L Pred Var arity (.rel R)) L Pred Var arity
      (FirstOrderLogic.Constructor.rel (Sum.inl R)) fun i => .hole ⟨i, rfl⟩
  | .equal => tcon (H := Holes L Pred Var arity .equal) L Pred Var arity FirstOrderLogic.Constructor.equal
      fun b => .hole ⟨b, rfl⟩
  | .falsum => tcon (H := Holes L Pred Var arity .falsum) L Pred Var arity FirstOrderLogic.Constructor.falsum
      fun p => p.elim
  | .imp => tcon (H := Holes L Pred Var arity .imp) L Pred Var arity FirstOrderLogic.Constructor.imp
      fun b => .hole ⟨b, rfl⟩
  | .all x => tcon (H := Holes L Pred Var arity (.all x)) L Pred Var arity (FirstOrderLogic.Constructor.all x)
      fun u => .hole ⟨u, rfl⟩
  | .headAtom => .hole ⟨(), rfl⟩
  | .headFormula => .hole ⟨(), rfl⟩
  | .clause n => tcon (H := Holes L Pred Var arity (.clause n)) L Pred Var arity
      (FirstOrderLogic.Constructor.«axiom») fun _ =>
    imp (H := Holes L Pred Var arity (.clause n)) L Pred Var arity (.hole ⟨none, rfl⟩)
      ((List.finRange n).foldr
        (fun i acc => imp (H := Holes L Pred Var arity (.clause n)) L Pred Var arity (.hole ⟨some (some i), rfl⟩) acc)
        (.hole ⟨some none, rfl⟩))

/-- The translation of syntax. -/
def translation : Translation (ConstrainedHorn.signature L Pred Var arity) (Target L Pred Var arity) where
  onSort := onSort
  template := template L Pred Var arity

section Semantics

open Classical

variable {L Pred Var arity}
variable (M : Type u) [L.Structure M] [(ConstrainedHorn.predicateLanguage arity).Structure M]

/-- The facts that hold in `M`: a predicate applied to a list of elements of the length of its arity at which the predicate's relation holds. -/
def facts : Set (Pred × List M) :=
  {f | ∃ xs : Fin (arity f.1) → M, f.2 = List.ofFn xs ∧
    Structure.RelMap (L := L.sum (ConstrainedHorn.predicateLanguage arity)) (n := arity f.1)
      (Sum.inr ⟨f.1, rfl⟩) xs}

/-- What a phrase of each sort means in `M` under an assignment, as a value of the target's denotation. -/
def interp : (s : ConstrainedHorn.PhraseSort) → ConstrainedHorn.Denotation L Pred Var s →
    FirstOrderLogic.Denotation Var M (onSort s)
  | .term, t => fun v => Term.realize v (t : L.Term Var)
  | .atom, a => fun v => ConstrainedHorn.Atom.eval (a : ConstrainedHorn.Atom L Pred Var) v ∈ facts (L := L) (arity := arity) M
  | .formula, φ => fun v => Formula.Realize (φ : L.Formula Var) v
  | .head, h => fun v => ConstrainedHorn.Head.Holds (h : ConstrainedHorn.Head L Pred Var) (facts (L := L) (arity := arity) M) v
  | .clause, c => fun v =>
      Formula.Realize (c : ConstrainedHorn.Clause L Pred Var).constraint v →
        (∀ b ∈ (c : ConstrainedHorn.Clause L Pred Var).body,
          ConstrainedHorn.Atom.eval b v ∈ facts (L := L) (arity := arity) M) →
        ConstrainedHorn.Head.Holds (c : ConstrainedHorn.Clause L Pred Var).head (facts (L := L) (arity := arity) M) v

variable (L Pred Var arity) in
/-- The algebra whose fold is `ConstrainedHorn.denote`. -/
noncomputable def sourceAlgebra : (c : (ConstrainedHorn.signature L Pred Var arity).Constructor) →
    (∀ p : (ConstrainedHorn.signature L Pred Var arity).Position c,
      ConstrainedHorn.Denotation L Pred Var ((ConstrainedHorn.signature L Pred Var arity).argSort c p)) →
    ConstrainedHorn.Denotation L Pred Var ((ConstrainedHorn.signature L Pred Var arity).result c)
  | .var x => fun _ => Language.Term.var x
  | .func f => fun args => Language.Term.func f args
  | .atom p => fun args => ⟨p, List.ofFn args⟩
  | .rel R => fun args => R.formula args
  | .equal => fun args => Term.equal (args false) (args true)
  | .falsum => fun _ => BoundedFormula.falsum
  | .imp => fun args => (args false).imp (args true)
  | .all x => fun args =>
      BoundedFormula.all
        (BoundedFormula.relabel (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) (args ()))
  | .headAtom => fun args => ConstrainedHorn.Head.atom (args ())
  | .headFormula => fun args => ConstrainedHorn.Head.constraint (args ())
  | .clause _ => fun args => ⟨args (some none), List.ofFn fun i => args (some (some i)), args none⟩

theorem denote_eq {s : ConstrainedHorn.PhraseSort} (φ : Closed (ConstrainedHorn.signature L Pred Var arity) s) :
    ConstrainedHorn.denote φ = φ.fold (sourceAlgebra L Pred Var arity) := rfl

variable (L Pred Var arity) in
/-- The algebra whose fold is `FirstOrderLogic.denote`. -/
noncomputable def targetAlgebra : (c : (Target L Pred Var arity).Constructor) →
    (∀ p : (Target L Pred Var arity).Position c,
      FirstOrderLogic.Denotation Var M ((Target L Pred Var arity).argSort c p)) →
    FirstOrderLogic.Denotation Var M ((Target L Pred Var arity).result c)
  | .var x => fun _ v => v x
  | .func f => fun args v => Structure.funMap f fun i => args i v
  | .rel R => fun args v => Structure.RelMap R fun i => args i v
  | .equal => fun args v => args false v = args true v
  | .falsum => fun _ _ => False
  | .imp => fun args v => args false v → args true v
  | .all x => fun args v => ∀ a : M, args () (Function.update v x a)
  | .«axiom» => fun args => args ()

theorem denote_target_eq {s : FirstOrderLogic.PhraseSort} (φ : Closed (Target L Pred Var arity) s) :
    FirstOrderLogic.denote (L := L.sum (ConstrainedHorn.predicateLanguage arity)) M φ =
      φ.fold (targetAlgebra L Pred Var arity M) := by
  unfold FirstOrderLogic.denote
  congr 1
  funext c args
  cases c <;> rfl

theorem realize_equal' (a b : L.Term Var) (v : Var → M) :
    Formula.Realize (Term.equal a b) v ↔ a.realize v = b.realize v := by simp

theorem realize_rel' {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term Var) (v : Var → M) :
    Formula.Realize (R.formula ts) v ↔ Structure.RelMap R fun i => (ts i).realize v := by simp

theorem mem_facts_ofFn (p : Pred) (xs : Fin (arity p) → M) :
    (p, List.ofFn xs) ∈ facts (L := L) (arity := arity) M ↔
      Structure.RelMap (L := L.sum (ConstrainedHorn.predicateLanguage arity)) (n := arity p) (Sum.inr ⟨p, rfl⟩) xs := by
  constructor
  · rintro ⟨ys, hys, h⟩
    rw [List.ofFn_inj.1 hys]
    exact h
  · intro h
    exact ⟨xs, rfl, h⟩

theorem realize_all' (x : Var) (φ : L.Formula Var) (v : Var → M) :
    Formula.Realize (BoundedFormula.all
      (BoundedFormula.relabel (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ)) v ↔
      ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_relabel]
  refine forall_congr' fun a => ?_
  have h1 : (Sum.elim v (Fin.snoc (default : Fin 0 → M) a ∘ Fin.castAdd 0) ∘
      fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) = Function.update v x a := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp [Fin.snoc]
    · simp [hy]
  have h2 : (Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1 : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h1, h2]

theorem foldWith_chain (n : ℕ) (E : ∀ t, Holes L Pred Var arity (.clause n) t → FirstOrderLogic.Denotation Var M t)
    (l : List (Fin n)) (v : Var → M) :
    Phrase.foldWith (targetAlgebra L Pred Var arity M) E
      (l.foldr (fun i acc => imp (H := Holes L Pred Var arity (.clause n)) L Pred Var arity
        (.hole ⟨some (some i), rfl⟩) acc) (.hole ⟨some none, rfl⟩)) v ↔
    ((∀ i ∈ l, E .formula ⟨some (some i), rfl⟩ v) → E .formula ⟨some none, rfl⟩ v) := by
  induction l with
  | nil => simp [Phrase.foldWith]
  | cons i l ih =>
    refine Iff.trans (imp_congr Iff.rfl ih) ?_
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem interp_algebra (c : (ConstrainedHorn.signature L Pred Var arity).Constructor)
    (args : ∀ p : (ConstrainedHorn.signature L Pred Var arity).Position c,
      ConstrainedHorn.Denotation L Pred Var ((ConstrainedHorn.signature L Pred Var arity).argSort c p)) :
    interp (arity := arity) M _ (sourceAlgebra L Pred Var arity c args) =
      (template L Pred Var arity c).foldWith (targetAlgebra L Pred Var arity M)
        fun _ i => cast (congrArg (FirstOrderLogic.Denotation Var M) i.2) (interp (arity := arity) M _ (args i.1)) := by
  cases c with
  | var x => rfl
  | func f => rfl
  | atom p =>
    funext v
    apply propext
    refine Iff.trans ?_ (mem_facts_ofFn M p _)
    exact Eq.to_iff (congrArg (fun l => (p, l) ∈ facts (L := L) (arity := arity) M)
      (List.map_ofFn (f := fun i => (args i : L.Term Var)) (g := fun t => Term.realize v t)))
  | rel R =>
    funext v
    apply propext
    exact realize_rel' M R _ v
  | equal =>
    funext v
    apply propext
    exact realize_equal' M (args false) (args true) v
  | falsum => rfl
  | imp => rfl
  | all x =>
    funext v
    apply propext
    exact realize_all' M x (args ()) v
  | headAtom => rfl
  | headFormula => rfl
  | clause n =>
    funext v
    apply propext
    refine imp_congr Iff.rfl (Iff.trans ?_ (foldWith_chain M n _ (List.finRange n) v).symm)
    refine imp_congr ?_ Iff.rfl
    refine ⟨fun h i _ => h _ (List.mem_ofFn.2 ⟨i, rfl⟩), fun h b hb => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact h i (List.mem_finRange i)

theorem denote_apply {s : (ConstrainedHorn.signature L Pred Var arity).Sorts}
    (φ : Closed (ConstrainedHorn.signature L Pred Var arity) s) :
    FirstOrderLogic.denote (L := L.sum (ConstrainedHorn.predicateLanguage arity)) M
        ((translation L Pred Var arity).apply φ) =
      interp (arity := arity) M s (ConstrainedHorn.denote φ) := by
  refine (denote_target_eq M _).trans (((translation L Pred Var arity).fold_apply (sourceAlgebra L Pred Var arity)
    (targetAlgebra L Pred Var arity M) (interp (arity := arity) M) (interp_algebra M) φ).trans ?_)
  exact congrArg (interp (arity := arity) M s) (denote_eq φ).symm

theorem denote_apply_atom (q : Closed (ConstrainedHorn.signature L Pred Var arity) .atom) (v : Var → M) :
    FirstOrderLogic.denote (L := L.sum (ConstrainedHorn.predicateLanguage arity)) M
        ((translation L Pred Var arity).apply q) v ↔
      ConstrainedHorn.Atom.eval (ConstrainedHorn.denote q : ConstrainedHorn.Atom L Pred Var) v ∈
        facts (L := L) (arity := arity) M :=
  Iff.of_eq (congrFun (denote_apply M q) v)

theorem forall_denote_apply_clause (c : Closed (ConstrainedHorn.signature L Pred Var arity) .clause) :
    (∀ v : Var → M, FirstOrderLogic.denote (L := L.sum (ConstrainedHorn.predicateLanguage arity)) M
        ((translation L Pred Var arity).apply c) v) ↔
      ConstrainedHorn.Clause.Holds (ConstrainedHorn.denote c : ConstrainedHorn.Clause L Pred Var)
        (facts (L := L) (arity := arity) M) :=
  forall_congr' fun v => Iff.of_eq (congrFun (denote_apply M c) v)

section Transport

variable {D : Type u} [L.Structure D]

/-- The structure on `D` for the predicates whose relations are the tuples in `I`. -/
@[instance_reducible]
def structureOfFacts (I : Set (Pred × List D)) : (ConstrainedHorn.predicateLanguage arity).Structure D where
  funMap := fun {_} f => PEmpty.elim f
  RelMap := fun {_} p xs => (p.1, List.ofFn xs) ∈ I

theorem mem_facts_iff [(ConstrainedHorn.predicateLanguage arity).Structure D] (I : Set (Pred × List D))
    (hrel : ∀ {n} (p : (ConstrainedHorn.predicateLanguage arity).Relations n) (xs : Fin n → D),
      Structure.RelMap p xs ↔ (p.1, List.ofFn xs) ∈ I) (f : Pred × List D) :
    f ∈ facts (L := L) (arity := arity) D ↔ f ∈ I ∧ f.2.length = arity f.1 := by
  constructor
  · rintro ⟨xs, hl, h⟩
    have hf : f = (f.1, List.ofFn xs) := Prod.ext rfl hl
    rw [hf]
    exact ⟨(hrel ⟨f.1, rfl⟩ xs).1 h, List.length_ofFn⟩
  · obtain ⟨p, l⟩ := f
    rintro ⟨h, hl⟩
    have hl' : l.length = arity p := hl
    have hxs : l = List.ofFn (fun i : Fin (arity p) => l.get (i.cast hl'.symm)) :=
      List.ext_getElem (by simp [hl']) fun i h₁ h₂ => by simp
    refine ⟨fun i => l.get (i.cast hl'.symm), hxs, (hrel ⟨p, rfl⟩ _).2 ?_⟩
    rw [← hxs]
    exact h

variable {M : Type u} [L.Structure M] [(ConstrainedHorn.predicateLanguage arity).Structure M]

/-- The facts of `D` read off the facts of an `L`-structure `M` isomorphic to `D`. -/
def factsOfEquiv (e : M ≃[L] D) : Set (Pred × List D) :=
  {f | (f.1, f.2.map e.symm) ∈ facts (L := L) (arity := arity) M}

theorem atom_mem_factsOfEquiv (e : M ≃[L] D) (a : ConstrainedHorn.Atom L Pred Var) (v : Var → M) :
    a.eval (e ∘ v) ∈ (factsOfEquiv (L := L) (arity := arity) e : Set (Pred × List D)) ↔
      a.eval v ∈ facts (L := L) (arity := arity) M := by
  have h : (a.eval (e ∘ v)).2.map e.symm = (a.eval v).2 := by
    simp only [ConstrainedHorn.Atom.eval, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [Function.comp_apply, HomClass.realize_term]
  change ((a.eval (e ∘ v)).1, (a.eval (e ∘ v)).2.map e.symm) ∈ facts (L := L) (arity := arity) M ↔ _
  rw [h]
  rfl

theorem holds_factsOfEquiv (e : M ≃[L] D) (c : ConstrainedHorn.Clause L Pred Var)
    (h : ∀ v : Var → M, c.constraint.Realize v → (∀ b ∈ c.body, b.eval v ∈ facts (L := L) (arity := arity) M) →
      c.head.Holds (facts (L := L) (arity := arity) M) v) :
    c.Holds (factsOfEquiv (L := L) (arity := arity) e) := by
  intro v hφ hb
  obtain ⟨v', rfl⟩ : ∃ v', v = e ∘ v' := ⟨e.symm ∘ v, funext fun x => (e.apply_symm_apply _).symm⟩
  have key := h v' ((StrongHomClass.realize_formula e c.constraint).1 hφ)
    fun b hb' => (atom_mem_factsOfEquiv e b v').1 (hb b hb')
  cases hh : c.head with
  | atom a =>
    rw [hh] at key
    exact (atom_mem_factsOfEquiv e a v').2 key
  | constraint φ =>
    rw [hh] at key
    exact (StrongHomClass.realize_formula e φ).2 key

end Transport

end Semantics

open Classical in
theorem entails_iff (D : Type u) [L.Structure D] [Nonempty D]
    (T : Set (Closed (ConstrainedHorn.signature L Pred Var arity) .clause))
    (q : Closed (ConstrainedHorn.signature L Pred Var arity) .atom) :
    (Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) (fun M _ => Nonempty (M ≃[L] D)) Var).Entails
        ((translation L Pred Var arity).apply '' T) ((translation L Pred Var arity).apply q) ↔
      (ConstrainedHorn.syntacticLogic L D Pred Var arity).Entails T q := by
  constructor
  · intro h I hI v
    let _ : (ConstrainedHorn.predicateLanguage arity).Structure D := structureOfFacts I
    have hrel : ∀ {n} (p : (ConstrainedHorn.predicateLanguage arity).Relations n) (xs : Fin n → D),
        Structure.RelMap p xs ↔ (p.1, List.ofFn xs) ∈ I := fun _ _ => Iff.rfl
    have hq := h D ⟨FirstOrder.Language.Equiv.refl L D⟩ ?_ v
    · exact ((mem_facts_iff I hrel _).1 ((denote_apply_atom D q v).1 hq)).1
    · rintro _ ⟨c, hc, rfl⟩
      refine (forall_denote_apply_clause D c).2 fun w hφ hb => ?_
      have hwf := ConstrainedHorn.wellFormed_denote_clause c
      have key := hI c hc w hφ fun b hb' => ((mem_facts_iff I hrel _).1 (hb b hb')).1
      cases hh : (ConstrainedHorn.denote c : ConstrainedHorn.Clause L Pred Var).head with
      | atom a =>
        rw [hh] at key
        refine (mem_facts_iff I hrel _).2 ⟨key, ?_⟩
        simpa [ConstrainedHorn.Atom.eval, ConstrainedHorn.Atom.WellFormed] using hwf.1 a hh
      | constraint φ =>
        rw [hh] at key
        exact key
  · intro h M _ _ _ ⟨e⟩ hM v
    refine (denote_apply_atom M q v).2 ?_
    have key := h (factsOfEquiv (L := L) (arity := arity) e) (fun c hc =>
      holds_factsOfEquiv e _ ((forall_denote_apply_clause M c).1 (hM _ ⟨c, hc, rfl⟩))) (e ∘ v)
    exact (atom_mem_factsOfEquiv e _ v).1 key

end Modulo.LocalOfConstrainedHorn

/-- A clause becomes the implication from its constraint and body to its head. -/
noncomputable def Modulo.localOfConstrainedHorn (L : Language.{u, u}) (D : Type u) [L.Structure D] [Nonempty D]
    (Pred Var : Type u) (arity : Pred → ℕ) :
    LocalEmbedding (ConstrainedHorn.syntacticLogic L D Pred Var arity)
      (Modulo.syntacticLogic L (ConstrainedHorn.predicateLanguage arity) (fun M _ => Nonempty (M ≃[L] D)) Var) where
  translation := Modulo.LocalOfConstrainedHorn.translation L Pred Var arity
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := Modulo.LocalOfConstrainedHorn.entails_iff L Pred Var arity D T q

end Cslib.Logic
