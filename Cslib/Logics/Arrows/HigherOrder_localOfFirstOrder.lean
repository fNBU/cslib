/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # HigherOrder.localOfFirstOrder -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

namespace HigherOrder

/-- The type that a first-order sort is translated to. -/
def sortTy : FirstOrderLogic.PhraseSort → Ty
  | .term => .ind
  | .formula => .prop
  | .«axiom» => .prop

/-- The sort that a first-order sort is translated to. -/
def sortOf : FirstOrderLogic.PhraseSort → PhraseSort
  | .term => .ty .ind
  | .formula => .ty .prop
  | .«axiom» => .«axiom»

/-- A term read at the sort that its first-order sort is translated to. -/
def toDenotation {C : Ty → Type} : (s : FirstOrderLogic.PhraseSort) → Term C (sortTy s) →
    Denotation C (sortOf s)
  | .term => fun t => t
  | .formula => fun t => t
  | .«axiom» => fun t => t

/-- Apply a phrase of type `ind → … → ind → b` to `n` phrases of type `ind`. -/
def appsPhrase {C : Ty → Type} {H : PhraseSort → Type} :
    (n : ℕ) → {b : Ty} → Phrase (signature C) H (.ty (Ty.arrows n b)) →
      (Fin n → Phrase (signature C) H (.ty .ind)) → Phrase (signature C) H (.ty b)
  | 0, _, f, _ => f
  | n + 1, _, f, xs =>
    appsPhrase n (Phrase.con (S := signature C) (Constructor.app .ind (Ty.arrows n _))
      fun p => match p with
        | false => f
        | true => xs 0) fun i => xs i.succ

/-- The evaluation algebra inside `denote`. -/
def denoteAlg (C : Ty → Type) : ∀ c : (signature C).Constructor,
    (∀ p : (signature C).Position c, Denotation C ((signature C).argSort c p)) →
      Denotation C ((signature C).result c) :=
  fun c => match c with
      | .var _ x => fun _ => Term.var x
      | .const _ c => fun _ => Term.const c
      | .app _ _ => fun args => Term.app (args false) (args true)
      | .lam a _ x => fun args => Term.lam a x (args PUnit.unit)
      | .bot => fun _ => Term.bot
      | .imp => fun args => Term.imp (args false) (args true)
      | .all a x => fun args => Term.all a x (args PUnit.unit)
      | .eq _ => fun args => Term.eq (args false) (args true)
      | .«axiom» => fun args => args PUnit.unit

theorem denote_eq_fold {C : Ty → Type} {s : PhraseSort} (φ : Closed (signature C) s) :
    denote φ = Phrase.fold (S := signature C) (X := Denotation C) (denoteAlg C) φ := rfl

theorem foldWith_appsPhrase {C : Ty → Type} {H : PhraseSort → Type}
    (env : ∀ t, H t → Denotation C t) :
    ∀ (n : ℕ) {b : Ty} (f : Phrase (signature C) H (.ty (Ty.arrows n b)))
      (xs : Fin n → Phrase (signature C) H (.ty .ind)),
    (appsPhrase n f xs).foldWith (denoteAlg C) env =
      appN n (f.foldWith (denoteAlg C) env) fun i => (xs i).foldWith (denoteAlg C) env
  | 0, _, f, xs => rfl
  | n + 1, _, f, xs => by
    refine (foldWith_appsPhrase env n _ _).trans ?_
    rfl

/-- The translation of first-order syntax, naming the variable `x` by `name x`. -/
def firstOrderTranslation (L : Language.{0, 0}) (Var : Type) (name : Var → ℕ) :
    Translation (FirstOrderLogic.signature L Var) (signature (FirstOrderConstant L)) where
  onSort := sortOf
  template c := match c with
    | .var x => Phrase.con (S := signature (FirstOrderConstant L)) (Constructor.var .ind (name x))
        fun p => p.elim
    | .func f => appsPhrase _ (Phrase.con (S := signature (FirstOrderConstant L))
        (Constructor.const _ (.fn f)) fun p => p.elim) fun i => Phrase.hole ⟨i, rfl⟩
    | .rel R => appsPhrase _ (Phrase.con (S := signature (FirstOrderConstant L))
        (Constructor.const _ (.rel R)) fun p => p.elim) fun i => Phrase.hole ⟨i, rfl⟩
    | .equal => Phrase.con (S := signature (FirstOrderConstant L)) (Constructor.eq .ind)
        fun p => Phrase.hole ⟨p, rfl⟩
    | .falsum => Phrase.con (S := signature (FirstOrderConstant L)) Constructor.bot fun p => p.elim
    | .imp => Phrase.con (S := signature (FirstOrderConstant L)) Constructor.imp
        fun p => Phrase.hole ⟨p, rfl⟩
    | .all x => Phrase.con (S := signature (FirstOrderConstant L)) (Constructor.all .ind (name x))
        fun p => Phrase.hole ⟨p, rfl⟩
    | .«axiom» => Phrase.con (S := signature (FirstOrderConstant L)) Constructor.«axiom»
        fun p => Phrase.hole ⟨p, rfl⟩

/-- The term of higher-order logic that a first-order phrase is translated to, as an algebra of first-order syntax. -/
def termAlg (L : Language.{0, 0}) (Var : Type) (name : Var → ℕ) :
    ∀ c : (FirstOrderLogic.signature L Var).Constructor,
      (∀ p : (FirstOrderLogic.signature L Var).Position c,
        Term (FirstOrderConstant L) (sortTy ((FirstOrderLogic.signature L Var).argSort c p))) →
      Term (FirstOrderConstant L) (sortTy ((FirstOrderLogic.signature L Var).result c))
  | .var x => fun _ => Term.var (name x)
  | .func f => fun args => appN _ (.const (.fn f)) args
  | .rel R => fun args => appN _ (.const (.rel R)) args
  | .equal => fun args => Term.eq (args false) (args true)
  | .falsum => fun _ => Term.bot
  | .imp => fun args => Term.imp (args false) (args true)
  | .all x => fun args => Term.all .ind (name x) (args ())
  | .«axiom» => fun args => args ()

/-- The term that a first-order phrase is translated to. -/
abbrev foldTerm {L : Language.{0, 0}} {Var : Type} (name : Var → ℕ) {s : FirstOrderLogic.PhraseSort}
    (φ : Closed (FirstOrderLogic.signature L Var) s) : Term (FirstOrderConstant L) (sortTy s) :=
  Phrase.fold (S := FirstOrderLogic.signature L Var)
    (X := fun s => Term (FirstOrderConstant L) (sortTy s)) (termAlg L Var name) φ

theorem denote_apply (L : Language.{0, 0}) (Var : Type) (name : Var → ℕ)
    {s : FirstOrderLogic.PhraseSort} (φ : Closed (FirstOrderLogic.signature L Var) s) :
    denote ((firstOrderTranslation L Var name).apply φ) =
      toDenotation s (foldTerm name φ) := by
  refine (denote_eq_fold _).trans (Translation.fold_apply (firstOrderTranslation L Var name)
    (X := fun s => Term (FirstOrderConstant L) (sortTy s)) (Y := Denotation (FirstOrderConstant L))
    (termAlg L Var name) (denoteAlg _) toDenotation ?_ φ)
  intro c args
  cases c with
  | var x => rfl
  | func f =>
    refine Eq.trans ?_ (foldWith_appsPhrase _ _ _ _).symm
    rfl
  | rel R =>
    refine Eq.trans ?_ (foldWith_appsPhrase _ _ _ _).symm
    rfl
  | equal => rfl
  | falsum => rfl
  | imp => rfl
  | all x => rfl
  | «axiom» => rfl

section semantics

variable {L : Language.{0, 0}} {Var : Type} (name : Var → ℕ) {M : Type} [L.Structure M]

/-- The first-order assignment read off an environment. -/
def assignment (env : Env M) : Var → M := fun x => env .ind (name x)

/-- The value in higher-order logic that a first-order denotation corresponds to. -/
def toSem : (s : FirstOrderLogic.PhraseSort) → FirstOrderLogic.Denotation Var M s → Env M →
    (sortTy s).Sem M
  | .term => fun f env => f (assignment name env)
  | .formula => fun f env => ⟨f (assignment name env)⟩
  | .«axiom» => fun f env => ⟨f (assignment name env)⟩

open Classical in
theorem assignment_update (hname : Function.Injective name) (env : Env M) (x : Var) (d : M) :
    assignment name (env.update .ind (name x) d) = Function.update (assignment name env) x d := by
  funext y
  by_cases h : y = x
  · subst h
    simp [assignment, Env.update]
  · have h' : ¬ (name x = name y) := fun e => h (hname e).symm
    simp [assignment, Env.update, Function.update_of_ne h, h']
    rfl

variable (I : ∀ a, FirstOrderConstant L a → a.Sem M)
  (hf : ∀ {n} (f : L.Functions n) (xs : Fin n → M),
    Structure.funMap f xs = applyN n (I (Ty.arrows n .ind) (.fn f)) xs)
  (hr : ∀ {n} (R : L.Relations n) (xs : Fin n → M),
    Structure.RelMap R xs ↔ (applyN n (I (Ty.arrows n .prop) (.rel R)) xs).down)

include hf hr in
theorem eval_fold (hname : Function.Injective name)
    {s : FirstOrderLogic.PhraseSort} (φ : Closed (FirstOrderLogic.signature L Var) s) (env : Env M) :
    (foldTerm name φ).eval I env = toSem name s (FirstOrderLogic.denote M φ) env := by
  revert env
  refine Closed.induction (motive := fun s φ => ∀ env : Env M,
    (foldTerm name φ).eval I env = toSem name s (FirstOrderLogic.denote M φ) env) ?_ φ
  intro c args ih env
  cases c with
  | var x => rfl
  | func f =>
    change (appN _ (.const (.fn f)) fun i => foldTerm name (args i)).eval I env =
      Structure.funMap f fun i => FirstOrderLogic.denote M (args i) (assignment name env)
    refine (eval_appN I _ env _ _).trans ?_
    refine Eq.trans ?_ (hf f _).symm
    exact congrArg (applyN _ _) (funext fun i => ih i env)
  | rel R =>
    change (appN _ (.const (.rel R)) fun i => foldTerm name (args i)).eval I env =
      ⟨Structure.RelMap R fun i => FirstOrderLogic.denote M (args i) (assignment name env)⟩
    refine (eval_appN I _ env _ _).trans ?_
    refine (congrArg (applyN _ _) (funext fun i => ih i env)).trans ?_
    exact ULift.ext (propext (hr R _).symm)
  | equal =>
    change Term.eval I env (Term.eq (foldTerm name (args false)) (foldTerm name (args true))) = _
    exact congrArg ULift.up (congrArg₂ Eq (ih false env) (ih true env))
  | falsum => rfl
  | imp =>
    change Term.eval I env (Term.imp (foldTerm name (args false)) (foldTerm name (args true))) = _
    have h0 := congrArg ULift.down (ih false env)
    have h1 := congrArg ULift.down (ih true env)
    exact congrArg ULift.up (congrArg₂ (· → ·) h0 h1)
  | all x =>
    change Term.eval I env (Term.all .ind (name x) (foldTerm name (args ()))) = _
    refine congrArg ULift.up (propext (forall_congr' fun d => ?_))
    refine Iff.of_eq ((congrArg ULift.down (ih () (env.update .ind (name x) d))).trans ?_)
    exact congrArg (FirstOrderLogic.denote M (args ())) (assignment_update name hname env x d)
  | «axiom» => exact ih () env

open Classical in
/-- An environment that gives the variable named `name x` the value `v x` at type `ind`. -/
noncomputable def environment [Nonempty M] (v : Var → M) : Env M
  | .ind, n => if h : ∃ x, name x = n then v h.choose else Classical.choice ‹_›
  | a, _ => semDefault M a

open Classical in
theorem assignment_environment [Nonempty M] (hname : Function.Injective name) (v : Var → M) :
    assignment name (environment name v) = v := by
  funext x
  have h : ∃ y, name y = name x := ⟨x, rfl⟩
  change (if h : ∃ y, name y = name x then v h.choose else Classical.choice ‹_›) = v x
  simp only [h, ↓reduceDIte]
  exact congrArg v (hname h.choose_spec)


theorem entails_fold_iff (L : Language.{0, 0}) (Var : Type) (name : Var → ℕ)
    (hname : Function.Injective name) (T : Set (Closed (FirstOrderLogic.signature L Var) .«axiom»))
    (q : Closed (FirstOrderLogic.signature L Var) .formula) :
    (entailmentSystem.{0, 0} (FirstOrderConstant L)).Entails
        ((fun φ => (show Term (FirstOrderConstant L) .prop from foldTerm name φ)) '' T) (foldTerm name q) ↔
      (FirstOrderLogic.syntacticLogic L Var).Entails T q := by
  constructor
  · intro H M _ _ hT v
    have h := H M (structureInterpretation M) ?_ (environment name v)
    · have h' := (Iff.of_eq (congrArg ULift.down (eval_fold name (structureInterpretation M)
        (structureInterpretation_fn M) (structureInterpretation_rel M) hname q
        (environment name v)))).1 h
      simpa only [toSem, assignment_environment name hname] using h'
    · rintro _ ⟨φ, hφ, rfl⟩ env
      have := eval_fold name (structureInterpretation M) (structureInterpretation_fn M)
        (structureInterpretation_rel M) hname φ env
      exact (Iff.of_eq (congrArg ULift.down this)).2 (hT φ hφ _)
  · intro H D _ I hT env
    let _ := interpretationStructure I
    have hf : ∀ {n} (f : L.Functions n) (xs : Fin n → D),
        Structure.funMap f xs = applyN n (I (Ty.arrows n .ind) (.fn f)) xs := fun f xs => rfl
    have hr : ∀ {n} (R : L.Relations n) (xs : Fin n → D),
        Structure.RelMap R xs ↔ (applyN n (I (Ty.arrows n .prop) (.rel R)) xs).down :=
      fun R xs => Iff.rfl
    have hq := H D (fun φ hφ v => by
      have h := hT _ ⟨φ, hφ, rfl⟩ (environment name v)
      have h' := (Iff.of_eq (congrArg ULift.down (eval_fold name I hf hr hname φ _))).1 h
      simpa only [toSem, assignment_environment name hname] using h') (assignment name env)
    exact (Iff.of_eq (congrArg ULift.down (eval_fold name I hf hr hname q env))).2 hq

end semantics

end HigherOrder

/-- A function symbol or relation symbol applied to `n` terms becomes `n` applications of a constant. Variables of first-order logic become variables named by natural numbers through an injection, so `Var` is countable. The languages and domains are in universe 0 because the entailment of `HigherOrder.syntacticLogic` ranges over domains in `Type 0`. -/
noncomputable def HigherOrder.localOfFirstOrder (L : Language.{0, 0}) (Var : Type) [Countable Var] :
    LocalEmbedding (FirstOrderLogic.syntacticLogic L Var)
      (HigherOrder.syntacticLogic (HigherOrder.FirstOrderConstant L)) where
  translation := firstOrderTranslation L Var (Classical.choose (Countable.exists_injective_nat Var))
  onSort_sentence := rfl
  onSort_query := rfl
  isTheory_image _ _ := trivial
  entails_iff T q _ := by
    have hc : ∀ {s : FirstOrderLogic.PhraseSort} (φ : Closed (FirstOrderLogic.signature L Var) s),
        denote (((firstOrderTranslation L Var (Classical.choose (Countable.exists_injective_nat Var))).apply
          φ).castSort rfl) =
          toDenotation s (foldTerm (Classical.choose (Countable.exists_injective_nat Var)) φ) :=
      fun φ => by rw [Phrase.castSort_rfl]; exact denote_apply L Var _ φ
    refine Iff.trans (Iff.of_eq ?_)
      (entails_fold_iff L Var _ (Classical.choose_spec (Countable.exists_injective_nat Var)) T q)
    refine congrArg₂ (entailmentSystem.{0, 0} (FirstOrderConstant L)).Entails ?_ (hc q)
    exact (Set.image_image _ _ _).trans (Set.image_congr fun φ _ => hc φ)

end Cslib.Logic
