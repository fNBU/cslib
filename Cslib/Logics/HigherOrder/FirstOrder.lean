/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.FirstOrder.Consequence
public import Cslib.Logics.HigherOrder.Basic

/-! # First-order logic embeds in higher-order logic

A function symbol of arity `n` becomes a constant of type `ind → … → ind → ind`, and a relation symbol a constant of type `ind → … → ind → prop`. Bound variable `i` of a first-order formula becomes the variable named `i` at type `ind`.

## Main definitions

- `FirstOrderConstant` : the signature of a first-order language.
- `ofTerm`, `ofFormula` : the translation.
- `ofFirstOrder` : the embedding.
-/

@[expose] public section

namespace Cslib.Logic.HigherOrder

open FirstOrder FirstOrder.Language

universe u v

/-- The constants of a first-order language, with their simple types. -/
inductive FirstOrderConstant (L : Language.{u, v}) : Ty → Type (max u v) where
  /-- A function symbol. -/
  | fn {n : ℕ} (f : L.Functions n) : FirstOrderConstant L (Ty.arrows n .ind)
  /-- A relation symbol. -/
  | rel {n : ℕ} (R : L.Relations n) : FirstOrderConstant L (Ty.arrows n .prop)

variable {L : Language.{u, v}}

/-- Apply a term of type `ind → … → ind → b` to `n` arguments. -/
def appN {C : Ty → Type*} : (n : ℕ) → {b : Ty} → Term C (Ty.arrows n b) →
    (Fin n → Term C .ind) → Term C b
  | 0, _, f, _ => f
  | n + 1, _, f, ts => appN n (.app f (ts 0)) fun i => ts i.succ

/-- A first-order term with bound variables `Fin n` as a term of type `ind`. -/
def ofTerm {n : ℕ} : L.Term (Empty ⊕ Fin n) → Term (FirstOrderConstant L) .ind
  | .var (.inl e) => e.elim
  | .var (.inr i) => .var i
  | .func f ts => appN _ (.const (.fn f)) fun i => ofTerm (ts i)

/-- A first-order formula with bound variables `Fin n` and no free variables as a term of type `prop`. The quantifier of a formula with `n` bound variables binds the variable named `n`. -/
def ofFormula : {n : ℕ} → L.BoundedFormula Empty n → Term (FirstOrderConstant L) .prop
  | _, .falsum => .bot
  | _, .equal s t => .eq (ofTerm s) (ofTerm t)
  | _, .rel R ts => appN _ (.const (.rel R)) fun i => ofTerm (ts i)
  | _, .imp p q => .imp (ofFormula p) (ofFormula q)
  | n, .all p => .all .ind n (ofFormula p)

/-- Apply a curried value of type `ind → … → ind → b` to `n` arguments. -/
def applyN {D : Type*} : (n : ℕ) → {b : Ty} → (Ty.arrows n b).Sem D →
    (Fin n → D) → b.Sem D
  | 0, _, f, _ => f
  | n + 1, _, f, xs => applyN n (f (xs 0)) fun i => xs i.succ

/-- Curry a function of `n` arguments. -/
def curryN {D : Type*} : (n : ℕ) → {b : Ty} → ((Fin n → D) → b.Sem D) →
    (Ty.arrows n b).Sem D
  | 0, _, g => g Fin.elim0
  | n + 1, _, g => fun d => curryN n fun xs => g (Fin.cons d xs)

theorem applyN_curryN {D : Type*} : ∀ (n : ℕ) {b : Ty} (g : (Fin n → D) → b.Sem D)
    (xs : Fin n → D), applyN n (curryN n g) xs = g xs
  | 0, _, g, xs => by
    simp only [applyN, curryN]; congr 1; exact funext fun i => i.elim0
  | n + 1, _, g, xs => by
    simp only [applyN, curryN]
    rw [applyN_curryN n]
    congr 1
    exact Fin.cons_self_tail xs

theorem eval_appN {C : Ty → Type*} {D : Type*} (I : ∀ a, C a → a.Sem D) :
    ∀ (n : ℕ) {b : Ty} (env : Env D) (f : Term C (Ty.arrows n b)) (ts : Fin n → Term C .ind),
    (appN n f ts).eval I env = applyN n (f.eval I env) fun i => (ts i).eval I env
  | 0, _, _, _, _ => rfl
  | n + 1, _, env, f, ts => by
    simp only [appN, applyN]
    exact eval_appN I n env (.app f (ts 0)) fun i => ts i.succ

theorem update_ind {D : Type*} (env : Env D) (x y : ℕ) (d : D) :
    (env.update .ind x d) .ind y = if x = y then d else env .ind y := by
  unfold Env.update
  by_cases h : x = y
  · subst h; simp; rfl
  · simp [h]

section
variable {M : Type*} [L.Structure M] (I : ∀ a, FirstOrderConstant L a → a.Sem M)
  (hf : ∀ {n} (f : L.Functions n) (xs : Fin n → M),
    Structure.funMap f xs = applyN n (I (Ty.arrows n .ind) (.fn f)) xs)
  (hr : ∀ {n} (R : L.Relations n) (xs : Fin n → M),
    Structure.RelMap R xs ↔ (applyN n (I (Ty.arrows n .prop) (.rel R)) xs).down)

include hf in
theorem eval_ofTerm {n : ℕ} (e : Empty → M) (xs : Fin n → M) (env : Env M)
    (h : ∀ i : Fin n, env .ind i = xs i) :
    ∀ t : L.Term (Empty ⊕ Fin n), (ofTerm t).eval I env = t.realize (Sum.elim e xs)
  | .var (.inl a) => a.elim
  | .var (.inr i) => h i
  | .func f ts => by
    simp only [ofTerm, eval_appN, Term.eval, Term.realize]
    rw [hf]
    congr 1
    exact funext fun i => eval_ofTerm e xs env h (ts i)

include hf hr in
theorem eval_ofFormula : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (e : Empty → M)
    (xs : Fin n → M) (env : Env M) (_ : ∀ i : Fin n, env .ind i = xs i),
    ((ofFormula φ).eval I env).down ↔ φ.Realize e xs
  | _, .falsum, e, xs, env, h => by simp [ofFormula, Term.eval, BoundedFormula.Realize]
  | _, .equal s t, e, xs, env, h => by
    simp only [ofFormula, Term.eval, BoundedFormula.Realize]
    rw [eval_ofTerm I hf e xs env h s, eval_ofTerm I hf e xs env h t]
    exact Iff.rfl
  | _, .rel R ts, e, xs, env, h => by
    simp only [ofFormula, eval_appN, Term.eval, BoundedFormula.Realize]
    rw [hr]
    have : (fun i => (ofTerm (ts i)).eval I env) = fun i => (ts i).realize (Sum.elim e xs) :=
      funext fun i => eval_ofTerm I hf e xs env h (ts i)
    rw [this]
  | _, .imp p q, e, xs, env, h => by
    simp only [ofFormula, Term.eval, BoundedFormula.Realize]
    rw [eval_ofFormula p e xs env h, eval_ofFormula q e xs env h]
  | n, .all p, e, xs, env, h => by
    simp only [ofFormula, Term.eval, BoundedFormula.Realize]
    refine forall_congr' fun d => ?_
    refine eval_ofFormula p e (Fin.snoc xs (d : M)) _ ?_
    intro i
    refine (update_ind env n i (d : M)).trans ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last]
      exact (Fin.snoc_last (α := fun _ => M) (d : M) xs).symm
    · have hj : n ≠ (j.castSucc : ℕ) := j.isLt.ne'
      exact (ite_eq_right hj).trans <|
        (h j).trans (Fin.snoc_castSucc (α := fun _ => M) (d : M) xs j).symm
end

/-- The interpretation of the constants of `L` in a structure. -/
def structureInterpretation (M : Type*) [L.Structure M] :
    ∀ a, FirstOrderConstant L a → a.Sem M
  | _, .fn f => curryN _ (Structure.funMap f)
  | _, .rel R => curryN _ fun xs => ⟨Structure.RelMap R xs⟩

theorem structureInterpretation_fn (M : Type*) [L.Structure M] {n : ℕ} (f : L.Functions n)
    (xs : Fin n → M) :
    Structure.funMap f xs = applyN n (structureInterpretation M (Ty.arrows n .ind) (.fn f)) xs :=
  (applyN_curryN (D := M) (b := .ind) n (fun ys : Fin n → M => (Structure.funMap f ys : M)) xs).symm

theorem structureInterpretation_rel (M : Type*) [L.Structure M] {n : ℕ} (R : L.Relations n)
    (xs : Fin n → M) :
    Structure.RelMap R xs ↔
      (applyN n (structureInterpretation M (Ty.arrows n .prop) (.rel R)) xs).down :=
  Iff.of_eq (congrArg ULift.down (applyN_curryN (b := .prop) n
    (fun xs => ⟨Structure.RelMap R xs⟩) xs)).symm

/-- A value at every type. -/
noncomputable def semDefault (D : Type*) [Nonempty D] : (a : Ty) → a.Sem D
  | .ind => Classical.choice ‹_›
  | .prop => ⟨False⟩
  | .arrow _ b => fun _ => semDefault D b

/-- The structure on `D` induced by an interpretation of the constants of `L`. -/
@[instance_reducible]
def interpretationStructure {D : Type*} (I : ∀ a, FirstOrderConstant L a → a.Sem D) :
    L.Structure D where
  funMap f xs := applyN _ (I _ (.fn f)) xs
  RelMap R xs := (applyN _ (I _ (.rel R)) xs).down

theorem entails_ofFormula_iff (T : L.Theory) (φ : L.Sentence) :
    (entailmentSystem.{max u v, max u v} (FirstOrderConstant L)).Entails (ofFormula '' T)
      (ofFormula φ) ↔ T ⊨ᵇ φ := by
    constructor
    · intro H M e xs
      have h := H M.Carrier (structureInterpretation M.Carrier) ?_ (fun a _ => semDefault _ a)
      · exact (eval_ofFormula (structureInterpretation M.Carrier)
          (structureInterpretation_fn _) (structureInterpretation_rel _)
          φ e xs _ (fun i => i.elim0)).1 h
      · rintro _ ⟨ψ, hψ, rfl⟩ env
        exact (eval_ofFormula (structureInterpretation M.Carrier)
          (structureInterpretation_fn _) (structureInterpretation_rel _)
          ψ default default _ (fun i => i.elim0)).2 (M.is_model.realize_of_mem ψ hψ)
    · intro H D _ I hT env
      let _ := interpretationStructure I
      have hM : D ⊨ T := ⟨fun ψ hψ => (eval_ofFormula I (fun f xs => rfl) (fun R xs => Iff.rfl)
        ψ default default env (fun i => i.elim0)).1 (hT _ ⟨ψ, hψ, rfl⟩ env)⟩
      exact (eval_ofFormula I (fun f xs => rfl) (fun R xs => Iff.rfl)
        φ default default env (fun i => i.elim0)).2 (H (Theory.ModelType.of T D) default default)

/-- First-order logic over `L` embeds in higher-order logic over the constants of `L`. -/
def ofFirstOrder (L : Language.{u, v}) :
    (firstOrderEntailmentSystem L).ConservativeTranslation
      (entailmentSystem.{max u v, max u v} (FirstOrderConstant L)) where
  onTheory T := ofFormula '' T
  onQuery := ofFormula
  entails_iff T φ := entails_ofFormula_iff T φ

end Cslib.Logic.HigherOrder
