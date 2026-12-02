/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings
public import Mathlib.Data.Fintype.Order
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # FirstOrderLogic.isEmpty_localEmbedding_higherOrder

First-order logic is compact, by an ultraproduct over the finite subsets of a theory. Higher-order logic with standard semantics is not compact: the sentences "there are at least `n` individuals" entail "some injective function on the individuals is not surjective", and no finite part of them does.
-/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language Filter

universe u

namespace FirstOrderLogic

variable {L : Language.{u, u}} {Var : Type u}

/-- Łoś's theorem for named-variable first-order phrases. -/
private def LosStatement {α : Type u} (M : α → Type u) [∀ a, L.Structure (M a)] (U : Ultrafilter α) :
    (s : PhraseSort) → Closed (signature L Var) s → Prop
  | .term, t => ∀ x : Var → ∀ a, M a,
      denote ((U : Filter α).Product M) t (fun i => (x i : (U : Filter α).Product M)) =
        (fun a => denote (M a) t (fun i => x i a) : (U : Filter α).Product M)
  | .formula, φ => ∀ x : Var → ∀ a, M a,
      denote ((U : Filter α).Product M) φ (fun i => (x i : (U : Filter α).Product M)) ↔
        ∀ᶠ a in U, denote (M a) φ (fun i => x i a)
  | .«axiom», φ => ∀ x : Var → ∀ a, M a,
      denote ((U : Filter α).Product M) φ (fun i => (x i : (U : Filter α).Product M)) ↔
        ∀ᶠ a in U, denote (M a) φ (fun i => x i a)

open Classical in
private theorem los {α : Type u} (M : α → Type u) [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
    (U : Ultrafilter α) {s : PhraseSort} (φ : Closed (signature L Var) s) :
    LosStatement M U s φ := by
  refine Closed.induction (motive := fun s φ => LosStatement M U s φ) ?_ φ
  intro c args ih
  · cases c with
    | var x => intro v; rfl
    | func f =>
      intro x
      have h : ∀ i, denote ((U : Filter α).Product M) (args i) (fun j => (x j : (U : Filter α).Product M)) =
          (fun a => denote (M a) (args i) (fun j => x j a) : (U : Filter α).Product M) := fun i => ih i x
      show Structure.funMap f (fun i => denote ((U : Filter α).Product M) (args i) _) = _
      exact (congrArg (Structure.funMap f) (funext h)).trans (Ultraproduct.funMap_cast f _)
    | rel R =>
      intro x
      have h : ∀ i, denote ((U : Filter α).Product M) (args i) (fun j => (x j : (U : Filter α).Product M)) =
          (fun a => denote (M a) (args i) (fun j => x j a) : (U : Filter α).Product M) := fun i => ih i x
      show Structure.RelMap R (fun i => denote ((U : Filter α).Product M) (args i) _) ↔
        ∀ᶠ a in U, Structure.RelMap R (fun i => denote (M a) (args i) (fun j => x j a))
      exact (Iff.of_eq (congrArg (Structure.RelMap R) (funext h))).trans
        (relMap_quotient_mk' ((U : Filter α).productSetoid M) R _)
    | equal =>
      intro x
      have h₀ := ih false x
      have h₁ := ih true x
      show denote ((U : Filter α).Product M) (args false) _ = denote ((U : Filter α).Product M) (args true) _ ↔
        ∀ᶠ a in U, denote (M a) (args false) (fun j => x j a) = denote (M a) (args true) (fun j => x j a)
      exact (Iff.of_eq (congrArg₂ Eq h₀ h₁)).trans Quotient.eq''
    | falsum =>
      intro x
      show False ↔ ∀ᶠ a in (U : Filter α), False
      exact ⟨False.elim, fun h => eventually_const.1 h⟩
    | imp =>
      intro x
      have h₀ := ih false x
      have h₁ := ih true x
      show (denote ((U : Filter α).Product M) (args false) _ → denote ((U : Filter α).Product M) (args true) _) ↔
        ∀ᶠ a in U, (denote (M a) (args false) (fun j => x j a) → denote (M a) (args true) (fun j => x j a))
      exact (imp_congr h₀ h₁).trans Ultrafilter.eventually_imp.symm
    | «axiom» =>
      intro x
      exact ih () x
    | all y =>
      intro x
      have key : ∀ m : ∀ a, M a, Function.update (fun i => (x i : (U : Filter α).Product M)) y
          (m : (U : Filter α).Product M) = fun i => ((Function.update x y m i : ∀ a, M a) :
            (U : Filter α).Product M) := by
        intro m
        funext i
        by_cases hi : i = y
        · subst hi
          simp
        · simp [Function.update_of_ne hi]
      have key₂ : ∀ (m : ∀ a, M a) (a : α), (fun i => Function.update x y m i a) =
          Function.update (fun i => x i a) y (m a) := by
        intro m a
        funext i
        by_cases hi : i = y
        · subst hi
          simp
        · simp [Function.update_of_ne hi]
      have step : ∀ m : ∀ a, M a,
          denote ((U : Filter α).Product M) (args ()) (Function.update (fun i => (x i : (U : Filter α).Product M)) y
            (m : (U : Filter α).Product M)) ↔
            ∀ᶠ a in (U : Filter α), denote (M a) (args ()) (Function.update (fun i => x i a) y (m a)) := by
        intro m
        have := ih () (Function.update x y m)
        simp only [key₂] at this
        exact (Iff.of_eq (congrArg (denote ((U : Filter α).Product M) (args ())) (key m))).trans this
      show (∀ b : (U : Filter α).Product M, denote ((U : Filter α).Product M) (args ())
          (Function.update (fun i => (x i : (U : Filter α).Product M)) y b)) ↔
        ∀ᶠ a in (U : Filter α), ∀ b : M a, denote (M a) (args ()) (Function.update (fun i => x i a) y b)
      constructor
      · intro h
        by_contra hne
        have hev : ∀ᶠ a in (U : Filter α), ¬ ∀ b : M a, denote (M a) (args ()) (Function.update (fun i => x i a) y b) :=
          Ultrafilter.eventually_not.2 hne
        classical
        let m : ∀ a, M a := fun a => Classical.epsilon fun b : M a =>
          ¬ denote (M a) (args ()) (Function.update (fun i => x i a) y b)
        have h₁ := (step m).1 (h _)
        have h₂ : ∀ᶠ a in (U : Filter α), ¬ denote (M a) (args ()) (Function.update (fun i => x i a) y (m a)) :=
          hev.mono fun a ha => Classical.epsilon_spec (not_forall.1 ha)
        exact eventually_const.1 (h₁.and h₂ |>.mono fun a ha => ha.2 ha.1)
      · intro h b
        induction b using Quotient.inductionOn' with
        | _ m => exact (step m).2 (h.mono fun a ha => ha (m a))

open Classical in
/-- First-order logic is compact. -/
private theorem compact (L : Language.{u, u}) (Var : Type u) : (syntacticLogic L Var).Compact := by
  intro T q _ hE
  by_contra hne
  let img : Finset T → Set (Closed (syntacticLogic L Var).signature (syntacticLogic L Var).sentence) :=
    fun F => ((F.image Subtype.val : Finset _) : Set _)
  have hF : ∀ F : Finset T, ∃ (M : Type u) (_ : L.Structure M) (_ : Nonempty M),
      (∀ φ ∈ img F, ∀ v, denote (s := .«axiom») M φ v) ∧ ∃ v, ¬ denote (s := .formula) M q v := by
    intro F
    by_contra hF
    refine hne ⟨img F, fun φ hφ => ?_, Finset.finite_toSet _, trivial, fun M _ _ hM v => ?_⟩
    · obtain ⟨⟨_, h⟩, -, rfl⟩ := Finset.mem_image.1 hφ
      exact h
    · by_contra hv
      exact hF ⟨M, inferInstance, inferInstance, hM, v, hv⟩
  choose M inst ne hM v hv using hF
  let _ : ∀ F, L.Structure (M F) := inst
  have _ : ∀ F, Nonempty (M F) := ne
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset T))
  have hT : ∀ φ ∈ T, ∀ v : Var → (U : Filter (Finset T)).Product M,
      denote (s := .«axiom») ((U : Filter (Finset T)).Product M) φ v := by
    intro φ hφ v
    choose x hx using fun i => Quotient.exists_rep (v i)
    have hv' : v = fun i => (x i : (U : Filter (Finset T)).Product M) := funext fun i => (hx i).symm
    rw [hv']
    refine (los M U (s := .«axiom») φ x).2 ?_
    have hev : ∀ᶠ F in (U : Filter (Finset T)), ({⟨φ, hφ⟩} : Finset T) ≤ F := hU (eventually_ge_atTop _)
    refine hev.mono fun F hF => ?_
    refine (hM F) φ ?_ _
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨φ, hφ⟩, Finset.singleton_subset_iff.1 hF, rfl⟩)
  have hq := hE ((U : Filter (Finset T)).Product M) hT
  have := (los M U (s := .formula) q (fun i F => v F i)).1 (hq _)
  exact eventually_const.1 (this.mono fun F h => hv F h)

end FirstOrderLogic

namespace HigherOrder

variable {C : Ty → Type u}

/-- Negation. -/
private def Term.neg (p : Term C .prop) : Term C .prop := .imp p .bot

/-- `p₁ → … → pₙ → q`. -/
private def Term.impAll : List (Term C .prop) → Term C .prop → Term C .prop
  | [], q => q
  | p :: ps, q => .imp p (impAll ps q)

/-- Over the variables named `0, …, k - 1`: there are `n` further elements, distinct from each other and from them. -/
private def Term.distinctExists : ℕ → ℕ → Term C .prop
  | 0, _ => Term.neg .bot
  | n + 1, k =>
    Term.neg (.all .ind k (Term.impAll
      ((List.range k).map fun i => Term.neg (.eq (.var i : Term C .ind) (.var k)))
      (Term.neg (distinctExists n (k + 1)))))

/-- Every injective function on the individuals is surjective, negated. -/
private def Term.dedekindInfinite : Term C .prop :=
  let f : Term C (.arrow .ind .ind) := .var 0
  let x : Term C .ind := .var 1
  let y : Term C .ind := .var 2
  Term.neg (.all (.arrow .ind .ind) 0
    (.imp (.all .ind 1 (.all .ind 2 (.imp (.eq (.app f x) (.app f y)) (.eq x y))))
      (.all .ind 1 (Term.neg (.all .ind 2 (Term.neg (.eq (.app f y) x)))))))

variable {D : Type} (I : ∀ a, C a → a.Sem D)

private theorem eval_neg (env : Env D) (p : Term C .prop) :
    ((Term.neg p).eval I env).down ↔ ¬ (p.eval I env).down := Iff.rfl

private theorem eval_impAll (env : Env D) (ps : List (Term C .prop)) (q : Term C .prop) :
    ((Term.impAll ps q).eval I env).down ↔ ((∀ p ∈ ps, (p.eval I env).down) → (q.eval I env).down) := by
  induction ps with
  | nil => simp [Term.impAll]
  | cons p ps ih =>
    simp only [Term.impAll, Term.eval, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    tauto

private theorem update_ind_ind (env : Env D) (k : ℕ) (d : Ty.Sem D .ind) (i : ℕ) :
    env.update .ind k d .ind i = if i = k then d else env .ind i := by
  by_cases h : i = k
  · subst h
    simp [Env.update]
  · have h' : ¬ k = i := fun e => h e.symm
    simp [Env.update, h, h']

private theorem eval_distinctExists_succ (env : Env D) (n k : ℕ) :
    ((Term.distinctExists (C := C) (n + 1) k).eval I env).down ↔
      ∃ d : D, (∀ i < k, env .ind i ≠ d) ∧
        ((Term.distinctExists (C := C) n (k + 1)).eval I (env.update .ind k d)).down := by
  simp only [Term.distinctExists, eval_neg, Term.eval, eval_impAll, List.forall_mem_map, List.mem_range]
  simp only [not_forall, exists_prop, not_not]
  refine exists_congr fun d => and_congr (forall_congr' fun j => forall_congr' fun hj => ?_) Iff.rfl
  rw [update_ind_ind, update_ind_ind]
  simp [hj.ne, ne_eq, eq_comm]


/-- The values of the individual variables. -/
private def Env.individual (env : Env D) (i : ℕ) : D := env .ind i

open Classical in
private theorem update_ind_fun (env : Env D) (k : ℕ) (d : D) :
    (env.update .ind k d).individual = Function.update env.individual k d := by
  funext i
  refine (update_ind_ind env k d i).trans ?_
  by_cases h : i = k
  · subst h
    simp
    rfl
  · simp [h, Env.individual]

private theorem injOn_update {g : ℕ → D} {k : ℕ} {d : D} (hg : Set.InjOn g (Set.Iio k)) (hd : ∀ i < k, g i ≠ d) :
    Set.InjOn (Function.update g k d) (Set.Iio (k + 1)) := by
  classical
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  by_cases hik : i = k <;> by_cases hjk : j = k
  · rw [hik, hjk]
  · subst hik
    rw [Function.update_self, Function.update_of_ne hjk] at hij
    exact absurd hij.symm (hd j (by omega))
  · subst hjk
    rw [Function.update_self, Function.update_of_ne hik] at hij
    exact absurd hij (hd i (by omega))
  · rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hij
    exact hg (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) hij

private theorem exists_finset_card (n : ℕ) :
    ∀ (env : Env D) (k : ℕ), Set.InjOn env.individual (Set.Iio k) →
      ((Term.distinctExists (C := C) n k).eval I env).down → ∃ s : Finset D, s.card = n + k := by
  classical
  induction n with
  | zero =>
    intro env k hinj _
    refine ⟨(Finset.range k).image env.individual, ?_⟩
    rw [Finset.card_image_of_injOn (by rw [Finset.coe_range]; exact hinj), Finset.card_range]
    omega
  | succ n ih =>
    intro env k hinj h
    obtain ⟨d, hd, h'⟩ := (eval_distinctExists_succ I env n k).1 h
    obtain ⟨s, hs⟩ := ih (env.update .ind k d) (k + 1) (by
      rw [update_ind_fun]
      exact injOn_update hinj hd) h'
    exact ⟨s, by omega⟩

private theorem eval_of_card [Fintype D] (n : ℕ) :
    ∀ (env : Env D) (k : ℕ), Set.InjOn env.individual (Set.Iio k) → n + k ≤ Fintype.card D →
      ((Term.distinctExists (C := C) n k).eval I env).down := by
  classical
  induction n with
  | zero => intro env k _ _; exact fun h => h
  | succ n ih =>
    intro env k hinj hcard
    have h₁ : ((Finset.range k).image env.individual).card ≤ k := Finset.card_image_le.trans (by simp)
    have h₂ : (Finset.univ : Finset D).card = Fintype.card D := Finset.card_univ
    obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := (Finset.range k).image env.individual) (t := (Finset.univ : Finset D)) (by omega)
    refine (eval_distinctExists_succ I env n k).2 ⟨d, fun i hi e => hd (Finset.mem_image.2 ⟨i, by simpa using hi, e⟩), ?_⟩
    refine ih _ (k + 1) ?_ (by omega)
    rw [update_ind_fun]
    exact injOn_update hinj fun i hi e => hd (Finset.mem_image.2 ⟨i, by simpa using hi, e⟩)

private theorem eval_dedekindInfinite (env : Env D) :
    ((Term.dedekindInfinite (C := C)).eval I env).down ↔ ∃ f : D → D, Function.Injective f ∧ ¬ Function.Surjective f := by
  simp [Term.dedekindInfinite, Term.neg, Term.eval, Env.update]
  simp only [Function.Surjective, not_forall, not_exists]
  exact Iff.rfl

private theorem exists_injective_not_surjective (E : Type) [Infinite E] :
    ∃ f : E → E, Function.Injective f ∧ ¬ Function.Surjective f := by
  classical
  let e := Infinite.natEmbedding E
  refine ⟨Function.extend e (fun n => e (n + 1)) id, ?_, ?_⟩
  · intro a b hab
    by_cases ha : ∃ n, e n = a <;> by_cases hb : ∃ m, e m = b
    · obtain ⟨n, rfl⟩ := ha
      obtain ⟨m, rfl⟩ := hb
      rw [e.injective.extend_apply, e.injective.extend_apply] at hab
      have : n = m := by have := e.injective hab; omega
      rw [this]
    · obtain ⟨n, rfl⟩ := ha
      rw [e.injective.extend_apply, Function.extend_apply' _ _ _ hb] at hab
      exact absurd ⟨n + 1, hab⟩ hb
    · obtain ⟨m, rfl⟩ := hb
      rw [e.injective.extend_apply, Function.extend_apply' _ _ _ ha] at hab
      exact absurd ⟨m + 1, hab.symm⟩ ha
    · rw [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hb] at hab
      exact hab
  · intro hsurj
    obtain ⟨d, hd⟩ := hsurj (e 0)
    by_cases hdr : ∃ n, e n = d
    · obtain ⟨n, rfl⟩ := hdr
      rw [e.injective.extend_apply] at hd
      have := e.injective hd
      omega
    · rw [Function.extend_apply' _ _ _ hdr] at hd
      exact hdr ⟨0, hd.symm⟩

private theorem Ty.sem_nonempty (E : Type) [Nonempty E] : ∀ a : Ty, Nonempty (a.Sem E)
  | .ind => ‹Nonempty E›
  | .prop => ⟨⟨True⟩⟩
  | .arrow _ b => have := Ty.sem_nonempty E b; ⟨fun _ => Classical.choice this⟩

private theorem eval_denote_quote_axiom (env : Env D) (t : Term C .prop) :
    (Term.eval I env (denote (quote .«axiom» t) : Term C .prop)).down ↔ (t.eval I env).down :=
  Iff.of_eq (congrArg (fun t : Term C .prop => (t.eval I env).down) (denote_quote .«axiom» t))

/-- Higher-order logic with standard semantics is not compact. -/
private theorem not_compact (C : Ty → Type u) : ¬ (syntacticLogic C).Compact := by
  intro hc
  let T : Set (Closed (signature C) .«axiom») := Set.range fun n => quote .«axiom» (Term.distinctExists (C := C) n 0)
  have hinj : ∀ {E : Type} (env : Env E), Set.InjOn env.individual (Set.Iio 0) := by
    intro E env i hi
    simp at hi
  obtain ⟨F, hFT, hFfin, -, hFq⟩ := hc T (quoteTy (Term.dedekindInfinite (C := C))) trivial (by
    intro E _ I hT env
    show ((Term.eval I env (denote (quoteTy (Term.dedekindInfinite (C := C))))).down)
    rw [denote_quoteTy, eval_dedekindInfinite]
    have hE : Infinite E := by
      by_contra hfin
      have : Finite E := not_infinite_iff_finite.1 hfin
      have := Fintype.ofFinite E
      have h := hT _ ⟨quote .«axiom» (Term.distinctExists (C := C) (Fintype.card E + 1) 0), ⟨_, rfl⟩, rfl⟩ env
      replace h := (eval_denote_quote_axiom I env _).1 h
      obtain ⟨s, hs⟩ := exists_finset_card I (Fintype.card E + 1) env 0 (hinj env) h
      have := Finset.card_le_univ s
      omega
    exact exists_injective_not_surjective E)
  have hFT' : ∀ φ : F, ∃ n, quote .«axiom» (Term.distinctExists (C := C) n 0) = φ.1 := fun φ => hFT φ.2
  choose g hg using hFT'
  have := hFfin.to_subtype
  obtain ⟨N, hN⟩ := Finite.bddAbove_range g
  have hne : Nonempty (Fin (N + 1)) := ⟨0⟩
  have hI := Ty.sem_nonempty (Fin (N + 1))
  let I : ∀ a, C a → a.Sem (Fin (N + 1)) := fun a _ => Classical.choice (hI a)
  have key := hFq (Fin (N + 1)) I (by
    rintro _ ⟨φ, hφ, rfl⟩ env
    have e := hg ⟨φ, hφ⟩
    simp only at e
    rw [← e]
    refine (eval_denote_quote_axiom I env _).2 ?_
    exact eval_of_card I _ env 0 (hinj env) (by have := hN (Set.mem_range_self (⟨φ, hφ⟩ : F)); simp; omega))
    (fun a _ => Classical.choice (hI a))
  change (Term.eval I _ (denote (quoteTy (Term.dedekindInfinite (C := C))))).down at key
  rw [denote_quoteTy, eval_dedekindInfinite] at key
  obtain ⟨f, hf, hnf⟩ := key
  exact hnf (Finite.injective_iff_surjective.1 hf)

end HigherOrder

/-- Higher-order logic with standard semantics is not compact, and first-order logic is. -/
theorem FirstOrderLogic.isEmpty_localEmbedding_higherOrder (L : Language.{u, u}) (Var : Type u)
    (C : HigherOrder.Ty → Type u) :
    IsEmpty (LocalEmbedding (HigherOrder.syntacticLogic C)
      (FirstOrderLogic.syntacticLogic L Var)) :=
  ⟨fun e => HigherOrder.not_compact C
    (e.compact (fun _ _ _ _ _ => trivial) (FirstOrderLogic.compact L Var))⟩

end Cslib.Logic
