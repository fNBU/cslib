/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.LocalEmbeddings

/-! # Equational.isEmpty_localEmbedding_hornEquality -/

@[expose] public section

namespace Cslib.Logic

open FirstOrder FirstOrder.Language

universe u

namespace HornEqualityToEquational

open Equational (PhraseSort Constructor)

variable {L : Language.{u, u}} {Var : Type u}


/-- A phrase of term sort has the same filling whatever fills holes of other sorts, when it has no holes of term sort. -/
theorem bind_term_irrelevant {H H' : (Equational.signature L Var).Sorts → Type} (hH : IsEmpty (H PhraseSort.term))
    {s : PhraseSort} (P : Phrase (Equational.signature L Var) H s) (hs : s = PhraseSort.term)
    (f g : ∀ t, H t → Phrase (Equational.signature L Var) H' t) : P.bind f = P.bind g := by
  revert hs
  refine Phrase.rec (motive := fun s P => s = PhraseSort.term → P.bind f = P.bind g) ?_ ?_ P
  · intro s h hs
    subst hs
    exact (hH.false h).elim
  intro c args ih hs
  cases c with
  | var x =>
    show Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind f) =
      Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind g)
    congr 1
    funext p
    exact p.elim
  | func _ =>
    show Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind f) =
      Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind g)
    congr 1
    funext i
    exact ih i rfl
  | equation => exact absurd hs (by intro h; cases h)
  | «axiom» => exact absurd hs (by intro h; cases h)

/-- A phrase of equation sort whose holes are not of term sort is a hole, or it ignores what fills its holes. -/
theorem classify_equation {H : (Equational.signature L Var).Sorts → Type} (hT : IsEmpty (H PhraseSort.term))
    {s : PhraseSort} (P : Phrase (Equational.signature L Var) H s) (hs : s = PhraseSort.equation) :
    (∃ h : H PhraseSort.equation, ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind F = (F PhraseSort.equation h).castSort hs.symm) ∨
    ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F G : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind F = P.bind G := by
  revert hs
  refine Phrase.rec (motive := fun s P => ∀ hs : s = PhraseSort.equation,
      (∃ h : H PhraseSort.equation, ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind F = (F PhraseSort.equation h).castSort hs.symm) ∨
    ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F G : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind F = P.bind G) ?_ ?_ P
  · intro s h hs
    subst hs
    exact .inl ⟨h, fun _ _ => rfl⟩
  intro c targs _ hs
  cases c with
  | var _ => exact absurd hs (by intro h; cases h)
  | func _ => exact absurd hs (by intro h; cases h)
  | «axiom» => exact absurd hs (by intro h; cases h)
  | equation =>
    refine .inr fun H' F G => ?_
    show Phrase.con (S := Equational.signature L Var) _ _ = Phrase.con (S := Equational.signature L Var) _ _
    congr 1
    funext b
    exact bind_term_irrelevant hT (targs b) rfl F G

/-- A template of sort axiom with no holes of term or axiom sort is an axiom asserting one hole, or it ignores what fills its holes. -/
theorem classify_axiom {H : (Equational.signature L Var).Sorts → Type} (hT : IsEmpty (H PhraseSort.term))
    (hA : IsEmpty (H PhraseSort.axiom)) {s : PhraseSort} (P : Phrase (Equational.signature L Var) H s)
    (hs : s = PhraseSort.axiom) :
    (∃ h : H PhraseSort.equation, ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F : ∀ t, H t → Phrase (Equational.signature L Var) H' t),
      P.bind F = (Phrase.con (S := Equational.signature L Var) Constructor.axiom
        fun _ => F PhraseSort.equation h).castSort hs.symm) ∨
    ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F G : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind F = P.bind G := by
  revert hs
  refine Phrase.rec (motive := fun s P => ∀ hs : s = PhraseSort.axiom,
      (∃ h : H PhraseSort.equation, ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F : ∀ t, H t → Phrase (Equational.signature L Var) H' t),
      P.bind F = (Phrase.con (S := Equational.signature L Var) Constructor.axiom
        fun _ => F PhraseSort.equation h).castSort hs.symm) ∨
    ∀ (H' : (Equational.signature L Var).Sorts → Type)
      (F G : ∀ t, H t → Phrase (Equational.signature L Var) H' t), P.bind F = P.bind G) ?_ ?_ P
  · intro s h hs
    subst hs
    exact (hA.false h).elim
  intro c args _ hs
  cases c with
  | var _ => exact absurd hs (by intro h; cases h)
  | func _ => exact absurd hs (by intro h; cases h)
  | equation => exact absurd hs (by intro h; cases h)
  | «axiom» =>
    have hargs : args = fun _ => args (show Fin 1 from 0) := funext fun i => by
      obtain rfl : i = (show Fin 1 from 0) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    rcases classify_equation hT (args (show Fin 1 from 0)) rfl with ⟨h, hh⟩ | hc
    · refine .inl ⟨h, fun H' F => ?_⟩
      show Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind F) = _
      rw [hargs]
      exact congrArg (Phrase.con (S := Equational.signature L Var) Constructor.axiom)
        (funext fun _ => hh H' F)
    · refine .inr fun H' F G => ?_
      show Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind F) =
        Phrase.con (S := Equational.signature L Var) _ (fun p => (args p).bind G)
      rw [hargs]
      exact congrArg (Phrase.con (S := Equational.signature L Var) Constructor.axiom)
        (funext fun _ => hc H' F G)

/-- The rule with head `h` and the single body atom `b`. -/
def mkRule (h b : Closed (HornEquality.signature L Var) .atom) : Closed (HornEquality.signature L Var) .rule :=
  Phrase.con (S := HornEquality.signature L Var) (HornEquality.Constructor.rule 1) fun p =>
    match p with
    | none => h
    | some _ => b

/-- The translation of a rule with one body atom depends only on its head, or only on its body. -/
theorem onSentence_mkRule_dependence
    (e : LocalEmbedding (HornEquality.syntacticLogic L Var) (Equational.syntacticLogic L Var)) :
    (∀ h b h' b', h = h' → e.onSentence (mkRule h b) = e.onSentence (mkRule h' b')) ∨
    (∀ h b h' b', b = b' → e.onSentence (mkRule h b) = e.onSentence (mkRule h' b')) := by
  have hq : e.translation.onSort HornEquality.PhraseSort.atom = PhraseSort.equation := e.onSort_query
  let c : (HornEquality.signature L Var).Constructor := HornEquality.Constructor.rule 1
  let P := (e.translation.template c).castSort e.onSort_sentence
  have hform : ∀ h b, e.onSentence (mkRule h b) =
      P.bind fun _ i => (e.translation.apply
        (match i.1 with | none => h | some _ => b)).castSort i.2 := fun h b =>
    (Phrase.bind_castSort _ _ _).symm
  have hno : ∀ t, t ≠ PhraseSort.equation →
      IsEmpty {p : (HornEquality.signature L Var).Position c //
        e.translation.onSort ((HornEquality.signature L Var).argSort c p) = t} := fun t ht =>
    ⟨fun ⟨p, hp⟩ => ht (hp.symm.trans hq)⟩
  rcases classify_axiom (hno PhraseSort.term (by intro h; cases h)) (hno PhraseSort.axiom (by intro h; cases h))
    P rfl with ⟨⟨p, hp⟩, hh⟩ | hc
  · cases p with
    | none =>
      refine .inl fun h b h' b' hh' => ?_
      subst hh'
      rw [hform, hform]
      refine (hh _ _).trans (Eq.trans ?_ (hh _ _).symm)
      rfl
    | some i =>
      refine .inr fun h b h' b' hb => ?_
      subst hb
      rw [hform, hform]
      refine (hh _ _).trans (Eq.trans ?_ (hh _ _).symm)
      rfl
  · refine .inl fun h b h' b' _ => ?_
    rw [hform, hform]
    exact hc _ _ _

/-- Two sentences with the same translation are entailed by the same queries when taken as one-rule theories. -/
theorem entails_singleton_iff_of_onSentence_eq
    (e : LocalEmbedding (HornEquality.syntacticLogic L Var) (Equational.syntacticLogic L Var))
    {φ ψ : Closed (HornEquality.signature L Var) .rule} (h : e.onSentence φ = e.onSentence ψ)
    (q : Closed (HornEquality.signature L Var) .atom) :
    (HornEquality.syntacticLogic L Var).Entails {φ} q ↔ (HornEquality.syntacticLogic L Var).Entails {ψ} q := by
  rw [← e.entails_iff {φ} q trivial, ← e.entails_iff {ψ} q trivial]
  change (Equational.syntacticLogic L Var).Entails (e.onSentence '' {φ}) (e.onQuery q) ↔
    (Equational.syntacticLogic L Var).Entails (e.onSentence '' {ψ}) (e.onQuery q)
  exact Iff.of_eq (congrArg (fun T => (Equational.syntacticLogic L Var).Entails T (e.onQuery q))
    (Set.image_singleton.trans (congrArg _ h |>.trans Set.image_singleton.symm)))

/-- The structure on one point in which every relation is empty. -/
@[instance_reducible] def emptyRelations (L : Language.{u, u}) : L.Structure PUnit.{u + 1} where
  funMap _ _ := PUnit.unit
  RelMap _ _ := False

/-- The atom `R(x, …, x)`. -/
def relAtom {n : ℕ} (R : L.Relations n) (x : Var) : Closed (HornEquality.signature L Var) .atom :=
  HornEquality.quoteAtom (.rel R fun _ => .var x)

/-- The atom `x = x`. -/
def selfEquation (x : Var) : Closed (HornEquality.signature L Var) .atom :=
  HornEquality.quoteAtom (.eq (.var x) (.var x))

theorem entails_relAtom_selfEquation {n : ℕ} (R : L.Relations n) (x : Var) :
    (HornEquality.syntacticLogic L Var).Entails {mkRule (relAtom R x) (selfEquation x)} (relAtom R x) := by
  intro M _ _ hr v
  have hrule := hr _ ⟨_, rfl, rfl⟩ v
  have hbody : ∀ b ∈ [HornEquality.Atom.eq (L := L) (.var x) (.var x)], b.Holds M v := by
    intro b hb
    obtain rfl := List.mem_singleton.1 hb
    simp [HornEquality.Atom.Holds, HornEquality.Atom.toFormula]
  have := hrule hbody
  exact this

theorem not_entails_of_emptyRelations {n : ℕ} (R : L.Relations n) (x : Var)
    (φ : Closed (HornEquality.signature L Var) .rule)
    (hφ : @HornEquality.Rule.Holds L Var (HornEquality.denote φ) PUnit.{u + 1} (emptyRelations L)) :
    ¬ (HornEquality.syntacticLogic L Var).Entails {φ} (relAtom R x) := by
  intro hE
  let _ := emptyRelations L
  have := hE PUnit.{u + 1} (by rintro _ ⟨_, rfl, rfl⟩; exact hφ) (fun _ => PUnit.unit)
  simp [HornEquality.Atom.Holds, HornEquality.Atom.toFormula, relAtom, HornEquality.denote_quoteAtom,
    Relations.formula, Formula.Realize] at this
  exact this

theorem not_entails_headless {n : ℕ} (R : L.Relations n) (x : Var) :
    ¬ (HornEquality.syntacticLogic L Var).Entails {mkRule (relAtom R x) (relAtom R x)} (relAtom R x) :=
  not_entails_of_emptyRelations R x _ fun _ hb => hb _ (List.mem_singleton_self _)

theorem not_entails_trivial {n : ℕ} (R : L.Relations n) (x : Var) :
    ¬ (HornEquality.syntacticLogic L Var).Entails {mkRule (selfEquation x) (selfEquation x)} (relAtom R x) :=
  not_entails_of_emptyRelations R x _ fun v _ => by
    let _ := emptyRelations L
    change (Term.equal (L := L) (.var x) (.var x)).Realize v
    simp

end HornEqualityToEquational

open HornEqualityToEquational in
/-- No local embedding goes from Horn clauses with equality to equational theories: a rule with a body is conditional, and an equational theory has no template for a condition. The statement needs one relation symbol `R` of some arity and one variable `x`. -/
theorem Equational.isEmpty_localEmbedding_hornEquality (L : Language.{u, u}) (Var : Type u)
    {n : ℕ} (R : L.Relations n) (x : Var) :
    IsEmpty (LocalEmbedding (HornEquality.syntacticLogic L Var) (Equational.syntacticLogic L Var)) := by
  refine ⟨fun e => ?_⟩
  have hfact := entails_relAtom_selfEquation R x
  rcases onSentence_mkRule_dependence e with h | h
  · exact not_entails_headless R x
      ((entails_singleton_iff_of_onSentence_eq e (h _ _ _ _ rfl) _).1 hfact)
  · exact not_entails_trivial R x
      ((entails_singleton_iff_of_onSentence_eq e (h _ _ _ _ rfl) _).1 hfact)

end Cslib.Logic
