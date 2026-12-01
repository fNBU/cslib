/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Init
public import Cslib.Logics.Propositional.Horn.Closure
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Function.Basic

/-! # Propositional definite Horn programs as coalgebras

A propositional definite Horn program over atoms `X` is a coalgebra `X → Set (Finset X)` of the
endofunctor `F X = Set (Finset X)` on `Type`: each atom is sent to the bodies of the clauses with
that head (Komendantskaya–Power). Derivability is the least predicate closed under the bodies of
the coalgebra. Coalgebra morphisms preserve and reflect it. `F` has no final coalgebra, so
behaviour is not given by a map into a final coalgebra.

## Main definitions

- `hornFunctor` : the endofunctor `X ↦ Set (Finset X)`.
- `Program.toCoalgebra` : a program as a coalgebra.
- `Derivable` : derivability in a coalgebra of `hornFunctor`.

## Main statements

- `derivable_toCoalgebra_iff` : derivability in `P.toCoalgebra` is `P.Derives ∅`, so its set of
  derivable atoms is the least model.
- `derivable_hom_iff` : a coalgebra morphism `f` satisfies `Derivable B (f a) ↔ Derivable A a`.
- `not_isTerminal` : no coalgebra of `hornFunctor` is final.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Endofunctor CategoryTheory.Limits

namespace Cslib.Logic.Horn

universe u

open Classical in
/-- The endofunctor `X ↦ Set (Finset X)`: a set of clause bodies. -/
noncomputable def hornFunctor : Type u ⥤ Type u where
  obj X := Set (Finset X)
  map f := TypeCat.ofHom fun S => Finset.image f '' S
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    change Finset.image id '' S = S
    simp
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    change Finset.image (g ∘ f) '' S = Finset.image g '' (Finset.image f '' S)
    rw [Set.image_image]
    congr 1
    funext B
    exact (Finset.image_image).symm

/-- Atom `a` is derivable in coalgebra `A`: some body of `a` consists of derivable atoms. -/
inductive Derivable (A : Coalgebra hornFunctor) : A.V → Prop
  | intro {a : A.V} (B : Finset A.V) :
      B ∈ (show Set (Finset A.V) from A.str a) → (∀ b ∈ B, Derivable A b) → Derivable A a

open Classical in
/-- The bodies of `f a` are the images under `f` of the bodies of `a`. -/
theorem mem_str_hom_iff {A B : Coalgebra hornFunctor} (f : A ⟶ B) (a : A.V) (C : Finset B.V) :
    C ∈ (show Set (Finset B.V) from B.str (f.f a)) ↔
      ∃ D ∈ (show Set (Finset A.V) from A.str a), Finset.image f.f D = C := by
  have h : (show Set (Finset B.V) from B.str (f.f a)) =
      (show Set (Finset B.V) from hornFunctor.map f.f (A.str a)) :=
    (types_congr_hom f.h a).symm
  rw [h]
  exact Iff.rfl

open Classical in
/-- Coalgebra morphisms preserve and reflect derivability. -/
theorem derivable_hom_iff {A B : Coalgebra hornFunctor} (f : A ⟶ B) (a : A.V) :
    Derivable B (f.f a) ↔ Derivable A a := by
  constructor
  · suffices ∀ y, Derivable B y → ∀ a, f.f a = y → Derivable A a from fun h => this _ h a rfl
    intro y hy
    induction hy with
    | intro C hC _ ih =>
      intro a ha
      subst ha
      obtain ⟨D, hD, rfl⟩ := (mem_str_hom_iff f a C).1 hC
      exact .intro D hD fun d hd => ih (f.f d) (Finset.mem_image_of_mem _ hd) d rfl
  · intro h
    induction h with
    | intro D hD _ ih =>
      refine .intro (Finset.image f.f D) ((mem_str_hom_iff f _ _).2 ⟨D, hD, rfl⟩) fun y hy => ?_
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hy
      exact ih d hd

namespace Program

variable {Atom : Type u}

/-- A program as a coalgebra: each atom goes to the bodies of its clauses. -/
def toCoalgebra (P : Program Atom) : Coalgebra hornFunctor where
  V := Atom
  str := TypeCat.ofHom fun h => {B | ⟨B, h⟩ ∈ P.clauses}

/-- Derivability in `P.toCoalgebra` is derivability from no hypotheses. -/
theorem derivable_toCoalgebra_iff (P : Program Atom) (a : P.toCoalgebra.V) :
    Derivable P.toCoalgebra a ↔ P.Derives ∅ a := by
  constructor
  · intro h
    induction h with
    | intro B hB _ ih => exact Derives.rule (c := ⟨B, _⟩) hB ih
  · intro h
    induction h with
    | hyp ha => exact absurd ha (Set.notMem_empty _)
    | rule hc _ ih => exact .intro _ hc ih

/-- The derivable atoms of `P.toCoalgebra` form the least model of `P`. -/
theorem setOf_derivable_toCoalgebra (P : Program Atom) :
    {a | Derivable P.toCoalgebra a} = P.closure ∅ := by
  rw [closure_eq_setOf_derives]
  ext a
  exact derivable_toCoalgebra_iff P a

end Program

/-- `hornFunctor` has no final coalgebra: a final coalgebra's structure map is a bijection
`Z ≃ Set (Finset Z)` (Lambek), which contradicts Cantor's theorem. -/
theorem not_isTerminal (Z : Coalgebra hornFunctor) : IsEmpty (IsTerminal Z) := by
  refine ⟨fun h => ?_⟩
  have := Coalgebra.Terminal.str_isIso h
  let e : Z.V ≃ Set (Finset Z.V) := (asIso Z.str).toEquiv
  let g : Set Z.V → Z.V := fun S => e.symm ((fun z => ({z} : Finset Z.V)) '' S)
  refine Function.cantor_injective g fun S T hST => ?_
  have himg := e.symm.injective hST
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, hwz⟩ := himg ▸ Set.mem_image_of_mem (fun z => ({z} : Finset Z.V)) hz
    exact Finset.singleton_injective hwz ▸ hw
  · intro hz
    obtain ⟨w, hw, hwz⟩ := himg.symm ▸ Set.mem_image_of_mem (fun z => ({z} : Finset Z.V)) hz
    exact Finset.singleton_injective hwz ▸ hw

end Cslib.Logic.Horn
