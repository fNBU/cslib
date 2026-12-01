/-
Copyright (c) 2026 Adam Layne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Layne
-/

module

public import Cslib.Logics.Propositional.Horn.Coalgebra

/-! # Finite propositional Horn programs as coalgebras

A propositional Horn program in which every atom heads finitely many clauses is a coalgebra of `X ↦ Finset (Finset X)`. The inclusion `Finset (Finset X) → Set (Finset X)` is a natural transformation into `hornFunctor`, so every such coalgebra is a `hornFunctor` coalgebra and every coalgebra morphism stays a morphism.

## Main definitions

- `finHornFunctor` : the endofunctor `X ↦ Finset (Finset X)`.
- `finToHorn` : the natural transformation `finHornFunctor ⟶ hornFunctor`.
-/

@[expose] public section

open CategoryTheory

namespace Cslib.Logic.Horn

universe u

open Classical in
/-- The endofunctor `X ↦ Finset (Finset X)`: a finite set of clause bodies. -/
noncomputable def finHornFunctor : Type u ⥤ Type u where
  obj X := Finset (Finset X)
  map {X Y} f := TypeCat.ofHom fun (S : Finset (Finset X)) => S.image (Finset.image f)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    change S.image (Finset.image id) = S
    have h : (Finset.image (id : X → X)) = id := funext fun B => Finset.image_id
    rw [h]
    exact Finset.image_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    change S.image (Finset.image (g ∘ f)) = (S.image (Finset.image f)).image (Finset.image g)
    rw [Finset.image_image]
    congr 1
    funext B
    exact (Finset.image_image).symm

/-- The inclusion of finite sets of bodies into sets of bodies. -/
noncomputable def finToHorn : finHornFunctor.{u} ⟶ hornFunctor.{u} where
  app X := TypeCat.ofHom fun (S : Finset (Finset X)) => (↑S : Set (Finset X))
  naturality X Y f := by
    classical
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    obtain ⟨T, rfl⟩ : ∃ T : Finset (Finset X), T = S := ⟨S, rfl⟩
    change ((T.image (Finset.image f) : Finset (Finset Y)) : Set (Finset Y)) =
      Finset.image f '' (T : Set (Finset X))
    rw [Finset.coe_image]

end Cslib.Logic.Horn
