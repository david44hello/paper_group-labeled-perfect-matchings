/-
The exponent and commutator identities for central products.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups
public import GroupMatching.Defs.Examples

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

private def q4Laws (G : Type) [Group G] : Prop :=
  (∀ x : G, x ^ 4 = 1) ∧ ∀ x y z : G, z * ⁅x, y⁆ = ⁅x, y⁆ * z

private lemma pullLaws {G H : Type} [Group G] [Group H] (e : G ≃* H) (h : q4Laws H) :
    q4Laws G := by
  constructor
  · intro x
    apply e.injective
    simpa using h.1 (e x)
  · intro x y z
    apply e.injective
    simpa only [map_mul, map_commutatorElement] using h.2 (e x) (e y) (e z)

private lemma quotientLaws {G : Type} [Group G] (N : Subgroup G) [N.Normal] (h : q4Laws G) :
    InQ4 (G ⧸ N) := by
  let f := QuotientGroup.mk' N
  have hs := QuotientGroup.mk'_surjective N
  have hx : ∀ x : G ⧸ N, x ^ 4 = 1 := by
    intro x
    obtain ⟨a, rfl⟩ := hs x
    exact (map_pow f a 4).symm.trans ((congrArg f (h.1 a)).trans f.map_one)
  refine ⟨fun x => ⟨2, hx x⟩, Subgroup.commutator_le.mpr ?_, hx⟩
  intro x _ y _
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  obtain ⟨c, rfl⟩ := hs z
  simpa only [map_mul, map_commutatorElement] using congrArg f (h.2 a b c)

/-- Both defining identities hold coordinatewise and descend through every quotient. -/
theorem ex_central_products_proved (ι : Type) [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    (h : ∀ i, Nonempty (G i ≃* QuaternionGroup 2) ∨ Nonempty (G i ≃* DihedralGroup 4) ∨
      Nonempty (G i ≃* Multiplicative (ZMod 4)))
    (N : Subgroup (∀ i, G i)) [N.Normal] : InQ4 ((∀ i, G i) ⧸ N) := by
  have laws (i : ι) : q4Laws (G i) := by
    rcases h i with he | he
    · exact pullLaws he.some ⟨by decide, by decide⟩
    · rcases he with hd | hc
      · exact pullLaws hd.some ⟨by decide, by decide⟩
      · exact pullLaws hc.some ⟨by decide, by decide⟩
  apply quotientLaws
  constructor
  · intro x
    exact funext fun i => (laws i).1 (x i)
  · intro x y z
    exact funext fun i => (laws i).2 (x i) (y i) (z i)

end GroupMatching
