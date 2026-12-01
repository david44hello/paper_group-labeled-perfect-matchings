/-
Quaternion and dihedral witnesses for extraspecial groups.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Examples
public import GroupMatching.Proofs.Elements

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

private abbrev CTwo := Multiplicative (ZMod 2)

private lemma extraspecial_of_table {G : Type} [Group G] [Finite G] (card : Nat.card G = 8)
    (z : G) (hne : z ≠ 1)
    (center : ∀ x : G, (∀ y : G, y*x = x*y) ↔ x = 1 ∨ x = z)
    (comm : ∀ a b : G, ⁅a,b⁆ = 1 ∨ ⁅a,b⁆ = z) (realized : ∃ a b : G, ⁅a,b⁆ = z)
    (square : ∃ a : G, a ^ 2 = z)
    (f : Bool → G →* CTwo) (onto : ∀ b, Function.Surjective (f b))
    (detect : ∀ x, (∀ b, f b x = 1) → x = 1 ∨ x = z) : IsExtraspecialTwo G := by
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) card
  have hz (x : G) : x ∈ Subgroup.center G ↔ x = 1 ∨ x = z :=
    Subgroup.mem_center_iff.trans (center x)
  have hzcard : Nat.card (Subgroup.center G) = 2 := by
    change (Subgroup.center G : Set G).ncard = 2
    rw [show (Subgroup.center G : Set G) = {1,z} by ext x; exact hz x]
    exact Set.ncard_pair hne.symm
  refine ⟨inferInstance, hp, hzcard, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Subgroup.commutator_le.mpr fun a _ b _ => (hz _).2 (comm a b)
  · intro x hx
    rcases (hz x).1 hx with rfl | rfl
    · exact Subgroup.one_mem _
    · obtain ⟨a,b,hab⟩ := realized
      exact hab ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  · intro x hx
    apply (hz x).2
    apply detect x
    intro b
    have hbot : IsCoatom (⊥ : Subgroup CTwo) := by
      apply Subgroup.isCoatom_of_index_prime
      rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
      decide
    have hh := frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective (onto b) hbot) hx
    exact Subgroup.mem_bot.mp hh
  · intro x hx
    rcases (hz x).1 hx with rfl | rfl
    · exact Subgroup.one_mem _
    · obtain ⟨t, ht⟩ := square
      exact ht ▸ pow_mem_frattini hp t

private def qParity (outer : Bool) : QuaternionGroup 2 → CTwo
  | .a i => if outer then 1 else Multiplicative.ofAdd (i.val : ZMod 2)
  | .xa i => if outer then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (i.val : ZMod 2)

private def dParity (outer : Bool) : DihedralGroup 4 → CTwo
  | .r i => if outer then 1 else Multiplicative.ofAdd (i.val : ZMod 2)
  | .sr i => if outer then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (i.val : ZMod 2)

/-- In both groups the central involution is a square and a commutator,
and the two parity characters detect every other nonidentity element. -/
theorem ex_extraspecial_witness_proved :
    IsExtraspecialTwo (QuaternionGroup 2) ∧ IsExtraspecialTwo (DihedralGroup 4) := by
  let q (b : Bool) : QuaternionGroup 2 →* CTwo :=
    ⟨⟨qParity b, by cases b <;> decide⟩, by cases b <;> decide⟩
  let d (b : Bool) : DihedralGroup 4 →* CTwo :=
    ⟨⟨dParity b, by cases b <;> decide⟩, by cases b <;> decide⟩
  constructor
  · apply extraspecial_of_table (z := QuaternionGroup.a 2) (f := q)
    · simp [Nat.card_eq_fintype_card, QuaternionGroup.card]
    all_goals first | decide | unfold Function.Surjective; decide
  · apply extraspecial_of_table (z := DihedralGroup.r 2) (f := d)
    · rw [DihedralGroup.nat_card]
    all_goals first | decide | unfold Function.Surjective; decide

end GroupMatching
