/-
Small finite groups and the group classes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.Classes

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement

private theorem not_nilpotent_of_powers {G : Type} [Group G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 3 = 1) (hne : x * y ≠ y * x) : ¬ Group.IsNilpotent G := by
  intro hn
  apply hne
  exact (Group.IsNilpotent.commute_of_orderOf_coprime
    ((Nat.Coprime.of_dvd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy))
      (by decide : Nat.Coprime 2 3))).eq

theorem ex_s3_proved : InCp (Equiv.Perm (Fin 3)) 3 ∧ ¬ IsAbelianGroup (Equiv.Perm (Fin 3)) ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := x * Equiv.swap 1 2
  have hne : x * y ≠ y * x := by decide +revert
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 ^ 1 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hindex : ¬ 3 ∣ (alternatingGroup (Fin 3)).index := by
    rw [alternatingGroup.index_eq_two]; decide
  exact ⟨⟨(IsPGroup.of_card hcard).toSylow hindex, inferInstanceAs (alternatingGroup _).Normal,
    alternatingGroup.commutator_perm_le⟩, fun h => hne (h x y),
    not_nilpotent_of_powers x y (by decide +revert) (by decide +revert) hne⟩

theorem ex_a4_proved : InCp (alternatingGroup (Fin 4)) 2 ∧
    ¬ IsAbelianGroup (alternatingGroup (Fin 4)) ∧
    ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := by
  have hc : Nat.card (Fin 4) = 4 := Nat.card_fin _
  obtain ⟨S⟩ : Nonempty (Sylow 2 (alternatingGroup (Fin 4))) := inferInstance
  have he := alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four hc S
  have hnil : ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := by
    intro hn
    exact Group.IsNilpotent.center_ne_bot _ (alternatingGroup.center_eq_bot hc.ge)
  refine ⟨⟨S, he ▸ alternatingGroup.normal_kleinFour hc, ?_⟩, fun ha => hnil ?_, hnil⟩
  · rw [he, alternatingGroup.kleinFour_eq_commutator hc]
  · have : IsMulCommutative (alternatingGroup (Fin 4)) := ⟨⟨ha⟩⟩
    infer_instance

private theorem class_two_of_commutators {G : Type} [Group G]
    (h : ∀ x y z : G, z * ⁅x, y⁆ = ⁅x, y⁆ * z) : commutator G ≤ center G :=
  Subgroup.commutator_le.mpr fun x _ y _ => mem_center_iff.mpr (h x y)

theorem ex_d8_q8_proved :
    (InQ4 (DihedralGroup 4) ∧ ¬ IsAbelianGroup (DihedralGroup 4)) ∧
      (InQ4 (QuaternionGroup 2) ∧ ¬ IsAbelianGroup (QuaternionGroup 2)) := by
  constructor
  · refine ⟨⟨IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide), ?_, ?_⟩, ?_⟩
    · exact class_two_of_commutators (by decide)
    · decide
    · intro h
      exact (by decide : DihedralGroup.r (1 : ZMod 4) * .sr 0 ≠ .sr 0 * .r 1) (h _ _)
  · refine ⟨⟨IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide),
        ?_, ?_⟩, ?_⟩
    · exact class_two_of_commutators (by decide)
    · decide
    · intro h
      exact (by decide : QuaternionGroup.a (n := 2) 1 * .xa 0 ≠ .xa 0 * .a 1) (h _ _)

theorem sec_6_s4_surjective_proved :
    Function.Surjective (fun bits : Fin 5 → Bool =>
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ^ (bits 0).toNat *
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) ^ (bits 1).toNat *
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ (bits 2).toNat *
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ (bits 3).toNat *
      (Equiv.swap (0 : Fin 4) 1) ^ (bits 4).toNat) := by
  unfold Function.Surjective
  decide

end GroupMatching
