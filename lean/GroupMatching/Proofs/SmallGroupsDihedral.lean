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

theorem ex_dihedral_odd_proved (p a : ℕ) (hp : p.Prime) (hodd : Odd p) :
    InCp (DihedralGroup (p ^ a)) p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := zpowers (DihedralGroup.r (1 : ZMod (p ^ a)))
  have hR : Nat.card R = p ^ a := (Nat.card_zpowers _).trans DihedralGroup.orderOf_r_one
  have hi : R.index = 2 := by
    rw [R.index_eq_card_div, DihedralGroup.nat_card, hR, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  have hn := R.normal_of_index_eq_two hi
  have hq := (isCyclic_of_prime_card (p := 2) (R.index_eq_card.symm.trans hi)).isMulCommutative
  have hnd : ¬ p ∣ R.index := by
    rw [hi, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  exact ⟨(IsPGroup.of_card hR).toSylow hnd, hn, (show commutator _ ≤ R from Normal.quotient_commutative_iff_commutator_le.mp hq)⟩

theorem outside_of_commutator_order_six {G : Type} [Group G]
    (x y : G) (hc : orderOf ⁅x, y⁆ = 6) : OutsideAllCp G := by
  rintro p hp ⟨S, _, hs⟩
  have hm : ⁅x, y⁆ ∈ (S : Subgroup G) := hs (commutator_mem_commutator (mem_top x) (mem_top y))
  obtain ⟨n, hn⟩ := S.isPGroup'.exists_orderOf_dvd_pow (⟨⁅x, y⁆, hm⟩ : S)
  rw [orderOf_mk, hc] at hn
  have h2 := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp ((by decide : 2 ∣ 6).trans hn)
  have h3 := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three hp ((by decide : 3 ∣ 6).trans hn)
  omega

theorem ex_order_24_class_III_proved :
    OutsideAllCp (DihedralGroup 12) ∧ OutsideAllCp (QuaternionGroup 6) := by
  constructor
  · apply outside_of_commutator_order_six (DihedralGroup.r 1) (.sr 0)
    rw [show ⁅DihedralGroup.r (1 : ZMod 12), DihedralGroup.sr 0⁆ = DihedralGroup.r 2 by decide, DihedralGroup.orderOf_r]
    decide
  · apply outside_of_commutator_order_six (QuaternionGroup.a 1) (.xa 0)
    rw [show ⁅QuaternionGroup.a (n := 6) 1, QuaternionGroup.xa 0⁆ = QuaternionGroup.a 2 by decide, QuaternionGroup.orderOf_a]
    decide

end GroupMatching
