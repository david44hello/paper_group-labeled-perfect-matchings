/-
Small finite groups and the group classes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.SmallGroupsSylow

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement

private abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private theorem sl23_order : Nat.card SL23 = 24 := by
  rw [Matrix.card_SL_field, ZMod.card]
  decide

private theorem sl23_eighth_roots : Nat.card {x : SL23 // x ^ 8 = 1} = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem ex_sl23_proved : InCp (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) 2 ∧
    ¬ IsAbelianGroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    ¬ Group.IsNilpotent (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  obtain ⟨S⟩ : Nonempty (Sylow 2 SL23) := inferInstance
  have hS : Nat.card S = 8 := by
    have hv : Nat.factorization 24 2 = 3 :=
      factorization_of_exact_power (by decide) (by decide) (by decide) (by decide)
    norm_num only [S.card_eq_multiplicity, sl23_order, hv]
  have hn := sylow_normal_of_power_count S hS sl23_eighth_roots
  have hi : (S : Subgroup SL23).index = 3 := by
    rw [index_eq_card_div, sl23_order, hS]
  let x : SL23 := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two_of]; decide⟩
  let y : SL23 := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩
  have hx : x ^ 4 = 1 := by dsimp only [x]; decide
  have hy : y ^ 3 = 1 := by dsimp only [y]; decide
  have hne : x * y ≠ y * x := by dsimp only [x, y]; decide
  refine ⟨inCp_of_normal_prime_index S hn Nat.prime_three hi, fun ha => hne (ha x y), ?_⟩
  intro hnil
  exact hne (Group.IsNilpotent.commute_of_orderOf_coprime
    (Nat.Coprime.of_dvd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy)
      (by decide : Nat.Coprime 4 3))).eq

end GroupMatching
