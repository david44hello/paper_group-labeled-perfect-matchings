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

private theorem class_of_index_two_sylow {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (h : (Nat.card G) / p ^ (Nat.card G).factorization p = 2) : InCp G p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have hi : (S : Subgroup G).index = 2 := by
    rw [index_eq_card_div, S.card_eq_multiplicity]
    exact h
  exact inCp_of_normal_prime_index S (normal_of_index_eq_two hi) Nat.prime_two hi

private theorem small_group_orders (n : ℕ) (h : 1 < n) (h' : n < 12) :
    n.Prime ∨ n = 4 ∨ n = 9 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by
  interval_cases n <;> decide

private theorem small_active_prime {G : Type} [Group G] [Finite G] (hc : Nat.card G < 24)
    (hout : OutsideAllCp G) {p : ℕ} (hp : IsActivePrime G p) :
    (p = 3 ∧ 6 ∣ Nat.card G) ∨ (p = 2 ∧ 8 ∣ Nat.card G) ∨ (p = 5 ∧ 10 ∣ Nat.card G) := by
  obtain ⟨hp, H, hCp, hna⟩ := hp
  have hproper : H ≠ ⊤ := by
    rintro rfl
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hn, hd⟩ := hCp
    let f := (Subgroup.topEquiv (G := G)).toMonoidHom
    have hf : Function.Surjective f := Subgroup.topEquiv.surjective
    exact hout p hp ⟨S.mapSurjective hf, hn.map f hf,
      map_commutator_of_surjective hf ▸ Subgroup.map_mono hd⟩
  have hi : 1 < H.index := H.one_lt_index_of_ne_top hproper
  have hbound : Nat.card H < 12 := by
    have hm := H.index_mul_card
    nlinarith [Nat.mul_le_mul_right (Nat.card H) (show 2 ≤ H.index from hi)]
  have hnt : Nontrivial H := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hna fun _ _ => Subsingleton.elim _ _
  have hdvd := H.card_subgroup_dvd_card
  have hcomm (hm : IsMulCommutative H) : False := hna hm.is_comm.comm
  rcases small_group_orders (Nat.card H) Finite.one_lt_card hbound with h | h | h | h | h | h
  · have : Fact (Nat.card H).Prime := ⟨h⟩
    exact (hcomm (isCyclic_of_prime_card (α := H) rfl).isMulCommutative).elim
  · exact (hcomm (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h)).elim
  · exact (hcomm (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) h)).elim
  · have hv : Nat.factorization 6 3 = 1 :=
      factorization_of_exact_power (by decide) (by decide) (by decide) (by decide)
    have hx : InCp H 3 := class_of_index_two_sylow Nat.prime_three (by norm_num only [h, hv])
    exact Or.inl ⟨sec_1_unique_prime_proved H hna p 3 hp Nat.prime_three hCp hx, h ▸ hdvd⟩
  · have hx := sec_1_pgroup_mem_cp_proved H 2 Nat.prime_two (IsPGroup.of_card (n := 3) h)
    exact Or.inr (Or.inl ⟨sec_1_unique_prime_proved H hna p 2 hp Nat.prime_two hCp hx, h ▸ hdvd⟩)
  · have hv : Nat.factorization 10 5 = 1 :=
      factorization_of_exact_power (by decide) (by decide) (by decide) (by decide)
    have hx : InCp H 5 := class_of_index_two_sylow (by decide) (by norm_num only [h, hv])
    exact Or.inr (Or.inr ⟨sec_1_unique_prime_proved H hna p 5 hp (by decide) hCp hx, h ▸ hdvd⟩)

theorem ex_min_order_class_III_proved (Γ : Type) [Group Γ] [Finite Γ] (h : Nat.card Γ < 24) :
    ¬ OutsideAllCp Γ := by
  intro hout
  obtain ⟨p, q, hne, hp, hq⟩ := lem_3_3_proved Γ hout
  have hpos : 0 < Nat.card Γ := Nat.card_pos
  rcases small_active_prime h hout hp with h₁ | h₁ | h₁ <;>
    rcases small_active_prime h hout hq with h₂ | h₂ | h₂ <;> omega

end GroupMatching
