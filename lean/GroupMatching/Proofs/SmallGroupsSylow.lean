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

/-- If there are only as many roots of the power equation as elements of a Sylow
subgroup, the equation describes that subgroup and makes it invariant under conjugation. -/
theorem sylow_normal_of_power_count {G : Type} [Group G] [Finite G] {p n : ℕ}
    (S : Sylow p G) (hS : Nat.card S = n) (hc : Nat.card {x : G // x ^ n = 1} = n) :
    (S : Subgroup G).Normal := by
  let T : Set G := {x | x ^ n = 1}
  have hsub : (S : Set G) ⊆ T := by
    intro x hx
    have h : (⟨x, hx⟩ : S) ^ Nat.card S = 1 := pow_card_eq_one'
    exact congrArg Subtype.val (hS ▸ h : (⟨x, hx⟩ : S) ^ n = 1)
  have he : (S : Set G) = T := Set.eq_of_subset_of_ncard_le hsub (by
    change Nat.card {x : G // x ^ n = 1} ≤ Nat.card S
    rw [hc, hS])
  refine ⟨fun x hx g => ?_⟩
  change g * x * g⁻¹ ∈ (S : Set G)
  rw [he]
  change (g * x * g⁻¹) ^ n = 1
  rw [conj_pow, show x ^ n = 1 from hsub hx, mul_one, mul_inv_cancel]

/-- A normal Sylow subgroup of prime index has abelian quotient. -/
theorem inCp_of_normal_prime_index {G : Type} [Group G] {p q : ℕ} (S : Sylow p G)
    (hn : (S : Subgroup G).Normal) (hq : q.Prime) (hi : (S : Subgroup G).index = q) : InCp G p := by
  have : Fact q.Prime := ⟨hq⟩
  have hcyc := isCyclic_of_prime_card ((S : Subgroup G).index_eq_card.symm.trans hi)
  exact ⟨S, hn, Normal.quotient_commutative_iff_commutator_le.mp hcyc.isMulCommutative⟩

/-- Read a prime valuation from two consecutive power divisibility tests. -/
theorem factorization_of_exact_power {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : p ^ k ∣ n) (h' : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  rw [hp.pow_dvd_iff_le_factorization hn] at h h'
  omega

end GroupMatching
