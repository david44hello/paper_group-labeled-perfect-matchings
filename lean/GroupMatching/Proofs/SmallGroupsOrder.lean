/-
Small finite groups and the group classes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.SmallGroupsSylow
public import GroupMatching.Proofs.SmallGroupsDihedral

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement

private theorem center_of_nonabelian_eight {G : Type} [Group G] [Finite G]
    (hc : Nat.card G = 8) (ha : ¬ IsAbelianGroup G) :
    commutator G ≤ center G ∧ Nat.card (center G) = 2 := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial (center G) := (IsPGroup.of_card (p := 2) (n := 3) hc).center_nontrivial
  have hm := (center G).card_mul_index
  rw [hc] at hm
  have hlarge : 1 < Nat.card (center G) := Finite.one_lt_card
  have hsmall : Nat.card (center G) ≤ 8 := hc ▸ Nat.le_of_dvd Nat.card_pos (center G).card_subgroup_dvd_card
  have hz : Nat.card (center G) = 2 := by
    by_contra hne
    have hdiv : (center G).index ∣ 2 := by
      generalize Nat.card (center G) = n at hm hlarge hsmall hne
      have hix : (center G).index = 1 ∨ (center G).index = 2 := by
        interval_cases n <;> omega
      rcases hix with h | h <;> simp [h]
    have : IsCyclic (G ⧸ center G) := isCyclic_of_card_dvd_prime (p := 2)
      ((center G).index_eq_card ▸ hdiv)
    exact ha (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  rw [hz] at hm
  have hcard : Nat.card (G ⧸ center G) = 2 ^ 2 := by rw [← index_eq_card]; omega
  exact ⟨Normal.quotient_commutative_iff_commutator_le.mp
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard), hz⟩

theorem family_of_equiv {G H : Type} [Group G] [Group H] [Finite H] (e : G ≃* H)
    (h24 : Nat.card H = 24) (hroots : Nat.card {x : H // x ^ 3 = 1} = 3)
    (hout : OutsideAllCp H) :
    ∃ P Q : Subgroup G, P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 Q ∧ ¬ IsAbelianGroup Q ∧
        commutator Q ≤ center Q ∧ Nat.card (center Q) = 2 ∧ IsComplement' P Q := by
  have : Finite G := Finite.of_equiv H e.symm.toEquiv
  have hc := (Nat.card_congr e.toEquiv).trans h24
  obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hP : Nat.card P = 3 := by
    have hv : Nat.factorization 24 3 = 1 :=
      factorization_of_exact_power (by decide) (by decide) (by decide) (by decide)
    norm_num only [P.card_eq_multiplicity, hc, hv]
  have hQ : Nat.card Q = 8 := by
    have hv : Nat.factorization 24 2 = 3 :=
      factorization_of_exact_power (by decide) (by decide) (by decide) (by decide)
    norm_num only [Q.card_eq_multiplicity, hc, hv]
  have hrootsG : Nat.card {x : G // x ^ 3 = 1} = 3 := by
    refine (Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun y : H => y ^ 3 = 1) ?_)).trans hroots
    intro g
    change g ^ 3 = 1 ↔ (e g) ^ 3 = 1
    rw [← map_pow, ← map_one e, e.injective.eq_iff]
  have hn := sylow_normal_of_power_count P hP hrootsG
  have hcomp : IsComplement' (P : Subgroup G) Q := isComplement'_of_coprime
    (by rw [hP, hQ, hc]) (by norm_num [hP, hQ])
  have hna : ¬ IsAbelianGroup Q := by
    intro hab
    have hcp := (sec_1_cp_semidirect_proved G 3 Nat.prime_three).mpr
      ⟨P, Q, hn, P.isPGroup', hab, (by norm_num [hQ]), hcomp⟩
    obtain ⟨S, hSn, hd⟩ := hcp
    have he : Function.Surjective e.toMonoidHom := e.surjective
    exact hout 3 Nat.prime_three ⟨S.mapSurjective he, hSn.map _ he,
      map_commutator_of_surjective he ▸ Subgroup.map_mono hd⟩
  have hz := center_of_nonabelian_eight hQ hna
  exact ⟨P, Q, hn, P.isPGroup', Q.isPGroup', hna, hz.1, hz.2, hcomp⟩

theorem ex_order_24_family_proved :
    (∀ (Γ : Type) [Group Γ], (Nonempty (Γ ≃* DihedralGroup 12) ∨
        Nonempty (Γ ≃* QuaternionGroup 6)) →
      ∃ P Q : Subgroup Γ, P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 Q ∧ ¬ IsAbelianGroup Q ∧
        commutator Q ≤ Subgroup.center Q ∧ Nat.card (Subgroup.center Q) = 2 ∧
        Subgroup.IsComplement' P Q) := by
  intro Γ instΓ casesΓ
  rcases casesΓ with he | he <;> obtain ⟨e⟩ := he
  · exact family_of_equiv e (show Nat.card (DihedralGroup 12) = 24 from DihedralGroup.nat_card)
      (by rw [Nat.card_eq_fintype_card]; decide)
      ex_order_24_class_III_proved.1
  · exact family_of_equiv e (by norm_num [Nat.card_eq_fintype_card, QuaternionGroup.card])
      (by rw [Nat.card_eq_fintype_card]; decide) ex_order_24_class_III_proved.2

end GroupMatching
