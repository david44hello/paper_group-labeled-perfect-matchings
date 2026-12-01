/-
Small finite groups and the group classes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.SmallGroups
public import GroupMatching.Proofs.SmallGroupsExamples

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement


private theorem not_nilpotent_over_pair {G : Type} [Group G] (N : Subgroup G)
    (hn : Group.IsNilpotent N) {x y : G} (hx : x ∈ N) (hy : y ∈ N)
    (hx2 : x ^ 2 = 1) (hy3 : y ^ 3 = 1) (hne : x * y ≠ y * x) : False := by
  let u : N := ⟨x, hx⟩
  let v : N := ⟨y, hy⟩
  have hu : u ^ 2 = 1 := Subtype.ext hx2
  have hv : v ^ 3 = 1 := Subtype.ext hy3
  have huv : Commute u v := Group.IsNilpotent.commute_of_orderOf_coprime
    (Nat.Coprime.of_dvd (orderOf_dvd_of_pow_eq_one hu) (orderOf_dvd_of_pow_eq_one hv)
      (by decide : Nat.Coprime 2 3))
  exact hne (congrArg Subtype.val huv.eq)

private theorem s4_no_nilpotent_over_commutator (N : Subgroup (Equiv.Perm (Fin 4)))
    (hnil : Group.IsNilpotent N) (hc : commutator _ ≤ N) : False := by
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let c : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  apply not_nilpotent_over_pair N hnil
    (hc (commutator_mem_commutator (mem_top a) (mem_top b)))
    (hc (commutator_mem_commutator (mem_top a) (mem_top c)))
  all_goals dsimp only [a, b, c]; decide

private theorem inCp_image {G H : Type} [Group G] [Finite G] [Group H] {p : ℕ}
    (hp : p.Prime) (h : InCp G p) (f : G →* H) (hf : Function.Surjective f) : InCp H p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hn, hc⟩ := h
  exact ⟨S.mapSurjective hf, hn.map f hf, map_commutator_of_surjective hf ▸ Subgroup.map_mono hc⟩

private theorem outside_product {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hg : InCp G p) (hna : ¬ IsAbelianGroup G) (hh : InCp H q) (hnb : ¬ IsAbelianGroup H) :
    OutsideAllCp (G × H) := by
  intro r hr h
  have hl := inCp_image hr h (MonoidHom.fst G H) (fun g => ⟨(g, 1), rfl⟩)
  have ht := inCp_image hr h (MonoidHom.snd G H) (fun k => ⟨(1, k), rfl⟩)
  exact hne ((sec_1_unique_prime_proved G hna p r hp hr hg hl).trans
    (sec_1_unique_prime_proved H hnb r q hr hq ht hh))

theorem ex_class_III_proved :
    OutsideAllCp (Equiv.Perm (Fin 4)) ∧
      OutsideAllCp (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) ∧
      OutsideAllCp (QuaternionGroup 2 × Equiv.Perm (Fin 3)) := by
  refine ⟨?_, outside_product Nat.prime_three Nat.prime_two (by decide)
      ex_s3_proved.1 ex_s3_proved.2.1 ex_a4_proved.1 ex_a4_proved.2.1,
    outside_product Nat.prime_two Nat.prime_three (by decide)
      (fig_4_q4_mem_c2_proved _ ex_d8_q8_proved.2.1) ex_d8_q8_proved.2.2
      ex_s3_proved.1 ex_s3_proved.2.1⟩
  intro p hp h
  obtain ⟨N, _, hn, hc⟩ := fig_4_cp_nilpotent_by_abelian_proved _ p hp h
  exact s4_no_nilpotent_over_commutator N hn hc

theorem fig_4_strict_proved :
    (∃ N : Subgroup (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)), N.Normal ∧
        Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      (Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
        ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), N.Normal ∧ Group.IsNilpotent N ∧
          commutator _ ≤ N) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  refine ⟨?_, ⟨Equiv.Perm.isSolvable (by simp), ?_⟩, ?_⟩
  · obtain ⟨A, ha, na, ca⟩ := fig_4_cp_nilpotent_by_abelian_proved _ 3 Nat.prime_three ex_s3_proved.1
    obtain ⟨B, hb, nb, cb⟩ := fig_4_cp_nilpotent_by_abelian_proved _ 2 Nat.prime_two ex_a4_proved.1
    refine ⟨A.prod B, inferInstance, (Group.isNilpotent_congr (A.prodEquiv B)).mpr inferInstance, ?_⟩
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    exact ⟨ca (commutator_mem_commutator (mem_top x.1) (mem_top y.1)),
      cb (commutator_mem_commutator (mem_top x.2) (mem_top y.2))⟩
  · rintro ⟨N, _, hn, hc⟩
    exact s4_no_nilpotent_over_commutator N hn hc
  · intro hs
    have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial (alternatingGroup (Fin 5))
    exact hlt.ne (commutator_alternatingGroup_eq_top (by simp))

end GroupMatching
