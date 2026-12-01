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

section

variable (Γ : Type) [Group Γ] [Finite Γ]

theorem fig_4_q4_mem_c2_proved (h : InQ4 Γ) : InCp Γ 2 :=
  sec_1_pgroup_mem_cp_proved Γ 2 Nat.prime_two h.1

theorem fig_4_cp_nilpotent_by_abelian_proved (p : ℕ) (hp : p.Prime) (h : InCp Γ p) :
    ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hn, hc⟩ := h
  exact ⟨P, hn, P.isPGroup'.isNilpotent, hc⟩

theorem thm_1_1_III_not_pgroup_proved (h : OutsideAllCp Γ) :
    ¬ IsAbelianGroup Γ ∧ ∀ p : ℕ, p.Prime → ¬ IsPGroup p Γ :=
  ⟨fun ha => h 2 Nat.prime_two (sec_1_abelian_mem_cp_proved Γ ha 2 Nat.prime_two),
    fun p hp hg => h p hp (sec_1_pgroup_mem_cp_proved Γ p hp hg)⟩

theorem ex_nonsolvable_proved (h : ¬ Group.IsSolvable Γ) : OutsideAllCp Γ := by
  intro p hp hCp
  obtain ⟨N, hn, hnil, hc⟩ := fig_4_cp_nilpotent_by_abelian_proved Γ p hp hCp
  haveI := hn
  haveI := hnil
  haveI : Group.IsSolvable (Γ ⧸ N) := Group.isSolvable_of_comm fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact mul_comm_of_commutator_le N hc a b
  exact h (Group.isSolvable_of_subgroup_quotient N)

end

end GroupMatching
