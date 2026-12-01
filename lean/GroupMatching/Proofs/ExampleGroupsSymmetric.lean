/-
The Fitting length of the symmetric group on four letters.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

private lemma coprime_powers_commute {G : Type} [Group G] [Group.IsNilpotent G]
    {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 3 = 1) : Commute x y :=
  Group.IsNilpotent.commute_of_orderOf_coprime <| Nat.Coprime.of_dvd
    (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy) (by decide : Nat.Coprime 2 3)

set_option maxHeartbeats 800000 in
/-- The alternating group and its Klein four subgroup give three nilpotent factors.
In any nilpotent quotient, the images of elements of coprime orders commute. -/
theorem ex_fitting_s4_proved :
    (∃ N M : Subgroup (Equiv.Perm (Fin 4)), ∃ _ : N.Normal, ∃ _ : M.Normal, N ≤ M ∧
        Group.IsNilpotent N ∧ Group.IsNilpotent (M ⧸ N.subgroupOf M) ∧
        Group.IsNilpotent (Equiv.Perm (Fin 4) ⧸ M)) ∧
      ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), ∃ _ : N.Normal,
        Group.IsNilpotent N ∧ Group.IsNilpotent (Equiv.Perm (Fin 4) ⧸ N) := by
  constructor
  · let M := alternatingGroup (Fin 4)
    let N := ⁅M, M⁆
    have hcard : Nat.card (commutator M) = 4 := by
      rw [← alternatingGroup.kleinFour_eq_commutator (α := Fin 4) (by simp)]
      exact alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
    have he := (commutator M).equivMapOfInjective M.subtype M.subtype_injective
    have hN : Nat.card N = 4 := by
      rw [show N = (commutator M).map M.subtype from M.map_subtype_commutator.symm,
        ← Nat.card_congr he.toEquiv]
      exact hcard
    have hquot : commutator M ≤ N.subgroupOf M := by
      intro x hx
      change (x : Equiv.Perm (Fin 4)) ∈ ⁅M,M⁆
      rw [← M.map_subtype_commutator]
      exact ⟨x, hx, rfl⟩
    have : IsMulCommutative (M ⧸ N.subgroupOf M) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hquot
    have : IsMulCommutative (Equiv.Perm (Fin 4) ⧸ M) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr alternatingGroup.commutator_perm_le
    exact ⟨N, M, inferInstance, inferInstance, Subgroup.commutator_le_left _ _,
      (IsPGroup.of_card (p := 2) (n := 2) hN).isNilpotent, inferInstance, inferInstance⟩
  · rintro ⟨N, hnormal, hn, hquot⟩
    let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let d : Equiv.Perm (Fin 4) := a * Equiv.swap 2 3
    let b : Equiv.Perm (Fin 4) := a * Equiv.swap 1 2
    have hb : b ^ 3 = 1 := by decide
    have inside (t : Equiv.Perm (Fin 4)) (ht : t ^ 2 = 1) : ⁅t,b⁆ ∈ N := by
      let f := QuotientGroup.mk' N
      have h2 : f t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
      have h3 : f b ^ 3 = 1 := by rw [← map_pow, hb, map_one]
      apply (QuotientGroup.eq_one_iff _).mp
      change f ⁅t,b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact coprime_powers_commute h2 h3
    let x : N := ⟨⁅d,b⁆, inside d (by decide)⟩
    let y : N := ⟨⁅a,b⁆, inside a (by decide)⟩
    have hx : x ^ 2 = 1 := Subtype.ext (show ⁅d,b⁆ ^ 2 = 1 by decide)
    have hy : y ^ 3 = 1 := Subtype.ext (show ⁅a,b⁆ ^ 3 = 1 by decide)
    have hxy : ⁅d,b⁆ * ⁅a,b⁆ ≠ ⁅a,b⁆ * ⁅d,b⁆ := by decide
    have he : x*y = y*x := (coprime_powers_commute hx hy).eq
    have hm := congrArg N.subtype he
    simp only [map_mul] at hm
    exact hxy hm

end GroupMatching
