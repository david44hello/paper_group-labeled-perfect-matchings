/-
Nilpotent normal subgroups of three example groups.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups
public import GroupMatching.Defs.Examples

@[expose] public section

namespace GroupMatching

private abbrev SignTwo := Multiplicative (ZMod 2)

private def dihedralSign (n : ℕ) : DihedralGroup n → SignTwo
  | .r _ => 1
  | .sr _ => Multiplicative.ofAdd 1

private def quaternionSign (n : ℕ) : QuaternionGroup n → SignTwo
  | .a _ => 1
  | .xa _ => Multiplicative.ofAdd 1

lemma abelian_kernel {G : Type} [Group G] (f : G →* Multiplicative (ZMod 2))
    (hc : ∀ a b : G, f a = 1 → f b = 1 → a*b = b*a) :
    ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ commutator G ≤ N := by
  have : IsMulCommutative f.ker := ⟨⟨fun a b => Subtype.ext (hc _ _ a.2 b.2)⟩⟩
  exact ⟨f.ker, inferInstance, inferInstance, Abelianization.commutator_subset_ker f⟩

/-- The rotation kernels are abelian. For the direct product use the quaternion
factor and the alternating subgroup of the symmetric factor. -/
theorem ex_nilpotent_by_abelian_proved :
    (∃ N : Subgroup (DihedralGroup 12), N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      (∃ N : Subgroup (QuaternionGroup 6), N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      ∃ N : Subgroup (QuaternionGroup 2 × Equiv.Perm (Fin 3)),
        N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N := by
  refine ⟨?_, ?_, ?_⟩
  · let f : DihedralGroup 12 →* SignTwo := ⟨⟨dihedralSign 12, rfl⟩, by decide⟩
    exact abelian_kernel f (by decide)
  · let f : QuaternionGroup 6 →* SignTwo := ⟨⟨quaternionSign 6, rfl⟩, by decide⟩
    exact abelian_kernel f (by decide)
  · let H : Subgroup (QuaternionGroup 2) := ⊤
    let K := alternatingGroup (Fin 3)
    have hQ : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) (by
      simp [Nat.card_eq_fintype_card, QuaternionGroup.card])
    have : Group.IsNilpotent (QuaternionGroup 2) := hQ.isNilpotent
    have hK : IsPGroup 3 K := IsPGroup.of_card (n := 1) (by
      change Nat.card (alternatingGroup (Fin 3)) = 3 ^ 1
      rw [nat_card_alternatingGroup, Nat.card_fin]; decide)
    have : Group.IsNilpotent K := hK.isNilpotent
    refine ⟨H.prod K, inferInstance, Group.nilpotent_of_mulEquiv (H.prodEquiv K).symm, ?_⟩
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact ⟨Subgroup.mem_top _, alternatingGroup.commutator_perm_le
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a.2) (Subgroup.mem_top b.2))⟩

end GroupMatching
