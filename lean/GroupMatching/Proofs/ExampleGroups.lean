/-
Extraspecial groups and projective special linear groups.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Examples
public import GroupMatching.Proofs.Classes

@[expose] public section

namespace GroupMatching

/-- The square of an element is central, and the center has exponent two. -/
theorem ex_extraspecial_proved (Γ : Type) [Group Γ] (h : IsExtraspecialTwo Γ) : InQ4 Γ := by
  obtain ⟨hfin, hp, hz, hd, _⟩ := h
  letI : Finite Γ := hfin
  refine ⟨hp, hd.le, fun x => ?_⟩
  have hx := sec_4_squares_central_proved Γ hp hd.le hz x
  have hsq := pow_card_eq_one' (x := (⟨x ^ 2, hx⟩ : Subgroup.center Γ))
  rw [hz] at hsq
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, ← pow_mul] using congrArg Subtype.val hsq

/-- A group equal to its commutator subgroup cannot be a nontrivial solvable group.
If it lies in a class C_p, its Sylow p-subgroup is the whole group. -/
private theorem perfect_group_class {Γ : Type} [Group Γ] [Finite Γ] [Nontrivial Γ]
    (h : commutator Γ = ⊤) : ¬ Group.IsSolvable Γ ∧ OutsideAllCp Γ := by
  have hn : ¬ Group.IsSolvable Γ := fun hs => (hs.commutator_lt_top_of_nontrivial Γ).ne h
  refine ⟨hn, fun p hp ⟨P, _, hP⟩ => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have htop : (P : Subgroup Γ) = ⊤ := top_unique (h ▸ hP)
  have hall := P.isPGroup'
  rw [htop] at hall
  haveI := (hall.of_equiv Subgroup.topEquiv).isNilpotent
  exact hn inferInstance

/-- Over a field of cardinality at least four the projective special linear group
in dimension two is perfect. -/
theorem ex_psl2_proved (F : Type) [Field F] [Finite F] (hF : 4 ≤ Nat.card F) :
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∧
      OutsideAllCp (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  apply perfect_group_class
  apply SL2Simple.PSL_commutator_eq_top
  obtain ⟨u, hu⟩ : IsCyclic Fˣ := inferInstance
  refine ⟨u, Units.ne_zero u, fun h => ?_⟩
  grw [Nat.card_eq_card_units_add_one F, ← orderOf_eq_card_of_forall_mem_zpowers hu,
    orderOf_le_of_pow_eq_one zero_lt_two (Units.ext (by simpa using h))] at hF
  omega


open Matrix.SpecialLinearGroup
open scoped commutatorElement

private abbrev SL33 := Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)

/-- Elementary transvections are commutators using the third coordinate.
The two-coordinate diagonals factor into elementary transvections. -/
theorem ex_psl33_proved :
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∧
      OutsideAllCp (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) := by
  have tra (i j : Fin 3) (hij : i ≠ j) (c : ZMod 3) :
      transvection hij c ∈ commutator SL33 := by
    have third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ k ≠ j := by decide
    obtain ⟨k, hik, hkj⟩ := third i j hij
    have he : ∀ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : ZMod 3),
        transvection hik a * transvection hkj 1 =
          transvection hij a * (transvection hkj 1 * transvection hik a) := by decide
    have hc : ⁅transvection hik c, transvection hkj 1⁆ = transvection hij c := by
      rw [commutatorElement_def, he i j k hij hik hkj c]
      group
    rw [← hc]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hSL : Group.IsPerfect SL33 := ⟨top_unique (fun M _ => by
    apply diagonal_transvection_induction' (fun g => g ∈ commutator SL33) M _ tra
      (fun _ _ => (commutator SL33).mul_mem)
    intro i j hij c hc
    have hd : ∀ (i j : Fin 3) (hij : i ≠ j) (c : ZMod 3) (hc : c ≠ 0),
        diag2n hij c hc = transvection hij c * transvection hij.symm (-c⁻¹) *
          transvection hij c * transvection hij (-1) * transvection hij.symm 1 *
          transvection hij (-1) := by
      intro i j hij c hc
      apply Subtype.ext
      ext s t
      rw [diag2n_coe, Matrix.diagonal_apply]
      revert t s hc c hij j i
      decide +kernel
    rw [hd i j hij c hc]
    repeat' apply Subgroup.mul_mem
    all_goals apply tra)⟩
  exact perfect_group_class Group.IsPerfect.commutator_eq_top

end GroupMatching
