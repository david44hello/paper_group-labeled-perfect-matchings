/-
Theorem 1.3(a), abelian labels on disjoint cycles, and the size bound in the proof of Lemma 5.2.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.CycleMatchings
public import GroupMatching.Defs.CycleProgram
public import GroupMatching.Defs.Algebra
public import Mathlib

@[expose] public section

namespace GroupMatching

section Program

variable {Γ : Type} [CommGroup Γ] [DecidableEq Γ]

lemma cycleProgram_append_single (steps : List (Γ × Γ)) (step : Γ × Γ) (h : Γ) :
    cycleProgram (steps ++ [step]) h =
      cycleProgram steps (h * step.1⁻¹) + cycleProgram steps (h * step.2⁻¹) := by
  simp [cycleProgram, List.foldl_append]

/-- The program counts the choices of one entry per pair whose product is the given element. -/
lemma cycleProgram_ofFn (k : ℕ) (steps : Fin k → Γ × Γ) (g : Γ) :
    cycleProgram (List.ofFn steps) g =
      (Finset.univ.filter fun y : Fin k → Bool =>
        ∏ i, (if y i then (steps i).2 else (steps i).1) = g).card := by
  induction k generalizing g with
  | zero =>
    rw [Finset.card_filter]
    simp only [cycleProgram, List.ofFn_zero, List.foldl_nil, Fin.prod_univ_zero,
      Finset.univ_unique, Finset.sum_singleton]
    exact if_congr eq_comm rfl rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, cycleProgram_append_single, ih, ih,
      Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Equiv.sum_comp (Fin.snocEquiv fun _ => Bool), Fintype.sum_prod_type, Fintype.sum_bool,
      add_comm]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      ite_true, Bool.false_eq_true, ite_false]
    congr 1 <;> exact Finset.sum_congr rfl fun y _ => if_congr eq_mul_inv_iff_mul_eq rfl rfl

lemma cycleProgram_le (steps : List (Γ × Γ)) : ∀ h, cycleProgram steps h ≤ 2 ^ steps.length := by
  induction steps using List.reverseRecOn with
  | nil =>
    intro h
    simp only [cycleProgram, List.foldl_nil, List.length_nil, pow_zero]
    split_ifs <;> omega
  | append_singleton steps step ih =>
    intro h
    rw [cycleProgram_append_single, List.length_append, List.length_singleton, pow_succ]
    have first := ih (h * step.1⁻¹)
    have second := ih (h * step.2⁻¹)
    omega

end Program

lemma ordProd_eq_finset_prod {Γ : Type*} {E : Type} [CommMonoid Γ] [LinearOrder E] (w : E → Γ)
    (M : Finset E) : ordProd w M = ∏ e ∈ M, w e := by
  unfold ordProd
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq M (· ≤ ·), Multiset.map_coe,
    Multiset.prod_coe]

open Classical in
/-- When the perfect matchings are listed once each by a parameter, count the parameters. -/
lemma matchCount_of_param {α V Γ : Type} {E : Type} [Fintype α] [Fintype E] [LinearOrder E]
    [Monoid Γ] (G : OEGraph V E) (w : E → Γ) (g : Γ) (matching : α → Finset E)
    (injective : Function.Injective matching)
    (complete : ∀ M, G.IsPerfectMatching M ↔ ∃ y, matching y = M) :
    matchCount G w g = (Finset.univ.filter fun y => ordProd w (matching y) = g).card := by
  unfold matchCount
  symm
  refine Finset.card_bij (fun y _ => matching y) (fun y hy => ?_)
    (fun _ _ _ _ same => injective same) (fun M hM => ?_)
  · refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hy).2⟩
    unfold OEGraph.perfectMatchings
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (complete _).mpr ⟨y, rfl⟩⟩
  · obtain ⟨perfect, equals⟩ := Finset.mem_filter.mp hM
    unfold OEGraph.perfectMatchings at perfect
    obtain ⟨y, rfl⟩ := (complete M).mp (Finset.mem_filter.mp perfect).2
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, equals⟩, rfl⟩

theorem thm_1_3_a_abelian_program_proved {Γ : Type} [CommGroup Γ] [DecidableEq Γ] {k : ℕ}
    (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) [LinearOrder (Cycles.Index len)]
    (w : Cycles.Index len → Γ) (g : Γ) :
    let value : Fin k → Bool → Γ := fun i bit =>
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * len i) => j.val % 2 = if bit then 1 else 0),
        w ⟨i, j⟩
    matchCount (Cycles.graph len hlen) w g =
        cycleProgram (List.ofFn fun i => (value i false, value i true)) g ∧
      ∀ (steps : List (Γ × Γ)) (h : Γ), cycleProgram steps h ≤ 2 ^ steps.length := by
  intro value
  refine ⟨?_, cycleProgram_le⟩
  have product : ∀ y, ordProd w (Cycles.matching len y)
      = ∏ i, (if y i then value i true else value i false) := by
    intro y
    rw [ordProd_eq_finset_prod]
    unfold Cycles.matching
    rw [Finset.prod_filter, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    change value i (y i) = _
    cases y i <;> rfl
  obtain ⟨injective, complete⟩ := sec_1_cycle_matchings_proved len hlen
  rw [cycleProgram_ofFn, matchCount_of_param (Cycles.graph len hlen) w g (Cycles.matching len)
    injective complete]
  refine congrArg Finset.card (Finset.ext fun y => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, product]

theorem lem_5_2_bound_proved {V : Type} [Fintype V] [DecidableEq V] (M : V → V → ZMod 2)
    (a : V → ZMod 4) : ‖z4Sum M a‖ ≤ 2 ^ Fintype.card V := by
  unfold z4Sum
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_I]

end GroupMatching
