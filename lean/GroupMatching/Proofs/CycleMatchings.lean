/-
The perfect matchings of disjoint even cycles: one free bit per cycle.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Algebra
public import Mathlib

@[expose] public section

namespace GroupMatching

namespace Cycles

variable {k : ℕ} (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i)

/-- The next position on the same cycle. -/
def next (e : Index len) : Index len :=
  ⟨e.1, ⟨(e.2.val + 1) % (2 * len e.1), Nat.mod_lt _ (e.2.val.zero_le.trans_lt e.2.isLt)⟩⟩

lemma next_val {j n : ℕ} (hj : j < n) : (j + 1) % n = if j + 1 = n then 0 else j + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma next_injective : Function.Injective (next len) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h1 : i = i' := congrArg Sigma.fst h
  subst h1
  have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
  change (j.val + 1) % (2 * len i) = (j'.val + 1) % (2 * len i) at h2
  rw [next_val j.isLt, next_val j'.isLt] at h2
  have := j.isLt
  have := j'.isLt
  have e : j.val = j'.val := by split_ifs at h2 <;> omega
  rw [Fin.ext e]

lemma next_surjective : Function.Surjective (next len) :=
  Finite.surjective_of_injective (next_injective len)

include hlen in
lemma next_ne (e : Index len) : next len e ≠ e := by
  obtain ⟨i, j⟩ := e
  intro h
  have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
  change (j.val + 1) % (2 * len i) = j.val at h2
  rw [next_val j.isLt] at h2
  have := hlen i
  split_ifs at h2 <;> omega

lemma mem_ends (v e : Index len) : v ∈ (graph len hlen).ends e ↔ v = e ∨ v = next len e :=
  Sym2.mem_iff

/-- A set of edges is a perfect matching iff it takes every second edge of every cycle. -/
lemma isPerfectMatching_iff (M : Finset (Index len)) :
    (graph len hlen).IsPerfectMatching M ↔ ∀ e, (next len e ∈ M ↔ e ∉ M) := by
  constructor
  · intro h e
    obtain ⟨f, ⟨hf, hv⟩, unique⟩ := h (next len e)
    constructor
    · intro hn he
      have a := unique (next len e) ⟨hn, (mem_ends len hlen _ _).mpr (Or.inl rfl)⟩
      have b := unique e ⟨he, (mem_ends len hlen _ _).mpr (Or.inr rfl)⟩
      exact next_ne len hlen e (a.trans b.symm)
    · intro he
      rcases (mem_ends len hlen _ _).mp hv with h1 | h1
      · rwa [h1]
      · rw [next_injective len h1] at he
        exact absurd hf he
  · intro h v
    obtain ⟨e, rfl⟩ := next_surjective len v
    by_cases he : e ∈ M
    · refine ⟨e, ⟨he, (mem_ends len hlen _ _).mpr (Or.inr rfl)⟩, fun f ⟨hf, hv⟩ => ?_⟩
      rcases (mem_ends len hlen _ _).mp hv with h1 | h1
      · rw [← h1] at hf
        exact absurd he ((h e).mp hf)
      · exact (next_injective len h1).symm
    · refine ⟨next len e, ⟨(h e).mpr he, (mem_ends len hlen _ _).mpr (Or.inl rfl)⟩,
        fun f ⟨hf, hv⟩ => ?_⟩
      rcases (mem_ends len hlen _ _).mp hv with h1 | h1
      · exact h1.symm
      · rw [← next_injective len h1] at hf
        exact absurd hf he

lemma next_parity (e : Index len) :
    (next len e).2.val % 2 = (e.2.val + 1) % 2 := by
  change ((e.2.val + 1) % (2 * len e.1)) % 2 = (e.2.val + 1) % 2
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)

lemma mem_matching (y : Fin k → Bool) (e : Index len) :
    e ∈ matching len y ↔ e.2.val % 2 = (if y e.1 then 1 else 0) := by
  simp [matching]

end Cycles

theorem sec_1_cycle_matchings_proved {k : ℕ} (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) :
    Function.Injective (Cycles.matching len) ∧
      ∀ M, (Cycles.graph len hlen).IsPerfectMatching M ↔ ∃ y, Cycles.matching len y = M := by
  have zero : ∀ i, 0 < 2 * len i := fun i => by
    have := hlen i
    omega
  have first : ∀ (y : Fin k → Bool) i,
      (⟨i, ⟨0, zero i⟩⟩ : Cycles.Index len) ∈ Cycles.matching len y ↔ y i = false := by
    intro y i
    rw [Cycles.mem_matching]
    cases h : y i <;> simp
  constructor
  · intro y y' h
    funext i
    have := first y i
    rw [h, first y' i] at this
    cases hy : y i <;> cases hy' : y' i <;> simp_all
  intro M
  rw [Cycles.isPerfectMatching_iff]
  constructor
  · intro h
    classical
    refine ⟨fun i => decide ((⟨i, ⟨0, zero i⟩⟩ : Cycles.Index len) ∉ M), ?_⟩
    ext ⟨i, j, hj⟩
    rw [Cycles.mem_matching]
    change j % 2 = (if decide ((⟨i, ⟨0, zero i⟩⟩ : Cycles.Index len) ∉ M) then 1 else 0)
      ↔ (⟨i, ⟨j, hj⟩⟩ : Cycles.Index len) ∈ M
    induction j with
    | zero =>
      by_cases h0 : (⟨i, ⟨0, zero i⟩⟩ : Cycles.Index len) ∈ M
      · simp [h0]
      · simp [h0]
    | succ j ih =>
      have hj' : j < 2 * len i := by omega
      have e : Cycles.next len ⟨i, ⟨j, hj'⟩⟩ = ⟨i, ⟨j + 1, hj⟩⟩ := by
        unfold Cycles.next
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt hj)
      rw [← e, h, ← ih hj']
      by_cases h0 : (⟨i, ⟨0, zero i⟩⟩ : Cycles.Index len) ∈ M
      · simp only [h0, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        omega
      · simp only [h0, not_false_eq_true, decide_true, ite_true]
        omega
  · rintro ⟨y, rfl⟩ e
    have same : (Cycles.next len e).1 = e.1 := rfl
    rw [Cycles.mem_matching, Cycles.mem_matching, Cycles.next_parity, same]
    cases y e.1 <;> simp <;> omega

end GroupMatching
