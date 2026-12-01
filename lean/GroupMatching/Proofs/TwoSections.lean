/-
`S_4` and `S_3 × A_4` have fixed-point-free sections at the primes 2 and 3.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Algebra
public import Mathlib

@[expose] public section

namespace GroupMatching

/-- A fixed-point-free section given by a finite subgroup of `Γ` itself. -/
lemma section_of_finset {Γ : Type} [Group Γ] (p : ℕ) (hp : p.Prime) (S : Finset Γ) (a : Γ)
    (one : (1 : Γ) ∈ S) (mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (inv : ∀ x ∈ S, x⁻¹ ∈ S)
    (nontrivial : ∃ x ∈ S, x ≠ 1) (comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (expo : ∀ x ∈ S, x ^ p = 1) (normal : ∀ x ∈ S, a * x * a⁻¹ ∈ S)
    (free : ∀ x ∈ S, a * x * a⁻¹ = x → x = 1) : HasFixedPointFreeSection Γ p := by
  let V0 : Subgroup Γ :=
    { carrier := S
      one_mem' := one
      mul_mem' := fun hx hy => mul _ hx _ hy
      inv_mem' := fun hx => inv _ hx }
  let e : Γ ≃* (⊤ : Subgroup Γ) ⧸ (⊥ : Subgroup (⊤ : Subgroup Γ)) :=
    Subgroup.topEquiv.symm.trans QuotientGroup.quotientBot.symm
  have mem : ∀ v, v ∈ V0.map e.toMonoidHom → ∃ x ∈ S, e x = v := by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  have image : ∀ x ∈ S, e x ∈ V0.map e.toMonoidHom := fun x hx => ⟨x, hx, rfl⟩
  refine ⟨⊤, ⊥, inferInstance, V0.map e.toMonoidHom, e a, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx, ne⟩ := nontrivial
    have := image x hx
    rw [h, Subgroup.mem_bot] at this
    exact ne (e.injective (this.trans (map_one e).symm))
  · intro v hv w hw
    obtain ⟨x, hx, rfl⟩ := mem v hv
    obtain ⟨y, hy, rfl⟩ := mem w hw
    rw [← map_mul, ← map_mul, comm x hx y hy]
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem v hv
    rw [← map_pow, expo x hx, map_one]
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem v hv
    rw [← map_inv, ← map_mul, ← map_mul]
    exact image _ (normal x hx)
  · intro v hv h
    obtain ⟨x, hx, rfl⟩ := mem v hv
    rw [← map_inv, ← map_mul, ← map_mul] at h
    rw [free x hx (e.injective h), map_one]

/-- The Klein four-group in `S_4`. -/
def kleinPerms : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

/-- The rotations of three points of `n ≥ 3` points. -/
def rotations3 : Finset (Equiv.Perm (Fin 3)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1}

def rotations4 : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1}

def threeCycleA4 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide⟩

def kleinA4 (g : Equiv.Perm (Fin 4)) (h : Equiv.Perm.sign g = 1) : alternatingGroup (Fin 4) :=
  ⟨g, Equiv.Perm.mem_alternatingGroup.mpr h⟩

def kleinAlt : Finset (alternatingGroup (Fin 4)) :=
  {1, kleinA4 (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide),
    kleinA4 (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide),
    kleinA4 (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide)}

theorem sec_6_two_sections_proved :
    (HasFixedPointFreeSection (Equiv.Perm (Fin 4)) 2 ∧
        HasFixedPointFreeSection (Equiv.Perm (Fin 4)) 3) ∧
      HasFixedPointFreeSection (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) 2 ∧
      HasFixedPointFreeSection (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) 3 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact section_of_finset 2 Nat.prime_two kleinPerms (Equiv.swap 0 1 * Equiv.swap 1 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact section_of_finset 3 Nat.prime_three rotations4 (Equiv.swap 0 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact section_of_finset 2 Nat.prime_two (kleinAlt.image fun k => (1, k)) (1, threeCycleA4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact section_of_finset 3 Nat.prime_three (rotations3.image fun s => (s, 1))
      (Equiv.swap 0 1, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end GroupMatching
