/-
Coordinates, order and noncommutativity of the Heisenberg group.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Examples
public import GroupMatching.Proofs.Classes

@[expose] public section

namespace GroupMatching

private def upper {R : Type} [CommRing R] (a b c : R) : Matrix.SpecialLinearGroup (Fin 3) R :=
  ⟨!![1, a, c; 0, 1, b; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

private lemma upper_mul {R : Type} [CommRing R] (a b c d e f : R) :
    upper a b c * upper d e f = upper (a+d) (b+e) (c+f+a*e) := by
  apply Subtype.ext
  change (upper a b c).1 * (upper d e f).1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private lemma upper_zero {R : Type} [CommRing R] :
    upper (0 : R) 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma upper_mem {R : Type} [CommRing R] (a b c : R) :
    upper a b c ∈ unitriangular3 R := by
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _) h)

private lemma upper_of_mem {R : Type} [CommRing R] {g : Matrix.SpecialLinearGroup (Fin 3) R}
    (h : g ∈ unitriangular3 R) : g = upper (g.1 0 1) (g.1 1 2) (g.1 0 2) := by
  obtain ⟨hd, hl⟩ := h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | apply hd | exact hl _ _ (by decide)

private lemma heisenberg_mem (p : ℕ) (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    g ∈ heisenberg p ↔ g ∈ unitriangular3 (ZMod p) := by
  refine ⟨fun h => ?_, fun hg => Subgroup.subset_closure hg⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => rw [← upper_zero]; apply upper_mem
  | mul x y _ _ hx hy =>
    rw [upper_of_mem hx, upper_of_mem hy, upper_mul]
    apply upper_mem
  | inv x _ hx =>
    obtain ⟨a,b,c,hx'⟩ : ∃ a b c, x = upper a b c := ⟨_,_,_,upper_of_mem hx⟩
    subst x
    have hi : (upper a b c)⁻¹ = upper (-a) (-b) (-c+a*b) := by
      apply inv_eq_of_mul_eq_one_right
      rw [upper_mul, ← upper_zero]
      congr 1 <;> ring
    rw [hi]
    apply upper_mem

/-- The three free matrix entries parametrize the Heisenberg group. -/
theorem ex_heisenberg_proved (p : ℕ) (hp : p.Prime) :
    (∀ g, g ∈ heisenberg p ↔ g ∈ unitriangular3 (ZMod p)) ∧ Nat.card (heisenberg p) = p ^ 3 ∧
      IsPGroup p (heisenberg p) ∧ ¬ IsAbelianGroup (heisenberg p) ∧ InCp (heisenberg p) p := by
  have : Fact p.Prime := ⟨hp⟩
  let u (a b c : ZMod p) : heisenberg p := ⟨upper a b c, (heisenberg_mem p _).2 (upper_mem ..)⟩
  let e : (ZMod p × ZMod p × ZMod p) ≃ heisenberg p :=
    { toFun := fun t => u t.1 t.2.1 t.2.2
      invFun := fun g => (g.1.1 0 1, g.1.1 1 2, g.1.1 0 2)
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (upper_of_mem ((heisenberg_mem p g).1 g.2)).symm }
  have hc : Nat.card (heisenberg p) = p ^ 3 := by
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, pow_succ, mul_assoc]
  have hP := IsPGroup.of_card hc
  refine ⟨heisenberg_mem p, hc, hP, ?_, sec_1_pgroup_mem_cp_proved _ p hp hP⟩
  intro hab
  have heq := congrArg Subtype.val (hab (u 1 0 0) (u 0 1 0))
  change upper (1 : ZMod p) 0 0 * upper 0 1 0 = upper 0 1 0 * upper 1 0 0 at heq
  rw [upper_mul, upper_mul] at heq
  have h := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) => g.1 0 2) heq
  simpa [upper] using h

/-- A group of odd prime-cubed order cannot be a two-group. -/
theorem ex_heisenberg_not_q4_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ¬ InQ4 (heisenberg p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨n, hn⟩ := h.1.exists_card_dvd_pow
  rw [(ex_heisenberg_proved p hp).2.1] at hn
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 3 ≠ 0)).trans hn)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  exact (Nat.not_odd_iff_even.mpr even_two) (this ▸ hodd)

end GroupMatching
