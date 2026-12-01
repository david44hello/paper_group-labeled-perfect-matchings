/-
Counting in the cyclotomic quotient ring, and the identities of Subcase II-B.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.WordSums
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement
open Polynomial

/-! ### The ring `F_ℓ[X] / Φ_p` -/

abbrev CycRing (p ℓ : ℕ) : Type := AdjoinRoot (cyclotomic p (ZMod ℓ))

namespace CycRing

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]

noncomputable abbrev zeta : CycRing p ℓ := AdjoinRoot.root _

noncomputable def basis : PowerBasis (ZMod ℓ) (CycRing p ℓ) :=
  AdjoinRoot.powerBasis' (cyclotomic.monic p (ZMod ℓ))

lemma basis_dim : (basis p ℓ).dim = p - 1 := by
  change (cyclotomic p (ZMod ℓ)).natDegree = p - 1
  rw [natDegree_cyclotomic, Nat.totient_prime Fact.out]

omit [Fact (Nat.Prime p)] in
lemma finite : Finite (CycRing p ℓ) :=
  haveI := (basis p ℓ).finite
  Module.finite_of_finite (ZMod ℓ)

lemma nontrivial : Nontrivial (CycRing p ℓ) := by
  have hp : p.Prime := Fact.out
  refine AdjoinRoot.nontrivial _ ?_
  rw [degree_cyclotomic, Nat.totient_prime hp]
  have := hp.two_le
  exact_mod_cast (show p - 1 ≠ 0 by omega)

lemma geom_sum_zeta : ∑ i ∈ Finset.range p, zeta p ℓ ^ i = 0 := by
  have h := AdjoinRoot.eval₂_root (cyclotomic p (ZMod ℓ))
  have e := congrArg (eval₂ (AdjoinRoot.of (cyclotomic p (ZMod ℓ))) (zeta p ℓ))
    (cyclotomic_prime (ZMod ℓ) p)
  have e' := h.symm.trans e
  rw [eval₂_finsetSum] at e'
  simp only [eval₂_X_pow] at e'
  exact e'.symm

lemma zeta_pow_p : zeta p ℓ ^ p = 1 := by
  have h := mul_geom_sum (zeta p ℓ) p
  rw [geom_sum_zeta, mul_zero] at h
  exact sub_eq_zero.mp h.symm

lemma isUnit_zeta : IsUnit (zeta p ℓ) :=
  IsUnit.of_pow_eq_one (zeta_pow_p p ℓ) (Fact.out : p.Prime).ne_zero

omit [Fact (Nat.Prime p)] in
lemma natCast_ell : (ℓ : CycRing p ℓ) = 0 := by
  rw [← map_natCast (algebraMap (ZMod ℓ) (CycRing p ℓ)), ZMod.natCast_self, map_zero]

omit [Fact (Nat.Prime p)] in
lemma isUnit_natCast (k : ℕ) (hk : ¬ ℓ ∣ k) : IsUnit (k : CycRing p ℓ) := by
  have h : (k : ZMod ℓ) ≠ 0 := fun e => hk ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have := (isUnit_iff_ne_zero.mpr h).map (algebraMap (ZMod ℓ) (CycRing p ℓ))
  rwa [map_natCast] at this

lemma isUnit_zeta_sub_one (hne : ℓ ≠ p) : IsUnit (zeta p ℓ - 1) := by
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have unit : IsUnit (p : CycRing p ℓ) :=
    isUnit_natCast p ℓ p fun d => hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp d)
  have key : (zeta p ℓ - 1) * ∑ i ∈ Finset.range p, ∑ k ∈ Finset.range i, zeta p ℓ ^ k
      = -(p : CycRing p ℓ) := by
    rw [Finset.mul_sum]
    simp only [mul_geom_sum]
    rw [Finset.sum_sub_distrib, geom_sum_zeta, Finset.sum_const, Finset.card_range, nsmul_one,
      zero_sub]
  exact isUnit_of_mul_isUnit_left (key ▸ unit.neg)

/-- The difference of two classes of exponents is read off the coefficient of `1`. -/
lemma count_eq {A : Type} [Fintype A] (E : A → ℕ) (K : ℕ)
    (hsum : ∑ a, zeta p ℓ ^ E a = (K : CycRing p ℓ)) :
    (K : ZMod ℓ) = (Nat.card {a // (E a : ZMod p) = 0} : ZMod ℓ)
      - Nat.card {a // (E a : ZMod p) = ((p - 1 : ℕ) : ZMod p)} := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  set N : ℕ → ℕ := fun r => (Finset.univ.filter fun a => E a % p = r).card with hN
  have grouped : ∑ a, zeta p ℓ ^ E a = ∑ r ∈ Finset.range p, (N r : CycRing p ℓ) * zeta p ℓ ^ r := by
    have reduce : ∀ a, zeta p ℓ ^ E a = zeta p ℓ ^ (E a % p) :=
      fun a => pow_eq_pow_mod _ (zeta_pow_p p ℓ)
    simp only [reduce]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => E a % p) (t := Finset.range p)
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => zeta p ℓ ^ r)
      (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const, nsmul_eq_mul]
  have split : Finset.range p = Finset.range (p - 1 + 1) := by
    congr 1
    omega
  have last : zeta p ℓ ^ (p - 1) = -∑ r ∈ Finset.range (p - 1), zeta p ℓ ^ r := by
    have h := geom_sum_zeta p ℓ
    rw [split, Finset.sum_range_succ] at h
    linear_combination h
  let coeff : ℕ → ZMod ℓ := fun r => (N r : ZMod ℓ) - N (p - 1) - if r = 0 then (K : ZMod ℓ) else 0
  have relation : ∑ r ∈ Finset.range (p - 1), coeff r • zeta p ℓ ^ r = 0 := by
    have h := grouped
    rw [hsum, split, Finset.sum_range_succ, last] at h
    have single : ∑ r ∈ Finset.range (p - 1),
        (if r = 0 then (K : CycRing p ℓ) else 0) * zeta p ℓ ^ r = K := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr
        simp [hr]
      · intro h0
        exact absurd (Finset.mem_range.mpr (by omega : 0 < p - 1)) h0
    have expand : ∀ r, coeff r • zeta p ℓ ^ r
        = (N r : CycRing p ℓ) * zeta p ℓ ^ r - (N (p - 1) : CycRing p ℓ) * zeta p ℓ ^ r
          - (if r = 0 then (K : CycRing p ℓ) else 0) * zeta p ℓ ^ r := by
      intro r
      simp only [coeff, Algebra.smul_def, map_sub, map_natCast, apply_ite (algebraMap _ _),
        map_zero]
      ring
    simp only [expand]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, single, ← Finset.mul_sum]
    linear_combination -h
  have zero : coeff 0 = 0 := by
    have indep := (basis p ℓ).basis.linearIndependent
    rw [Fintype.linearIndependent_iff] at indep
    have h := indep (fun i => coeff i.val) (by
      have powers : ∀ i, (basis p ℓ).basis i = zeta p ℓ ^ i.val := fun i => by
        rw [PowerBasis.basis_eq_pow]
        rfl
      simp only [powers]
      rw [Fin.sum_univ_eq_sum_range (fun r => coeff r • zeta p ℓ ^ r), basis_dim]
      exact relation)
    exact h ⟨0, by rw [basis_dim]; omega⟩
  have zeroClass : ∀ a, ((E a : ZMod p) = 0 ↔ E a % p = 0) := by
    intro a
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have lastClass : ∀ a, ((E a : ZMod p) = ((p - 1 : ℕ) : ZMod p) ↔ E a % p = p - 1) := by
    intro a
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  have card0 : Nat.card {a // (E a : ZMod p) = 0} = N 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun a _ => zeroClass a)
  have card1 : Nat.card {a // (E a : ZMod p) = ((p - 1 : ℕ) : ZMod p)} = N (p - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun a _ => lastClass a)
  rw [card0, card1]
  simp only [coeff, ite_true] at zero
  linear_combination -zero

end CycRing

/-! ### Central commutators -/

lemma central_commutator_pow {Γ : Type} [Group Γ] (a b : Γ) (h : ⁅a, b⁆ ∈ Subgroup.center Γ)
    (s t : ℕ) : ⁅a ^ s, b ^ t⁆ = ⁅a, b⁆ ^ (s * t) := by
  set z := ⁅a, b⁆ with hz
  have comm : ∀ g : Γ, Commute z g := fun g => (Subgroup.mem_center_iff.mp h g).symm
  have one : a * b * a⁻¹ = z * b := by
    rw [hz, commutatorElement_def]
    group
  have pow : ∀ t : ℕ, a * b ^ t * a⁻¹ = z ^ t * b ^ t := by
    intro t
    rw [← conj_pow, one, (comm b).mul_pow]
  have both : ∀ s : ℕ, a ^ s * b ^ t * (a ^ s)⁻¹ = z ^ (s * t) * b ^ t := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have step : a ^ (s + 1) * b ^ t * (a ^ (s + 1))⁻¹
          = a * (a ^ s * b ^ t * (a ^ s)⁻¹) * a⁻¹ := by
        rw [pow_succ' a s, mul_inv_rev]
        simp only [mul_assoc]
      have slide : a * (z ^ (s * t) * b ^ t) * a⁻¹ = z ^ (s * t) * (a * b ^ t * a⁻¹) := by
        simp only [← mul_assoc]
        rw [((comm a).pow_left (s * t)).eq]
      rw [step, ih, slide, pow, ← mul_assoc, ← pow_add, Nat.succ_mul]
  rw [commutatorElement_def, both, mul_inv_cancel_right]

lemma list_prod_map_pow {Γ α : Type} [Monoid Γ] (z : Γ) (L : List α) (f : α → ℕ) :
    (L.map fun a => z ^ f a).prod = z ^ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, pow_add]

/-! ### Subcase II-B -/

/-- The exponent of one edge gadget: `s` on the first matching, `t` on the matching `second`. -/
def gadgetExp (d second : ℕ) (k : Fin d) (s t : ℕ) : ℕ :=
  (if k.val = 0 then s else 0) + (if k.val = second then t else 0)

lemma sum_gadgetExp {R : Type} [CommRing R] (ζ : R) (d second : ℕ) (h0 : 0 < second)
    (hs : second < d) (s t : ℕ) :
    ∑ k : Fin d, ζ ^ gadgetExp d second k s t = (d : R) + (ζ ^ s - 1) + (ζ ^ t - 1) := by
  have term : ∀ k : Fin d, ζ ^ gadgetExp d second k s t
      = 1 + (if k = ⟨0, h0.trans hs⟩ then ζ ^ s - 1 else 0)
        + (if k = ⟨second, hs⟩ then ζ ^ t - 1 else 0) := by
    intro k
    unfold gadgetExp
    simp only [Fin.ext_iff]
    by_cases h : k.val = 0
    · simp [h, h0.ne]
    by_cases h' : k.val = second
    · simp [h', h0.ne']
    simp [h, h']
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]

section Nilpotent

variable {Γ : Type} [Group Γ]

lemma nilpotent_block_value (a b : Γ) (h : ⁅a, b⁆ ∈ Subgroup.center Γ) (s1 t1 s2 t2 exponent : ℕ) :
    a ^ s1 * (b ^ t1 * (a⁻¹ ^ s1 * (b⁻¹ ^ t1 * (a ^ s2 * ((b ^ exponent) ^ t2 *
      (a⁻¹ ^ s2 * (b⁻¹ ^ exponent) ^ t2))))))
      = ⁅a, b⁆ ^ (s1 * t1 + s2 * (exponent * t2)) := by
  have first := central_commutator_pow a b h s1 t1
  have second := central_commutator_pow a b h s2 (exponent * t2)
  rw [commutatorElement_def (a ^ s1)] at first
  rw [commutatorElement_def (a ^ s2)] at second
  rw [pow_add, ← first, ← second]
  simp only [inv_pow, ← pow_mul, mul_assoc]

variable [Finite Γ]

omit [Finite Γ] in
lemma nilpotent_wordEval {n m : ℕ} (H : EdgeList n m) (copies d second exponent : ℕ) (a b : Γ)
    (h : ⁅a, b⁆ ∈ Subgroup.center Γ)
    (z : ∀ j, Fin (twoThen (Fin n) (Fin m × Fin copies) d j)) (x : Fin n → Fin 2)
    (k : Fin m × Fin copies → Fin d) (hx : ∀ i, z (.inl i) = x i) (hk : ∀ i, z (.inr i) = k i) :
    wordEval (nilpotentWord H copies d second exponent a b) z
      = ⁅a, b⁆ ^ ∑ w : Fin m × Fin copies,
          gadgetExp d second (k w) (1 - (x (H w.1).1).val) (exponent * (1 - (x (H w.1).2).val)) := by
  have block : ∀ (j : Fin m) (c : Fin copies), wordEval
      [onMatching (.inr (j, c)) 0 a, coPowLetter (.inl (H j).1) b,
        onMatching (.inr (j, c)) 0 a⁻¹, coPowLetter (.inl (H j).1) b⁻¹,
        onMatching (.inr (j, c)) second a, coPowLetter (.inl (H j).2) (b ^ exponent),
        onMatching (.inr (j, c)) second a⁻¹, coPowLetter (.inl (H j).2) (b⁻¹ ^ exponent)] z
      = ⁅a, b⁆ ^ gadgetExp d second (k (j, c)) (1 - (x (H j).1).val)
          (exponent * (1 - (x (H j).2).val)) := by
    intro j c
    have on : ∀ (target : ℕ) (g : Γ),
        (onMatching (n := twoThen (Fin n) (Fin m × Fin copies) d) (.inr (j, c)) target g).eval z
          = g ^ (if (k (j, c)).val = target then 1 else 0) := by
      intro target g
      change (if (z (.inr (j, c))).val = target then g else 1) = _
      rw [hk]
      split_ifs <;> simp
    have co : ∀ (i : Fin n) (g : Γ),
        (coPowLetter (n := twoThen (Fin n) (Fin m × Fin copies) d) (.inl i) g).eval z
          = g ^ (1 - (x i).val) := by
      intro i g
      change (if (z (.inl i) : Fin 2).val = 0 then g else 1) = _
      rw [show (z (.inl i) : Fin 2) = x i from hx i]
      have two : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
      rcases two (x i) with e | e <;> simp [e]
    simp only [wordEval_cons, wordEval_nil, mul_one, on, co]
    rw [nilpotent_block_value a b h]
    congr 1
    unfold gadgetExp
    split_ifs <;> simp
  unfold nilpotentWord
  rw [wordEval_flatMap]
  have row : ∀ j : Fin m, wordEval ((List.finRange copies).flatMap fun c =>
      [onMatching (.inr (j, c)) 0 a, coPowLetter (.inl (H j).1) b,
        onMatching (.inr (j, c)) 0 a⁻¹, coPowLetter (.inl (H j).1) b⁻¹,
        onMatching (.inr (j, c)) second a, coPowLetter (.inl (H j).2) (b ^ exponent),
        onMatching (.inr (j, c)) second a⁻¹, coPowLetter (.inl (H j).2) (b⁻¹ ^ exponent)]) z
      = ⁅a, b⁆ ^ ∑ c : Fin copies, gadgetExp d second (k (j, c)) (1 - (x (H j).1).val)
          (exponent * (1 - (x (H j).2).val)) := by
    intro j
    rw [wordEval_flatMap, Fin.sum_univ_def, ← list_prod_map_pow]
    exact congrArg List.prod (List.map_congr_left fun c _ => block j c)
  rw [Fintype.sum_prod_type, Fin.sum_univ_def, ← list_prod_map_pow]
  exact congrArg List.prod (List.map_congr_left fun j _ => row j)

end Nilpotent

/-- Subcase II-B in general form: it is enough that the gadget sum, raised to the order of the
unit group, is the indicator that the edge is not inside the chosen set. -/
lemma subcase_II_B_general (p ℓ d second exponent : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (copies : ℕ)
    (indicator : ∀ xu xv : Fin 2,
      (∑ k : Fin d, CycRing.zeta p ℓ ^ gadgetExp d second k (1 - xu.val) (exponent * (1 - xv.val)))
        ^ copies = if xu = 1 ∧ xv = 1 then 0 else 1)
    (Γ : Type) [Group Γ] [Finite Γ] (a b : Γ) (hz : ⁅a, b⁆ ∈ Subgroup.center Γ)
    (hord : orderOf ⁅a, b⁆ = p) {n m : ℕ} (H : EdgeList n m) :
    (indepCount H : ZMod ℓ) =
      (wordCount (nilpotentWord H copies d second exponent a b) 1 : ZMod ℓ) -
        wordCount (nilpotentWord H copies d second exponent a b) (⁅a, b⁆ ^ (p - 1)) := by
  classical
  have hp : p.Prime := Fact.out
  let A := (Fin n → Fin 2) × (Fin m × Fin copies → Fin d)
  let E : A → ℕ := fun w => ∑ i : Fin m × Fin copies,
    gadgetExp d second (w.2 i) (1 - (w.1 (H i.1).1).val) (exponent * (1 - (w.1 (H i.1).2).val))
  let e : (∀ j, Fin (twoThen (Fin n) (Fin m × Fin copies) d j)) ≃ A :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) (Fin m × Fin copies) d j)
  have value : ∀ z, wordEval (nilpotentWord H copies d second exponent a b) z
      = ⁅a, b⁆ ^ E (e z) := fun z =>
    nilpotent_wordEval H copies d second exponent a b hz z (e z).1 (e z).2 (fun _ => rfl)
      (fun _ => rfl)
  have count : ∀ r : ℕ, wordCount (nilpotentWord H copies d second exponent a b) (⁅a, b⁆ ^ r)
      = Nat.card {w : A // (E w : ZMod p) = (r : ZMod p)} := by
    intro r
    rw [wordCount_eq_natCard]
    refine Nat.card_congr (e.subtypeEquiv fun z => ?_)
    rw [value, pow_eq_pow_iff_modEq, hord, ZMod.natCast_eq_natCast_iff]
  have one := count 0
  rw [pow_zero, Nat.cast_zero] at one
  rw [one, count (p - 1)]
  refine CycRing.count_eq p ℓ E (indepCount H) ?_
  have factor : ∀ x : Fin n → Fin 2,
      ∑ k : Fin m × Fin copies → Fin d, CycRing.zeta p ℓ ^ E (x, k)
        = if ∀ j, ¬(x (H j).1 = 1 ∧ x (H j).2 = 1) then 1 else 0 := by
    intro x
    simp only [E, ← Finset.prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum (fun (i : Fin m × Fin copies) (k : Fin d) =>
      CycRing.zeta p ℓ ^ gadgetExp d second k (1 - (x (H i.1).1).val)
        (exponent * (1 - (x (H i.1).2).val))), Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, indicator]
    by_cases h : ∀ j, ¬(x (H j).1 = 1 ∧ x (H j).2 = 1)
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun j _ => ite_eq_right (h j)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_left hj)
  rw [Fintype.sum_prod_type]
  simp only [factor]
  rw [Finset.sum_boole]
  congr 1
  unfold indepCount
  refine Finset.card_equiv (Equiv.piCongrRight fun _ : Fin n => finTwoEquiv) fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun j => ?_
  have pair : ∀ s t : Fin 2, ¬(s = 1 ∧ t = 1) ↔ ¬(finTwoEquiv s = true ∧ finTwoEquiv t = true) := by
    decide
  exact pair _ _

theorem subcase_II_B_odd_proved (p ℓ : ℕ) (hp : p.Prime) (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hne : ℓ ≠ p) :
    ∃ copies : ℕ, 1 ≤ copies ∧
      ∀ (Γ : Type) [Group Γ] [Finite Γ] (a b : Γ), ⁅a, b⁆ ∈ Subgroup.center Γ →
        orderOf ⁅a, b⁆ = p → ∀ {n m : ℕ} (H : EdgeList n m),
          (indepCount H : ZMod ℓ) =
            (wordCount (nilpotentWord H copies ℓ (ℓ - 1) 1 a b) 1 : ZMod ℓ) -
              wordCount (nilpotentWord H copies ℓ (ℓ - 1) 1 a b) (⁅a, b⁆ ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have := CycRing.finite p ℓ
  have := CycRing.nontrivial p ℓ
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  refine ⟨Nat.card (CycRing p ℓ)ˣ, Nat.card_pos, fun Γ _ _ a b hz hord n m H => ?_⟩
  refine subcase_II_B_general p ℓ ℓ (ℓ - 1) 1 _ (fun xu xv => ?_) Γ a b hz hord H
  rw [sum_gadgetExp _ _ _ (by omega) (by omega), CycRing.natCast_ell, zero_add]
  have unit : IsUnit (CycRing.zeta p ℓ - 1) := CycRing.isUnit_zeta_sub_one p ℓ hne
  have two : IsUnit (2 : CycRing p ℓ) := by
    have := CycRing.isUnit_natCast p ℓ 2 fun d => by
      have := Nat.le_of_dvd two_pos d
      omega
    exact_mod_cast this
  have power : ∀ y : CycRing p ℓ, IsUnit y → y ^ Nat.card (CycRing p ℓ)ˣ = 1 := by
    intro y hy
    have h := congrArg Units.val (pow_card_eq_one' (x := hy.unit))
    rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
  have cases : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  rcases cases xu with rfl | rfl <;> rcases cases xv with rfl | rfl
  · rw [ite_eq_right (by decide)]
    refine power _ ?_
    have e : CycRing.zeta p ℓ ^ (1 - (0 : Fin 2).val) - 1
        + (CycRing.zeta p ℓ ^ (1 * (1 - (0 : Fin 2).val)) - 1) = 2 * (CycRing.zeta p ℓ - 1) := by
      simp
      ring
    rw [e]
    exact two.mul unit
  · rw [ite_eq_right (by decide)]
    refine power _ ?_
    simpa using unit
  · rw [ite_eq_right (by decide)]
    refine power _ ?_
    simpa using unit
  · rw [ite_eq_left (by decide)]
    have e : CycRing.zeta p ℓ ^ (1 - (1 : Fin 2).val) - 1
        + (CycRing.zeta p ℓ ^ (1 * (1 - (1 : Fin 2).val)) - 1) = 0 := by simp
    rw [e]
    exact zero_pow Nat.card_pos.ne'

theorem subcase_II_B_two_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ copies : ℕ, 1 ≤ copies ∧
      ∀ (Γ : Type) [Group Γ] [Finite Γ] (a b : Γ), ⁅a, b⁆ ∈ Subgroup.center Γ →
        orderOf ⁅a, b⁆ = p → ∀ {n m : ℕ} (H : EdgeList n m),
          (indepCount H : ZMod 2) =
            (wordCount (nilpotentWord H copies 2 1 2 a b) 1 : ZMod 2) -
              wordCount (nilpotentWord H copies 2 1 2 a b) (⁅a, b⁆ ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := CycRing.finite p 2
  have := CycRing.nontrivial p 2
  have hne : (2 : ℕ) ≠ p := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  refine ⟨Nat.card (CycRing p 2)ˣ, Nat.card_pos, fun Γ _ _ a b hz hord n m H => ?_⟩
  refine subcase_II_B_general p 2 2 1 2 _ (fun xu xv => ?_) Γ a b hz hord H
  rw [sum_gadgetExp _ _ _ one_pos one_lt_two]
  have two : (2 : CycRing p 2) = 0 := by exact_mod_cast CycRing.natCast_ell p 2
  rw [Nat.cast_two, two, zero_add]
  have unit : IsUnit (CycRing.zeta p 2 + 1) := by
    have e : CycRing.zeta p 2 + 1 = CycRing.zeta p 2 - 1 := by linear_combination two
    rw [e]
    exact CycRing.isUnit_zeta_sub_one p 2 hne
  have power : ∀ y : CycRing p 2, IsUnit y → y ^ Nat.card (CycRing p 2)ˣ = 1 := by
    intro y hy
    have h := congrArg Units.val (pow_card_eq_one' (x := hy.unit))
    rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
  have cases : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  rcases cases xu with rfl | rfl <;> rcases cases xv with rfl | rfl
  · rw [ite_eq_right (by decide)]
    refine power _ ?_
    have e : CycRing.zeta p 2 ^ (1 - (0 : Fin 2).val) - 1
        + (CycRing.zeta p 2 ^ (2 * (1 - (0 : Fin 2).val)) - 1)
        = CycRing.zeta p 2 * (CycRing.zeta p 2 + 1) := by
      simp
      linear_combination (-1 : CycRing p 2) * two
    rw [e]
    exact (CycRing.isUnit_zeta p 2).mul unit
  · rw [ite_eq_right (by decide)]
    refine power _ ?_
    have e : CycRing.zeta p 2 ^ (1 - (0 : Fin 2).val) - 1
        + (CycRing.zeta p 2 ^ (2 * (1 - (1 : Fin 2).val)) - 1) = CycRing.zeta p 2 + 1 := by
      simp
      linear_combination (-1 : CycRing p 2) * two
    rw [e]
    exact unit
  · rw [ite_eq_right (by decide)]
    refine power _ ?_
    have e : CycRing.zeta p 2 ^ (1 - (1 : Fin 2).val) - 1
        + (CycRing.zeta p 2 ^ (2 * (1 - (0 : Fin 2).val)) - 1) = (CycRing.zeta p 2 + 1) ^ 2 := by
      simp
      linear_combination (-(CycRing.zeta p 2 + 1)) * two
    rw [e]
    exact unit.pow 2
  · rw [ite_eq_left (by decide)]
    have e : CycRing.zeta p 2 ^ (1 - (1 : Fin 2).val) - 1
        + (CycRing.zeta p 2 ^ (2 * (1 - (1 : Fin 2).val)) - 1) = 0 := by simp
    rw [e]
    exact zero_pow Nat.card_pos.ne'

end GroupMatching
