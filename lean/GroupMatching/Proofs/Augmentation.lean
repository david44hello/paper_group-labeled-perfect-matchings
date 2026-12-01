/-
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

The augmentation ideal of the group algebra of a finite `p`-group is nilpotent whenever `p` is
nilpotent in the coefficient ring: every product of `e * |G|` elements of augmentation zero vanishes.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open MonoidAlgebra

namespace GroupMatching

universe u v

variable {R : Type u} [CommRing R] {p : ℕ}

/-- The augmentation map of a group algebra: the sum of the coefficients. -/
noncomputable def aug (R : Type u) [CommRing R] (G : Type v) [Group G] :
    MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.lift R R G 1

@[simp] lemma aug_single (G : Type v) [Group G] (g : G) (r : R) : aug R G (single g r) = r := by
  simp [aug, MonoidAlgebra.lift_single]

lemma aug_mapDomain {G H : Type v} [Group G] [Group H] (f : G →* H) (x : MonoidAlgebra R G) :
    aug R H (mapDomainRingHom R f x) = aug R G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single m r => simp [mapDomainRingHom, mapDomain_single]

lemma eq_zero_of_aug_of_subsingleton {G : Type v} [Group G] [Subsingleton G]
    (x : MonoidAlgebra R G) (hx : aug R G x = 0) : x = 0 := by
  have key : ∀ y : MonoidAlgebra R G, y = single 1 (aug R G y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
        conv_lhs => rw [ha, hb]
        rw [map_add, single_add]
    | single m r => rw [aug_single, Subsingleton.elim m 1]
  rw [key x, hx, single_zero]

lemma natCast_dvd_mul_left {A : Type*} [Ring A] {n : ℕ} {a : A} (h : (n : A) ∣ a) (b : A) :
    (n : A) ∣ b * a := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨b * c, by rw [← mul_assoc, ← (Nat.cast_commute n b).eq, mul_assoc]⟩

/-- `(g - 1) ^ p` is divisible by `p` when `g ^ p = 1`. -/
lemma natCast_dvd_sub_one_pow {A : Type*} [Ring A] (hp : p.Prime) {g : A} (hg : g ^ p = 1) :
    (p : A) ∣ (g - 1) ^ p := by
  open Polynomial in
  have key : ∃ h : Polynomial ℤ, (X - 1 : Polynomial ℤ) ^ p = (X ^ p - 1) + (p : Polynomial ℤ) * h := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (X : Polynomial ℤ) (-1)
    obtain ⟨c, hc⟩ : ∃ c : Polynomial ℤ, (-1 : Polynomial ℤ) ^ p = -1 + (p : Polynomial ℤ) * c := by
      rcases hp.eq_two_or_odd' with h2 | hodd
      · exact ⟨1, by subst h2; norm_num⟩
      · exact ⟨0, by rw [hodd.neg_one_pow]; simp⟩
    refine ⟨c + X * (-1) * r, ?_⟩
    rw [sub_eq_add_neg, hr, hc]
    ring
  obtain ⟨h, hh⟩ := key
  have := congrArg (Polynomial.aeval (R := ℤ) g) hh
  simp only [map_pow, map_sub, map_add, map_mul, Polynomial.aeval_X, map_one, map_natCast, hg,
    sub_self, zero_add] at this
  exact ⟨_, this⟩

/-- The main induction: `p ^ n` elements of augmentation zero of the group algebra of a group of
order `p ^ n` have a product divisible by `p`. -/
theorem natCast_dvd_prod_of_aug (hp : p.Prime) :
    ∀ (n : ℕ) (G : Type v) [Group G] [Finite G], Nat.card G = p ^ n →
      ∀ l : List (MonoidAlgebra R G), (∀ x ∈ l, aug R G x = 0) → p ^ n ≤ l.length →
        (p : MonoidAlgebra R G) ∣ l.prod := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n with
  | zero =>
    intro G _ _ hcard l hl hlen
    rw [pow_zero] at hcard hlen
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    match l, hl, hlen with
    | x :: t, hl, _ =>
      rw [List.prod_cons, eq_zero_of_aug_of_subsingleton x (hl x (by simp)), zero_mul]
      exact dvd_zero _
  | succ n ih =>
    intro G _ _ hcard l hl hlen
    have hG : IsPGroup p G := IsPGroup.of_card hcard
    have : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]
      exact Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt
    -- a central element `z` of order `p`
    have hZ : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    obtain ⟨k, hk, hkc⟩ := (hG.to_subgroup (Subgroup.center G)).nontrivial_iff_card.mp hZ
    have hpdvd : p ∣ Nat.card (Subgroup.center G) := by
      rw [hkc]; exact dvd_pow_self p hk.ne'
    obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' p hpdvd
    set z : G := (z0 : G) with hz_def
    have hzord : orderOf z = p := by rw [hz_def, Subgroup.orderOf_coe]; exact hz0
    have hzc : ∀ g : G, g * z = z * g := fun g => Subgroup.mem_center_iff.mp z0.2 g
    set H : Subgroup G := Subgroup.zpowers z with hH
    have : H.Normal := by
      refine ⟨fun a ha g => ?_⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      have hc : Commute g (z ^ m) := Commute.zpow_right (hzc g) m
      rw [hc.eq, mul_inv_cancel_right]
      exact Subgroup.zpow_mem_zpowers z m
    have hQcard : Nat.card (G ⧸ H) = p ^ n := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      have h2 : Nat.card H = p := by rw [hH, Nat.card_zpowers, hzord]
      rw [hcard, h2, pow_succ] at h1
      exact (Nat.eq_of_mul_eq_mul_right hp.pos h1).symm
    set φ := mapDomainRingHom R (QuotientGroup.mk' H) with hφ
    set σ : G ⧸ H → G := Quotient.out with hσ
    set ζ : MonoidAlgebra R G := MonoidAlgebra.of R G z - 1 with hζ
    have hζc : ∀ a : MonoidAlgebra R G, Commute ζ a := fun a =>
      (MonoidAlgebra.of_commute (fun g => (hzc g).symm) a).sub_left (Commute.one_left a)
    -- every element is a lift of its image plus a multiple of `z - 1`
    have decomp : ∀ x : MonoidAlgebra R G, ∃ w, x = mapDomain σ (φ x) + ζ * w := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨wa, hwa⟩ := ha
        obtain ⟨wb, hwb⟩ := hb
        refine ⟨wa + wb, ?_⟩
        conv_lhs => rw [hwa, hwb]
        rw [map_add, mapDomain_add, mul_add]
        abel
      | single g r =>
        obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
        have hmem : (h : G)⁻¹ ∈ Submonoid.powers z :=
          (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers.mpr (H.inv_mem h.2)
        obtain ⟨m, hm⟩ := hmem
        have hm' : z ^ m = (h : G)⁻¹ := hm
        set s : G := σ (QuotientGroup.mk' H g) with hs
        have hs' : s = g * h := hh
        have hg : g = z ^ m * s := by
          have hc : Commute (z ^ m) s := Commute.pow_left (hzc s).symm m
          rw [hc.eq, hm', hs', mul_inv_cancel_right]
        have himg : mapDomain σ (φ (single g r)) = single s r := by
          simp [hφ, mapDomainRingHom, mapDomain_single, hs]
        have hsg : single g r = (MonoidAlgebra.of R G z) ^ m * single s r := by
          rw [← map_pow, of_apply, single_mul_single, one_mul, ← hg]
        refine ⟨(∑ i ∈ Finset.range m, (MonoidAlgebra.of R G z) ^ i) * single s r, ?_⟩
        rw [himg, hζ, ← mul_assoc, mul_geom_sum, sub_mul, one_mul, ← hsg]
        abel
    have blocks : ∀ (k : ℕ) (l' : List (MonoidAlgebra R G)), (∀ x ∈ l', aug R G x = 0) →
        k * p ^ n ≤ l'.length → ∃ w t, l'.prod = ζ ^ k * w + t ∧ (p : MonoidAlgebra R G) ∣ t := by
      intro k
      induction k with
      | zero => intro l' _ _; exact ⟨l'.prod, 0, by simp, dvd_zero _⟩
      | succ k ihk =>
        intro l' hl' hlen'
        rw [Nat.succ_mul] at hlen'
        have hfirst : (p : MonoidAlgebra R (G ⧸ H)) ∣ φ ((l'.take (p ^ n)).prod) := by
          rw [map_list_prod]
          refine ih (G ⧸ H) hQcard _ (fun y hy => ?_) ?_
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            rw [hφ, aug_mapDomain]
            exact hl' x (List.mem_of_mem_take hx)
          · rw [List.length_map, List.length_take]
            omega
        obtain ⟨y, hy⟩ := hfirst
        obtain ⟨a, ha⟩ := decomp ((l'.take (p ^ n)).prod)
        obtain ⟨w, t, hw, ht⟩ := ihk (l'.drop (p ^ n)) (fun x hx => hl' x (List.mem_of_mem_drop hx))
          (by rw [List.length_drop]; omega)
        have hlift : mapDomain σ (φ ((l'.take (p ^ n)).prod)) = (p : MonoidAlgebra R G) * mapDomain σ y := by
          rw [hy, ← nsmul_eq_mul, ← nsmul_eq_mul]
          exact map_nsmul (AddMonoidHom.mk' (mapDomain (R := R) σ) (mapDomain_add σ)) p y
        rw [hlift] at ha
        refine ⟨a * w, (p : MonoidAlgebra R G) * mapDomain σ y * (l'.drop (p ^ n)).prod + ζ * a * t,
          ?_, ?_⟩
        · have hsplit : l'.prod = (l'.take (p ^ n)).prod * (l'.drop (p ^ n)).prod :=
            (List.prod_take_mul_prod_drop l' (p ^ n)).symm
          rw [hsplit]
          conv_lhs => rw [ha]
          rw [add_mul]
          have hcomm : ζ * a * (ζ ^ k * w) = ζ ^ (k + 1) * (a * w) := by
            rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc a, ← ((hζc a).pow_left k).eq,
              mul_assoc]
          rw [← hcomm]
          conv_lhs => arg 2; rw [hw, mul_add]
          abel
        · exact dvd_add ((dvd_mul_right _ _).mul_right _) (natCast_dvd_mul_left ht _)
    obtain ⟨w, t, hw, ht⟩ := blocks p l hl (by rw [← pow_succ']; exact hlen)
    rw [hw]
    have hzp : (MonoidAlgebra.of R G z) ^ p = 1 := by
      rw [← map_pow, ← hzord, pow_orderOf_eq_one, map_one]
    exact dvd_add ((natCast_dvd_sub_one_pow hp hzp).mul_right w) ht

/-- Over a ring in which `p ^ e = 0`, the product of any `e * |G|` elements of augmentation zero
of the group algebra of a finite `p`-group `G` is zero. -/
theorem prod_eq_zero_of_aug (hp : p.Prime) {e : ℕ} (he : (p : R) ^ e = 0)
    (G : Type v) [Group G] [Finite G] (hG : IsPGroup p G)
    (l : List (MonoidAlgebra R G)) (hl : ∀ x ∈ l, aug R G x = 0)
    (hlen : e * Nat.card G ≤ l.length) : l.prod = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  have main : ∀ (k : ℕ) (l' : List (MonoidAlgebra R G)), (∀ x ∈ l', aug R G x = 0) →
      k * p ^ n ≤ l'.length → (p : MonoidAlgebra R G) ^ k ∣ l'.prod := by
    intro k
    induction k with
    | zero => intro l' _ _; simp
    | succ k ihk =>
      intro l' hl' hlen'
      rw [Nat.succ_mul] at hlen'
      obtain ⟨a, ha⟩ := natCast_dvd_prod_of_aug (R := R) hp n G hn (l'.take (p ^ n))
        (fun x hx => hl' x (List.mem_of_mem_take hx)) (by rw [List.length_take]; omega)
      obtain ⟨b, hb⟩ := ihk (l'.drop (p ^ n)) (fun x hx => hl' x (List.mem_of_mem_drop hx))
        (by rw [List.length_drop]; omega)
      refine ⟨a * b, ?_⟩
      rw [← List.prod_take_mul_prod_drop l' (p ^ n), ha, hb, pow_succ', mul_assoc, mul_assoc,
        ← mul_assoc a, ← ((Nat.cast_commute p a).pow_left k).eq, mul_assoc]
  have h0 : (p : MonoidAlgebra R G) ^ e = 0 := by
    have : (p : MonoidAlgebra R G) = algebraMap R (MonoidAlgebra R G) (p : R) := by
      rw [map_natCast]
    rw [this, ← map_pow, he, map_zero]
  have h := main e l hl (by rw [← hn]; exact hlen)
  rw [h0] at h
  exact zero_dvd_iff.mp h

end GroupMatching
