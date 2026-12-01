/-
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

For a finite abelian group `A` of order prime to `p` and any `e > 0` there is a finite local ring
of characteristic `p ^ e` and order `p ^ (e * s)` which carries an orthogonal system of characters
of `A`: the ring `(ℤ/p^e)[X]/(f)`, where `f` lifts the minimal polynomial of a root of unity.
-/
module

public import GroupMatching.Proofs.Indicator
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.NumberTheory.Basic
public import Mathlib.RingTheory.IntegralDomain

@[expose] public section

open Polynomial

namespace GroupMatching

theorem exists_charSystem (p : ℕ) [hp : Fact p.Prime] (e : ℕ) (he : 0 < e)
    (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] (hA : ¬ p ∣ Fintype.card A) :
    ∃ (R : Type) (_ : CommRing R) (_ : Finite R) (s : ℕ), 0 < s ∧ ∃ _ : IsLocalRing R,
      CharP R (p ^ e) ∧ Nat.card R = p ^ (e * s) ∧
      IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} ∧
      ∃ _ : Fintype (A →* Rˣ), Nonempty (CharSystem A R) := by
  set n := Monoid.exponent A with hn
  have hn0 : n ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hpn : ¬ p ∣ n := fun h =>
    hA (h.trans (by rw [← Nat.card_eq_fintype_card]; exact Group.exponent_dvd_nat_card))
  have : NeZero n := ⟨hn0⟩
  set K := AlgebraicClosure (ZMod p) with hK
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : NeZero (n : K) := ⟨fun h => hpn ((CharP.cast_eq_zero_iff K p n).mp h)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hzint : IsIntegral (ZMod p) z := Algebra.IsIntegral.isIntegral z
  set fbar := minpoly (ZMod p) z with hfbar
  have hfm : fbar.Monic := minpoly.monic hzint
  have hs : 0 < fbar.natDegree := minpoly.natDegree_pos hzint
  have hdvd : p ∣ p ^ e := dvd_pow_self p he.ne'
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he.ne' hp.out.one_lt⟩
  set c : ZMod (p ^ e) →+* ZMod p := ZMod.castHom hdvd (ZMod p) with hc
  have hcsurj : Function.Surjective c := ZMod.castHom_surjective hdvd
  obtain ⟨f, hfmap, hfdeg, hfmonic⟩ := lifts_and_natDegree_eq_and_monic
    (f := c) (p := fbar) ((mem_lifts _).mpr (map_surjective c hcsurj fbar)) hfm
  set R := AdjoinRoot f with hR
  set pb := AdjoinRoot.powerBasis' hfmonic with hpb
  have : Module.Finite (ZMod (p ^ e)) R := pb.finite
  have : Module.Free (ZMod (p ^ e)) R := Module.Free.of_basis pb.basis
  have : Finite R := Module.finite_of_finite (ZMod (p ^ e))
  have hrank : pb.dim = fbar.natDegree := by
    rw [← hfdeg]; rfl
  have hcard : Nat.card R = p ^ (e * fbar.natDegree) := by
    rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hrank,
      ← pow_mul]
  have : Nontrivial R := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact Nat.one_lt_pow (Nat.mul_ne_zero he.ne' hs.ne') hp.out.one_lt
  have : CharP R (p ^ e) := by
    have hinj : Function.Injective (algebraMap (ZMod (p ^ e)) R) :=
      FaithfulSMul.algebraMap_injective _ _
    exact charP_of_injective_algebraMap hinj (p ^ e)
  have hpe : (p : R) ^ e = 0 := by
    rw [← Nat.cast_pow]; exact CharP.cast_eq_zero R (p ^ e)
  -- reduction to the algebraic closure
  set i : ZMod (p ^ e) →+* K := (algebraMap (ZMod p) K).comp c with hi
  have heval : ∀ g : (ZMod (p ^ e))[X], g.eval₂ i z = aeval z (g.map c) := by
    intro g; rw [aeval_def, eval₂_map]
  have hfz : f.eval₂ i z = 0 := by rw [heval, hfmap]; exact minpoly.aeval _ _
  set π : R →+* K := AdjoinRoot.lift i z hfz with hπ
  have hker : ∀ x : R, π x = 0 → (p : R) ∣ x := by
    intro x hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [hπ, AdjoinRoot.lift_mk, heval] at hx
    obtain ⟨hbar, hh⟩ := minpoly.dvd (ZMod p) z hx
    obtain ⟨h, rfl⟩ := map_surjective c hcsurj hbar
    have hzero : (g - f * h).map c = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hfmap, hh, sub_self]
    have hC : C (p : ZMod (p ^ e)) ∣ g - f * h := by
      rw [C_dvd_iff_dvd_coeff]
      intro k
      have hk : c ((g - f * h).coeff k) = 0 := by
        rw [← coeff_map, hzero, coeff_zero]
      set a := (g - f * h).coeff k
      rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff] at hk
      obtain ⟨t, ht⟩ := hk
      exact ⟨(t : ZMod (p ^ e)), by rw [← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]⟩
    obtain ⟨q, hq⟩ := hC
    refine ⟨AdjoinRoot.mk f q, ?_⟩
    have hg : g = f * h + C (p : ZMod (p ^ e)) * q := by rw [← hq]; ring
    rw [hg, map_add, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, AdjoinRoot.mk_C,
      map_natCast]
  have hnil : ∀ x : R, π x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨y, hy⟩ := hker x hx
    exact ⟨e, by rw [hy, mul_pow, hpe, zero_mul]⟩
  have hunit : ∀ x : R, π x ≠ 0 → IsUnit x := by
    intro x hx
    have hrange : IsUnit (π.rangeRestrict x) := by
      have : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
      have hfield : IsField π.range := Finite.isField_of_domain _
      have h0 : π.rangeRestrict x ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨y, hy⟩ := hfield.mul_inv_cancel h0
      exact IsUnit.of_mul_eq_one y hy
    obtain ⟨y, hy⟩ := hrange.exists_right_inv
    obtain ⟨y, rfl⟩ := π.rangeRestrict_surjective y
    have h1 : π (x * y - 1) = 0 := by
      have := congrArg Subtype.val hy
      simp only [RingHom.coe_rangeRestrict, Subring.coe_mul, Subring.coe_one] at this
      rw [map_sub, map_mul, map_one, this, sub_self]
    have h2 : IsUnit (x * y) := by
      have := (hnil _ h1).isUnit_add_one
      rwa [sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  have : IsLocalRing R := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases ha : π a = 0
    · exact Or.inr (hunit _ (by rw [map_sub, map_one, ha, sub_zero]; exact one_ne_zero))
    · exact Or.inl (hunit _ ha)
  have hcast : ∀ k : ℕ, ¬ p ∣ k → IsUnit (k : R) := by
    intro k hk
    refine hunit _ ?_
    rw [map_natCast]
    exact fun h => hk ((CharP.cast_eq_zero_iff K p k).mp h)
  -- `n`-th roots of unity of `R` inject into `K`
  have hinj1 : ∀ w : R, w ^ n = 1 → π w = 1 → w = 1 := by
    intro w hw hπw
    set m := w - 1 with hm
    have hmnil : IsNilpotent m := hnil m (by rw [hm, map_sub, hπw, map_one, sub_self])
    obtain ⟨t, ht⟩ : ∃ t, (m + 1) ^ n = 1 + (n : R) * m + m ^ 2 * t := by
      clear hn0
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t * (m + 1) + (k : R), by rw [pow_succ, ht]; push_cast; ring⟩
    have hwm : m + 1 = w := by rw [hm, sub_add_cancel]
    rw [hwm, hw, add_assoc] at ht
    have h0 : m * ((n : R) + m * t) = 0 := by
      have := left_eq_add.mp ht
      linear_combination this
    have hu : IsUnit ((n : R) + m * t) :=
      ((Commute.all m t).isNilpotent_mul_right hmnil).isUnit_add_left_of_commute (hcast n hpn)
        (Commute.all _ _)
    have hm0 : m = 0 := hu.mul_left_eq_zero.mp h0
    rwa [hm, sub_eq_zero] at hm0
  -- a primitive `n`-th root of unity in `R`
  set x0 := AdjoinRoot.root f with hx0
  have hπx : π x0 = z := AdjoinRoot.lift_root _
  set ζ := x0 ^ p ^ (e - 1) with hζ
  have hζn : ζ ^ n = 1 := by
    have h1 : (p : R) ∣ x0 ^ n - 1 :=
      hker _ (by rw [map_sub, map_pow, hπx, hz.pow_eq_one, map_one, sub_self])
    have h2 := dvd_sub_pow_of_dvd_sub h1 (e - 1)
    rw [Nat.sub_add_cancel he, hpe, one_pow, zero_dvd_iff, sub_eq_zero] at h2
    rw [hζ, ← pow_mul, mul_comm, pow_mul]
    exact h2
  have hπζ : IsPrimitiveRoot (π ζ) n := by
    rw [hζ, map_pow, hπx]
    exact hz.pow_of_coprime _ (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpn))
  have hζprim : IsPrimitiveRoot ζ n :=
    ⟨hζn, fun l hl => hπζ.dvd_of_pow_eq_one l (by rw [← map_pow, hl, map_one])⟩
  have : HasEnoughRootsOfUnity R n := by
    refine ⟨⟨ζ, hζprim⟩, ?_⟩
    set φ : rootsOfUnity n R →* Kˣ := (Units.map (π : R →* K)).comp (rootsOfUnity n R).subtype
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro w hw
      have h1 : ((w : Rˣ) : R) ^ n = 1 := by
        have := (mem_rootsOfUnity' n (w : Rˣ)).mp w.2
        exact this
      have h2 : π ((w : Rˣ) : R) = 1 := congrArg Units.val hw
      exact Subtype.ext (Units.ext (hinj1 _ h1 h2))
    exact isCyclic_of_injective_ringHom ((Units.coeHom K).comp φ)
      (Units.val_injective.comp hφ)
  have : Finite (A →* Rˣ) := Finite.of_injective (fun χ => (χ : A → Rˣ)) DFunLike.coe_injective
  let : Fintype (A →* Rˣ) := Fintype.ofFinite _
  have hcardhom : Fintype.card (A →* Rˣ) = Fintype.card A := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A R
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} := by
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rw [Ideal.mem_span_singleton]
      refine hker x (by_contra fun h => ?_)
      exact (IsLocalRing.mem_maximalIdeal x).mp hx (hunit x h)
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact (show IsNilpotent (p : R) from ⟨e, hpe⟩).not_isUnit
  refine ⟨R, inferInstance, inferInstance, fbar.natDegree, hs, inferInstance, inferInstance, hcard,
    hmax, inferInstance, ⟨?_⟩⟩
  refine ⟨Ring.inverse (Fintype.card A : R), Ring.inverse_mul_cancel _ (hcast _ hA), fun a => ?_⟩
  split
  · next ha => simp [ha, hcardhom]
  · next ha =>
    obtain ⟨χ0, hχ0⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A R ha
    have hwn : (χ0 a : R) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, Monoid.pow_exponent_eq_one, map_one,
        Units.val_one]
    have hu : IsUnit ((χ0 a : R) - 1) := by
      refine hunit _ fun h => hχ0 ?_
      rw [map_sub, map_one, sub_eq_zero] at h
      exact Units.ext (hinj1 _ hwn h)
    have hshift : (χ0 a : R) * ∑ χ : A →* Rˣ, (χ a : R) = ∑ χ : A →* Rˣ, (χ a : R) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft χ0) _ _ fun χ => by simp
    exact hu.mul_right_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])

end GroupMatching
