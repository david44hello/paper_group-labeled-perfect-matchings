/-
Coordinates for a central extension of an elementary abelian 2-group, and sums of signs.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.ClassTwo
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-- Every element is uniquely a central element times an ordered monomial, and monomials
multiply with a biadditive cocycle. -/
structure NormalForm (Q : Type) [Group Q] where
  W : Type
  [addW : AddCommGroup W]
  [moduleW : Module (ZMod 2) W]
  [finiteW : Finite W]
  rank : ℕ
  zeta : Multiplicative W →* Q
  sigma : (Fin rank → ZMod 2) → Q
  cocycle : (Fin rank → ZMod 2) →+ (Fin rank → ZMod 2) →+ W
  central : ∀ w x, zeta w * x = x * zeta w
  sigma_zero : sigma 0 = 1
  sigma_mul : ∀ a b, sigma a * sigma b
    = zeta (Multiplicative.ofAdd (cocycle a b)) * sigma (a + b)
  surj : ∀ x : Q, ∃ φ a, x = zeta (Multiplicative.ofAdd φ) * sigma a
  unique : ∀ φ φ' a a', zeta (Multiplicative.ofAdd φ) * sigma a
    = zeta (Multiplicative.ofAdd φ') * sigma a' ↔ φ = φ' ∧ a = a'

attribute [instance] NormalForm.addW NormalForm.moduleW NormalForm.finiteW

theorem exists_normalForm (Q : Type) [Group Q] [Finite Q] (Φ : Subgroup Q)
    (Φc : Φ ≤ Subgroup.center Q) (Φ2 : ∀ x ∈ Φ, x ^ 2 = 1) (squares : ∀ x : Q, x ^ 2 ∈ Φ)
    (commutators : ∀ x y : Q, ⁅x, y⁆ ∈ Φ) : Nonempty (NormalForm Q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Φ.Normal := ⟨fun x hx y => by
    rw [Subgroup.mem_center_iff.mp (Φc hx) y, mul_inv_cancel_right]
    exact hx⟩
  let : CommGroup Φ :=
    { (inferInstance : Group Φ) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (Φc y.2) x.1) }
  have quot_comm : ∀ x y : Q ⧸ Φ, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        rw [← commutatorElement_eq_one_iff_mul_comm]
        change QuotientGroup.mk' Φ ⁅x, y⁆ = 1
        exact (QuotientGroup.eq_one_iff _).mpr (commutators x y)
  let : CommGroup (Q ⧸ Φ) := { (inferInstance : Group (Q ⧸ Φ)) with mul_comm := quot_comm }
  have expW : ∀ x : Additive Φ, 2 • x = 0 := fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by
      rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      exact Φ2 _ x.toMul.2)
  have expV : ∀ x : Additive (Q ⧸ Φ), 2 • x = 0 := fun x => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Φ x.toMul
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero, ← hy, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (squares y)
  let : Module (ZMod 2) (Additive Φ) := AddCommGroup.zmodModule expW
  let : Module (ZMod 2) (Additive (Q ⧸ Φ)) := AddCommGroup.zmodModule expV
  let basis := Module.finBasis (ZMod 2) (Additive (Q ⧸ Φ))
  set r := Module.finrank (ZMod 2) (Additive (Q ⧸ Φ)) with hr
  have lift : ∀ α : Fin r, ∃ x : Q, (x : Q ⧸ Φ) = (basis α).toMul := fun α =>
    QuotientGroup.mk'_surjective Φ _
  choose gen hgen using lift
  let κ : Fin r → Additive Φ := fun α => Additive.ofMul ⟨gen α ^ 2, squares _⟩
  let μ : Fin r → Fin r → Additive Φ := fun β α =>
    Additive.ofMul ⟨⁅gen β, gen α⁆, commutators _ _⟩
  let ζ : Multiplicative (Additive Φ) →* Q :=
    { toFun := fun x => (x.toAdd.toMul : Φ).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have central : ∀ (c : Multiplicative (Additive Φ)) (x : Q), ζ c * x = x * ζ c := fun c x =>
    (Subgroup.mem_center_iff.mp (Φc c.toAdd.toMul.2) x).symm
  have mul : ∀ a b : Fin r → ZMod 2, monomialOf gen a * monomialOf gen b
      = ζ (Multiplicative.ofAdd (cocycleHom κ μ a b)) * monomialOf gen (a + b) := by
    intro a b
    refine monomial_mul ζ central gen κ μ (fun α => rfl) (fun α β _ => ?_) a b
    change gen β * gen α = ⁅gen β, gen α⁆ * (gen α * gen β)
    rw [commutatorElement_def]
    group
  have zero : monomialOf gen 0 = 1 := by
    unfold monomialOf
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    rw [Pi.zero_apply, ZMod.val_zero, pow_zero]
  have class_mono : ∀ a : Fin r → ZMod 2,
      Additive.ofMul ((monomialOf gen a : Q) : Q ⧸ Φ) = ∑ α, a α • basis α := by
    intro a
    have smul_val : ∀ (c : ZMod 2) (x : Additive (Q ⧸ Φ)), c • x = c.val • x := by
      intro c x
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]
    apply Additive.toMul.injective
    rw [toMul_ofMul, toMul_sum, Fin.prod_univ_def]
    change QuotientGroup.mk' Φ (monomialOf gen a) = _
    unfold monomialOf
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun α _ => ?_)
    change QuotientGroup.mk' Φ (gen α ^ (a α).val) = (a α • basis α).toMul
    rw [map_pow, smul_val, toMul_nsmul, QuotientGroup.mk'_apply, hgen]
  have surj : ∀ x : Q, ∃ (φ : Additive Φ) (a : Fin r → ZMod 2),
      x = ζ (Multiplicative.ofAdd φ) * monomialOf gen a := by
    intro x
    let a : Fin r → ZMod 2 := fun α => basis.repr (Additive.ofMul (x : Q ⧸ Φ)) α
    have same : ((monomialOf gen a : Q) : Q ⧸ Φ) = (x : Q ⧸ Φ) := by
      have h := class_mono a
      rw [basis.sum_repr] at h
      exact Additive.ofMul.injective h
    have mem : x * (monomialOf gen a)⁻¹ ∈ Φ := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' Φ (x * (monomialOf gen a)⁻¹) = 1
      rw [map_mul, map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, same,
        mul_inv_cancel]
    refine ⟨Additive.ofMul ⟨_, mem⟩, a, ?_⟩
    change x = x * (monomialOf gen a)⁻¹ * monomialOf gen a
    rw [inv_mul_cancel_right]
  have unique : ∀ (φ φ' : Additive Φ) (a a' : Fin r → ZMod 2),
      ζ (Multiplicative.ofAdd φ) * monomialOf gen a
        = ζ (Multiplicative.ofAdd φ') * monomialOf gen a' ↔ φ = φ' ∧ a = a' := by
    intro φ φ' a a'
    constructor
    · intro h
      have classes : ((monomialOf gen a : Q) : Q ⧸ Φ) = ((monomialOf gen a' : Q) : Q ⧸ Φ) := by
        have kill : ∀ c : Additive Φ, QuotientGroup.mk' Φ (ζ (Multiplicative.ofAdd c)) = 1 :=
          fun c => (QuotientGroup.eq_one_iff _).mpr c.toMul.2
        have := congrArg (QuotientGroup.mk' Φ) h
        rwa [map_mul, map_mul, kill, kill, one_mul, one_mul] at this
      have coords : a = a' := by
        have h1 := class_mono a
        have h2 := class_mono a'
        rw [classes, h2] at h1
        funext α
        have := Fintype.linearIndependent_iff.mp basis.linearIndependent (fun α => a α - a' α)
          (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]) α
        exact sub_eq_zero.mp this
      refine ⟨?_, coords⟩
      rw [coords] at h
      have := mul_right_cancel h
      exact congrArg Additive.ofMul (Subtype.ext this : φ.toMul = φ'.toMul)
    · rintro ⟨rfl, rfl⟩
      rfl
  exact ⟨{ W := Additive Φ, rank := r, zeta := ζ, sigma := monomialOf gen,
           cocycle := cocycleHom κ μ, central := central, sigma_zero := zero, sigma_mul := mul,
           surj := surj, unique := unique }⟩

/-! ### Sums of signs -/

section Signs

variable {R : Type} [CommRing R]

/-- The sign `(-1)^x` of a bit. -/
def bitSign (x : ZMod 2) : R := (-1) ^ x.val

lemma bitSign_add (x y : ZMod 2) : (bitSign (x + y) : R) = bitSign x * bitSign y := by
  unfold bitSign
  rw [ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

lemma bitSign_zero : (bitSign 0 : R) = 1 := by
  unfold bitSign
  rw [ZMod.val_zero, pow_zero]

lemma bitSign_one : (bitSign 1 : R) = -1 := by
  unfold bitSign
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma bitSign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (bitSign (∑ a ∈ s, f a) : R) = ∏ a ∈ s, bitSign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]

variable [NoZeroDivisors R]

/-- A sum of signs over a finite elementary abelian group is `0` unless the point is `0`. -/
lemma sum_bitSign_character {X W : Type} [AddCommGroup X] [Fintype X] [AddCommGroup W]
    (pair : X →+ W →+ ZMod 2) (h2 : (2 : R) ≠ 0) (w : W) (g : X) (hg : pair g w = 1) :
    ∑ x : X, (bitSign (pair x w) : R) = 0 := by
  have neg : ∑ x : X, (bitSign (pair x w) : R) = -∑ x : X, (bitSign (pair x w) : R) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight g)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, map_add, AddMonoidHom.add_apply, hg, bitSign_add, bitSign_one,
      mul_neg_one]
  have double : (2 : R) * ∑ x : X, (bitSign (pair x w) : R) = 0 := by
    rw [two_mul]
    nth_rewrite 2 [neg]
    rw [add_neg_cancel]
  exact (mul_eq_zero.mp double).resolve_left h2

end Signs

namespace NormalForm

variable {Q : Type} [Group Q] (N : NormalForm Q)

/-- The characters of the coordinate group. -/
abbrev Char := Module.Dual (ZMod 2) N.W × (Fin N.rank → ZMod 2)

instance : Finite N.Char := by
  have : Finite (Module.Dual (ZMod 2) N.W) :=
    Finite.of_injective (fun f => (f : N.W → ZMod 2)) DFunLike.coe_injective
  infer_instance

noncomputable instance : Fintype N.Char := Fintype.ofFinite _

/-- The value of a character on a pair of coordinates. -/
def eval (χ : N.Char) (φ : N.W) (a : Fin N.rank → ZMod 2) : ZMod 2 :=
  χ.1 φ + ∑ α, χ.2 α * a α

lemma eval_add (χ : N.Char) (φ φ' : N.W) (a a' : Fin N.rank → ZMod 2) :
    N.eval χ (φ + φ') (a + a') = N.eval χ φ a + N.eval χ φ' a' := by
  simp only [eval, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
lemma sum_bitSign_eval {R : Type} [CommRing R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) (φ : N.W)
    (a : Fin N.rank → ZMod 2) :
    ∑ χ : N.Char, (bitSign (N.eval χ φ a) : R)
      = if φ = 0 ∧ a = 0 then (Fintype.card N.Char : R) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [eval, bitSign_zero]
  let pair : N.Char →+ (N.W × (Fin N.rank → ZMod 2)) →+ ZMod 2 :=
    AddMonoidHom.mk' (fun χ => AddMonoidHom.mk' (fun w => N.eval χ w.1 w.2)
        fun x y => N.eval_add χ _ _ _ _)
      fun χ χ' => AddMonoidHom.ext fun w => by
        change N.eval (χ + χ') w.1 w.2 = N.eval χ w.1 w.2 + N.eval χ' w.1 w.2
        simp only [eval, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        ring
  have witness : ∃ χ : N.Char, N.eval χ φ a = 1 := by
    have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx => f2_eq_one hx
    rcases not_and_or.mp h with hφ | ha
    · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hφ
      refine ⟨(f, 0), ?_⟩
      simp only [eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact one _ hf
    · obtain ⟨α, hα⟩ := Function.ne_iff.mp ha
      refine ⟨(0, Pi.single α 1), ?_⟩
      simp only [eval, LinearMap.zero_apply, zero_add]
      rw [Finset.sum_eq_single α (fun β _ hβ => by rw [Pi.single_eq_of_ne hβ, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
      exact one _ hα
  obtain ⟨χ0, h0⟩ := witness
  exact sum_bitSign_character pair h2 (φ, a) χ0 h0

end NormalForm

end GroupMatching
