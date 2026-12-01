/-
The third group of order 24: a semidirect product of `Z_3` by `D_8` whose action has a Klein
four-group as kernel.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.Complements
public import GroupMatching.Proofs.SmallGroupsOrder
public import GroupMatching.Proofs.ExampleGroupsNilpotent

@[expose] public section

namespace GroupMatching

namespace Complements

open Subgroup
open scoped commutatorElement

/-- The sign of `D_8` given by the parity of the index; its kernel is `{1, r^2, s, sr^2}`. -/
def kSign : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | .r k => Multiplicative.ofAdd (k.val : ZMod 2)
    | .sr k => Multiplicative.ofAdd (k.val : ZMod 2)
  map_one' := by decide
  map_mul' := by decide

/-- The third group. -/
abbrev Third := Z3 ⋊[action kSign] DihedralGroup 4

instance : Fintype Third := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

theorem action_eq_one {G : Type*} [Group G] (s : G →* Multiplicative (ZMod 2)) (g : G) :
    action s g = 1 ↔ s g = 1 := by
  change (if s g = 1 then (1 : MulAut Z3) else MulEquiv.inv Z3) = 1 ↔ s g = 1
  have different : (MulEquiv.inv Z3) ≠ 1 := by
    intro h
    have value := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
    change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 at value
    exact absurd value (by decide)
  split_ifs with h
  · simp [h]
  · simp [h, different]

theorem action_ker {G : Type*} [Group G] (s : G →* Multiplicative (ZMod 2)) :
    (action s).ker = s.ker := by
  ext g
  simp only [MonoidHom.mem_ker, action_eq_one]

/-! ### The two kernels -/

def dRotations : Multiplicative (ZMod 4) →* DihedralGroup 4 where
  toFun x := .r (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem d_ker : Nonempty ((action dSign).ker ≃* Multiplicative (ZMod 4)) := by
  rw [action_ker]
  have inside : ∀ x, dSign (dRotations x) = 1 := by decide
  have separate : ∀ x y, dRotations x = dRotations y → x = y := by decide
  have onto : ∀ g, dSign g = 1 → ∃ x, dRotations x = g := by decide
  refine ⟨(MulEquiv.ofBijective (dRotations.codRestrict dSign.ker inside)
    ⟨fun x y h => separate x y (congrArg Subtype.val h), ?_⟩).symm⟩
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := onto g hg
  exact ⟨x, Subtype.ext hx⟩

def kKlein : Multiplicative (ZMod 2 × ZMod 2) →* DihedralGroup 4 where
  toFun x :=
    if (Multiplicative.toAdd x).2 = 0 then .r (2 * ((Multiplicative.toAdd x).1.val : ZMod 4))
    else .sr (2 * ((Multiplicative.toAdd x).1.val : ZMod 4))
  map_one' := by decide
  map_mul' := by decide

theorem k_ker : Nonempty ((action kSign).ker ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rw [action_ker]
  have inside : ∀ x, kSign (kKlein x) = 1 := by decide
  have separate : ∀ x y, kKlein x = kKlein y → x = y := by decide
  have onto : ∀ g, kSign g = 1 → ∃ x, kKlein x = g := by decide
  refine ⟨(MulEquiv.ofBijective (kKlein.codRestrict kSign.ker inside)
    ⟨fun x y h => separate x y (congrArg Subtype.val h), ?_⟩).symm⟩
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := onto g hg
  exact ⟨x, Subtype.ext hx⟩

/-! ### The third group as a semidirect product of `Z_6 × Z_2` by `Z_2` -/

def swapValue (x : Multiplicative (ZMod 6 × ZMod 2)) : Multiplicative (ZMod 6 × ZMod 2) :=
  Multiplicative.ofAdd (3 * ((Multiplicative.toAdd x).2.val : ZMod 6) - (Multiplicative.toAdd x).1,
    (Multiplicative.toAdd x).2)

theorem swapValue_swapValue : ∀ x, swapValue (swapValue x) = x := by decide

theorem swapValue_mul : ∀ x y, swapValue (x * y) = swapValue x * swapValue y := by decide

def swapAut : MulAut (Multiplicative (ZMod 6 × ZMod 2)) where
  toFun := swapValue
  invFun := swapValue
  left_inv := swapValue_swapValue
  right_inv := swapValue_swapValue
  map_mul' := swapValue_mul

def swapAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 6 × ZMod 2)) where
  toFun c := if c = 1 then 1 else swapAut
  map_one' := by simp
  map_mul' a b := by
    have two : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have twice : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    have ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have square : swapAut * swapAut = 1 := MulEquiv.ext swapValue_swapValue
    rcases two a with ha | ha <;> rcases two b with hb | hb <;> simp [ha, hb, twice, ne, square]

def kNormal : Multiplicative (ZMod 6 × ZMod 2) →* Third where
  toFun x := ⟨Multiplicative.ofAdd ((Multiplicative.toAdd x).1.val : ZMod 3),
    kKlein (Multiplicative.ofAdd
      (((Multiplicative.toAdd x).1.val : ZMod 2), (Multiplicative.toAdd x).2))⟩
  map_one' := by decide
  map_mul' := by decide

def kTop : Multiplicative (ZMod 2) →* Third where
  toFun c := ⟨1, if c = 1 then 1 else .sr 1⟩
  map_one' := by decide
  map_mul' := by decide

theorem k_compatible : ∀ (c : Multiplicative (ZMod 2)) (x : Multiplicative (ZMod 6 × ZMod 2)),
    kNormal (swapAction c x) = kTop c * kNormal x * (kTop c)⁻¹ := by decide

def kHom : Multiplicative (ZMod 6 × ZMod 2) ⋊[swapAction] Multiplicative (ZMod 2) →* Third :=
  SemidirectProduct.lift kNormal kTop fun c => MonoidHom.ext fun x => k_compatible c x

theorem k_separates : ∀ (x x' : Multiplicative (ZMod 6 × ZMod 2))
    (c c' : Multiplicative (ZMod 2)),
    kNormal x * kTop c = kNormal x' * kTop c' → x = x' ∧ c = c' := by decide

theorem third_card : Nat.card Third = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem k_hom_bijective : Function.Bijective kHom := by
  have injective : Function.Injective kHom := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    obtain ⟨rfl, rfl⟩ := k_separates x x' c c' h
    rfl
  let _ : Fintype (Multiplicative (ZMod 6 × ZMod 2) ⋊[swapAction] Multiplicative (ZMod 2)) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  refine (Fintype.bijective_iff_injective_and_card kHom).mpr ⟨injective, ?_⟩
  rw [Fintype.card_congr (SemidirectProduct.equivProd), Fintype.card_prod]
  rfl

/-! ### Its class, its nilpotent normal subgroup and the family -/

theorem third_outside : OutsideAllCp Third := by
  refine outside_of_commutator_order_six (⟨Multiplicative.ofAdd 1, .r 1⟩ : Third) ⟨1, .sr 1⟩ ?_
  rw [orderOf_eq_iff (by norm_num)]
  decide

theorem third_nilpotent_by_abelian :
    ∃ N : Subgroup Third, N.Normal ∧ Group.IsNilpotent N ∧ commutator Third ≤ N := by
  refine abelian_kernel (kSign.comp SemidirectProduct.rightHom) ?_
  have commutes : ∀ a b : Third, kSign a.right = 1 → kSign b.right = 1 → a * b = b * a := by
    decide
  exact commutes

theorem third_family (Γ : Type) [Group Γ] (e : Γ ≃* Third) :
    ∃ P Q : Subgroup Γ, P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 Q ∧ ¬ IsAbelianGroup Q ∧
      commutator Q ≤ Subgroup.center Q ∧ Nat.card (Subgroup.center Q) = 2 ∧
      Subgroup.IsComplement' P Q :=
  family_of_equiv e third_card (by rw [Nat.card_eq_fintype_card]; decide) third_outside

/-! ### The three groups are pairwise different -/

theorem not_equiv_of_square_roots {G H : Type} [Group G] [Group H]
    (different : Nat.card {x : G // x ^ 2 = 1} ≠ Nat.card {x : H // x ^ 2 = 1}) :
    ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  apply different
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun g => ?_)
  change g ^ 2 = 1 ↔ (e g) ^ 2 = 1
  rw [← map_pow, ← map_one e, e.injective.eq_iff]

theorem third_square_roots : Nat.card {x : Third // x ^ 2 = 1} = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem d_square_roots : Nat.card {x : DihedralGroup 12 // x ^ 2 = 1} = 14 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem q_square_roots : Nat.card {x : QuaternionGroup 6 // x ^ 2 = 1} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

end Complements

open Complements in
theorem thm_1_2_order_24_kernel_proved :
    ∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)),
      Nonempty (φ.ker ≃* Multiplicative (ZMod 4)) ∧
      Nonempty (DihedralGroup 12 ≃* Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4) :=
  ⟨action dSign, d_ker, ⟨(MulEquiv.ofBijective dHom d_hom_bijective).symm⟩⟩

open Complements in
theorem thm_1_2_order_24_third_proved :
    (∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)),
      Nonempty (φ.ker ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      (∃ θ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 6 × ZMod 2)),
        Nonempty (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4 ≃*
          Multiplicative (ZMod 6 × ZMod 2) ⋊[θ] Multiplicative (ZMod 2))) ∧
      OutsideAllCp (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4) ∧
      (∃ N : Subgroup (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4),
        N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      (∀ (Γ : Type) [Group Γ], Nonempty (Γ ≃* Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4) →
        ∃ P Q : Subgroup Γ, P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 Q ∧ ¬ IsAbelianGroup Q ∧
          commutator Q ≤ Subgroup.center Q ∧ Nat.card (Subgroup.center Q) = 2 ∧
          Subgroup.IsComplement' P Q) ∧
      ¬ Nonempty (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4 ≃* DihedralGroup 12) ∧
      ¬ Nonempty (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4 ≃* QuaternionGroup 6)) ∧
    ¬ Nonempty (DihedralGroup 12 ≃* QuaternionGroup 6) := by
  refine ⟨⟨action kSign, k_ker,
    ⟨swapAction, ⟨(MulEquiv.ofBijective kHom k_hom_bijective).symm⟩⟩,
    third_outside, third_nilpotent_by_abelian, fun Γ _ ⟨e⟩ => third_family Γ e, ?_, ?_⟩, ?_⟩
  · exact not_equiv_of_square_roots (by rw [third_square_roots, d_square_roots]; decide)
  · exact not_equiv_of_square_roots (by rw [third_square_roots, q_square_roots]; decide)
  · exact not_equiv_of_square_roots (by rw [d_square_roots, q_square_roots]; decide)

end GroupMatching
