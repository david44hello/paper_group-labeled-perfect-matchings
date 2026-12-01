/-
`D_24` and `Dic_6` as semidirect products of `Z_3` by `D_8` and by `Q_8`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GroupMatching

namespace Complements

/-- `Z_3`, written multiplicatively. -/
abbrev Z3 := Multiplicative (ZMod 3)

/-- An action of `G` on `Z_3` that inverts on the elements marked by the sign `s`. -/
def action {G : Type*} [Group G] (s : G →* Multiplicative (ZMod 2)) : G →* MulAut Z3 where
  toFun g := if s g = 1 then 1 else MulEquiv.inv Z3
  map_one' := by simp
  map_mul' a b := by
    have two : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have twice : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    have ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have inv_inv_self : MulEquiv.inv Z3 * MulEquiv.inv Z3 = 1 := by
      ext x
      simp
    rcases two (s a) with ha | ha <;> rcases two (s b) with hb | hb <;>
      simp [map_mul, ha, hb, twice, ne, inv_inv_self]

/-- The embedding `z ↦ r^{4z}` of `Z_3` into a group with an element of order dividing 12. -/
def zIndex (z : Z3) : ZMod 12 := 4 * ((Multiplicative.toAdd z).val : ZMod 12)

/-- `k ↦ 3k` from `Z/4` to `Z/12`. -/
def qIndex (k : ZMod 4) : ZMod 12 := 3 * (k.val : ZMod 12)

/-! ### The dihedral case -/

def dSign : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by decide

def dNormal : Z3 →* DihedralGroup 12 where
  toFun z := .r (zIndex z)
  map_one' := by decide
  map_mul' := by decide

def dComplement : DihedralGroup 4 →* DihedralGroup 12 where
  toFun
    | .r k => .r (qIndex k)
    | .sr k => .sr (qIndex k)
  map_one' := by decide
  map_mul' := by decide

theorem d_compatible : ∀ (g : DihedralGroup 4) (z : Z3),
    dNormal (action dSign g z) = dComplement g * dNormal z * (dComplement g)⁻¹ := by decide

def dHom : Z3 ⋊[action dSign] DihedralGroup 4 →* DihedralGroup 12 :=
  SemidirectProduct.lift dNormal dComplement fun g => by
    ext z
    exact d_compatible g z

theorem d_separates : ∀ (z z' : Z3) (g g' : DihedralGroup 4),
    dNormal z * dComplement g = dNormal z' * dComplement g' → z = z' ∧ g = g' := by decide

theorem d_hom_bijective : Function.Bijective dHom := by
  have injective : Function.Injective dHom := by
    rintro ⟨z, g⟩ ⟨z', g'⟩ h
    obtain ⟨rfl, rfl⟩ := d_separates z z' g g' h
    rfl
  let _ : Fintype (Z3 ⋊[action dSign] DihedralGroup 4) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  refine (Fintype.bijective_iff_injective_and_card dHom).mpr ⟨injective, ?_⟩
  rw [Fintype.card_congr (SemidirectProduct.equivProd), Fintype.card_prod]
  rfl

/-! ### The quaternion case -/

def qSign : QuaternionGroup 2 →* Multiplicative (ZMod 2) where
  toFun
    | .a _ => 1
    | .xa _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by decide

def qNormal : Z3 →* QuaternionGroup 6 where
  toFun z := .a (zIndex z)
  map_one' := by decide
  map_mul' := by decide

def qComplement : QuaternionGroup 2 →* QuaternionGroup 6 where
  toFun
    | .a k => .a (qIndex k)
    | .xa k => .xa (qIndex k)
  map_one' := by decide
  map_mul' := by decide

theorem q_compatible : ∀ (g : QuaternionGroup 2) (z : Z3),
    qNormal (action qSign g z) = qComplement g * qNormal z * (qComplement g)⁻¹ := by decide

def qHom : Z3 ⋊[action qSign] QuaternionGroup 2 →* QuaternionGroup 6 :=
  SemidirectProduct.lift qNormal qComplement fun g => by
    ext z
    exact q_compatible g z

theorem q_separates : ∀ (z z' : Z3) (g g' : QuaternionGroup 2),
    qNormal z * qComplement g = qNormal z' * qComplement g' → z = z' ∧ g = g' := by decide

theorem q_hom_bijective : Function.Bijective qHom := by
  have injective : Function.Injective qHom := by
    rintro ⟨z, g⟩ ⟨z', g'⟩ h
    obtain ⟨rfl, rfl⟩ := q_separates z z' g g' h
    rfl
  let _ : Fintype (Z3 ⋊[action qSign] QuaternionGroup 2) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  refine (Fintype.bijective_iff_injective_and_card qHom).mpr ⟨injective, ?_⟩
  rw [Fintype.card_congr (SemidirectProduct.equivProd), Fintype.card_prod]
  rfl

/-- An action on `Z_3` of a group with more than two elements is not faithful. -/
theorem not_injective {G : Type*} [Group G] [Fintype G] (φ : G →* MulAut Z3)
    (hit : ∀ g, φ g = 1 ∨ φ g = MulEquiv.inv Z3) (big : 2 < Fintype.card G) :
    ¬ Function.Injective φ := by
  classical
  intro injective
  have small : Fintype.card G ≤ ({1, MulEquiv.inv Z3} : Finset (MulAut Z3)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn φ (fun g _ => ?_) injective.injOn
    simpa using hit g
  have two := Finset.card_le_two (a := (1 : MulAut Z3)) (b := MulEquiv.inv Z3)
  omega

theorem action_hit {G : Type*} [Group G] (s : G →* Multiplicative (ZMod 2)) (g : G) :
    action s g = 1 ∨ action s g = MulEquiv.inv Z3 := by
  change (if s g = 1 then (1 : MulAut Z3) else MulEquiv.inv Z3) = 1 ∨
    (if s g = 1 then (1 : MulAut Z3) else MulEquiv.inv Z3) = MulEquiv.inv Z3
  split_ifs <;> simp

end Complements

open Complements in
theorem thm_1_2_order_24_complements_proved :
    (∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)), ¬ Function.Injective φ ∧
        Nonempty (DihedralGroup 12 ≃* Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4)) ∧
      ∃ ψ : QuaternionGroup 2 →* MulAut (Multiplicative (ZMod 3)), ¬ Function.Injective ψ ∧
        Nonempty (QuaternionGroup 6 ≃* Multiplicative (ZMod 3) ⋊[ψ] QuaternionGroup 2) := by
  refine ⟨⟨action dSign, not_injective _ (action_hit dSign) (by decide),
      ⟨(MulEquiv.ofBijective dHom d_hom_bijective).symm⟩⟩,
    ⟨action qSign, not_injective _ (action_hit qSign) (by decide),
      ⟨(MulEquiv.ofBijective qHom q_hom_bijective).symm⟩⟩⟩

end GroupMatching
