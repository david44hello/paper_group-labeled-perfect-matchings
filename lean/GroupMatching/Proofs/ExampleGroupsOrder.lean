/-
The quaternionic and dihedral semidirect products of order 72.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.ExampleGroupsAction
public import GroupMatching.Proofs.ExampleGroupsExtraspecial
public import GroupMatching.Proofs.ExampleGroupsMatrices

@[expose] public section

namespace GroupMatching

open Subgroup SemidirectProduct
open scoped commutatorElement

private abbrev GL23 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)
private abbrev Space := ZMod 3 × ZMod 3

private lemma matrix_action : ∃ f : GL23 →* MulAut Z3Square, Function.Injective f := by
  let e : GL23 ≃* (Space ≃ₗ[ZMod 3] Space) := Matrix.GeneralLinearGroup.toLin.trans
    ((LinearMap.GeneralLinearGroup.congrLinearEquiv (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3))).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) Space))
  let forget : (Space ≃ₗ[ZMod 3] Space) →* MulAut Z3Square :=
    { toFun := fun a => AddEquiv.toMultiplicative a.toAddEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective forget := by
    intro a b hab
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun m : MulAut Z3Square => (m (Multiplicative.ofAdd x)).toAdd) hab
  exact ⟨forget.comp e.toMonoidHom, hf.comp e.injective⟩

private lemma group_eight_data {Q D : Type} [Group Q] [Group D] (e : Q ≃* D)
    (h : IsExtraspecialTwo D) (card : Nat.card D = 8) :
    Nat.card Q = 8 ∧ ¬ IsAbelianGroup Q ∧ commutator Q ≤ center Q ∧ Nat.card (center Q) = 2 := by
  have hz : Nat.card (center Q) = 2 := (Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans h.2.2.1
  have hd : commutator Q = center Q := by
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [map_commutator_of_surjective (f := e.toMonoidHom) e.surjective, h.2.2.2.1]
    exact (Subgroup.map_center_eq e).symm
  refine ⟨(Nat.card_congr e.toEquiv).trans card, ?_, hd.le, hz⟩
  intro hab
  have hh := (commutator_eq_bot_iff Q).2 ⟨⟨hab⟩⟩
  rw [← hd, hh] at hz
  simp at hz

private lemma example_data (Q : Type) [Group Q]
    (h : Nonempty (Q ≃* QuaternionGroup 2) ∨ Nonempty (Q ≃* DihedralGroup 4)) :
    Nat.card Q = 8 ∧ ¬ IsAbelianGroup Q ∧ commutator Q ≤ center Q ∧ Nat.card (center Q) = 2 := by
  rcases h with h | h
  · exact group_eight_data h.some ex_extraspecial_witness_proved.1
      (by simp [Nat.card_eq_fintype_card, QuaternionGroup.card])
  · exact group_eight_data h.some ex_extraspecial_witness_proved.2 (by rw [DihedralGroup.nat_card])

/-- A faithful two-dimensional action realizes both order-72 examples. -/
theorem ex_order_72_proved (Q : Type) [Group Q]
    (hQ : Nonempty (Q ≃* QuaternionGroup 2) ∨ Nonempty (Q ≃* DihedralGroup 4)) :
    (∃ φ : Q →* MulAut Z3Square, Function.Injective φ) ∧
      ∀ φ : Q →* MulAut Z3Square, Function.Injective φ →
        Nat.card (Z3Square ⋊[φ] Q) = 72 ∧ OutsideAllCp (Z3Square ⋊[φ] Q) ∧
        (∃ P R : Subgroup (Z3Square ⋊[φ] Q), P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 R ∧
          ¬ IsAbelianGroup R ∧ commutator R ≤ Subgroup.center R ∧
          Nat.card (Subgroup.center R) = 2 ∧ Subgroup.IsComplement' P R) ∧
        ¬ Group.IsNilpotent (Z3Square ⋊[φ] Q) ∧
        (∃ N : Subgroup (Z3Square ⋊[φ] Q), ∃ _ : N.Normal,
          Group.IsNilpotent N ∧ Group.IsNilpotent ((Z3Square ⋊[φ] Q) ⧸ N)) ∧
        ¬ ∃ N : Subgroup (Z3Square ⋊[φ] Q), N.Normal ∧ Group.IsNilpotent N ∧
          commutator (Z3Square ⋊[φ] Q) ≤ N := by
  constructor
  · obtain ⟨a,ha⟩ := matrix_action
    rcases hQ with h | h
    · obtain ⟨f,hf⟩ := ex_q8_d8_gl23_proved.1
      exact ⟨a.comp (f.comp h.some.toMonoidHom), ha.comp (hf.comp h.some.injective)⟩
    · obtain ⟨f,hf⟩ := ex_q8_d8_gl23_proved.2
      exact ⟨a.comp (f.comp h.some.toMonoidHom), ha.comp (hf.comp h.some.injective)⟩
  intro φ hi
  let G := Z3Square ⋊[φ] Q
  let l : Z3Square →* G := inl
  let r : Q →* G := inr
  let P := l.range
  let R := r.range
  let ep : Z3Square ≃* P := MonoidHom.ofInjective inl_injective
  let er : Q ≃* R := MonoidHom.ofInjective inr_injective
  have hcQ := (example_data Q hQ).1
  have : Finite Q := Nat.finite_of_card_ne_zero (hcQ ▸ by decide)
  have : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hrtype : Nonempty (R ≃* QuaternionGroup 2) ∨ Nonempty (R ≃* DihedralGroup 4) :=
    hQ.imp (fun h => ⟨er.symm.trans h.some⟩) (fun h => ⟨er.symm.trans h.some⟩)
  obtain ⟨hcR,hna,hc,hz⟩ := example_data R hrtype
  have hc9 : Nat.card Z3Square = 9 := by simp [Z3Square, Nat.card_eq_fintype_card]
  have hcP : Nat.card P = 9 := (Nat.card_congr ep.symm.toEquiv).trans hc9
  have hp : IsPGroup 3 P := IsPGroup.of_card (n := 2) hcP
  have hr : IsPGroup 2 R := IsPGroup.of_card (n := 3) hcR
  have hpN : P.Normal := by
    change l.range.Normal
    rw [show l.range = (rightHom : G →* Q).ker from range_inl_eq_ker_rightHom]
    infer_instance
  have h72 : Nat.card G = 72 := by rw [SemidirectProduct.card, hc9, hcQ]
  have hcompl : IsComplement' P R := by
    apply isComplement'_of_card_mul_and_disjoint (by rw [hcP,hcR,h72])
    apply disjoint_iff_inf_le.mpr
    rintro g ⟨⟨x,hx⟩,⟨q,hq⟩⟩
    have h : q = 1 := congrArg (fun y : G => y.right) (hq.trans hx.symm)
    exact Subgroup.mem_bot.mpr (hq.symm.trans (h ▸ r.map_one))
  have hf : ∀ q ∈ R, (∀ x ∈ P, q*x*q⁻¹=x) → q=1 := by
    rintro _ ⟨q,rfl⟩ fix
    have trivial : φ q = 1 := by
      apply MulEquiv.ext
      intro x
      change φ q x = x
      apply inl_injective (φ := φ)
      rw [inl_aut, map_inv]
      exact fix (l x) ⟨x,rfl⟩
    have hq : q = 1 := hi (trivial.trans φ.map_one.symm)
    rw [hq, map_one]
  have hn := (ex_order_72_faithful_iff_proved G 3 (by decide) (by decide) P R hpN hp hr hna hc hz hcompl).mp hf
  have : Group.IsNilpotent P := hp.isNilpotent
  have : Group.IsNilpotent R := hr.isNilpotent
  refine ⟨h72, ?_, ⟨P,R,hpN,hp,hr,hna,hc,hz,hcompl⟩, ?_,
    ⟨P,hpN,inferInstance,Group.nilpotent_of_mulEquiv hcompl.symm.QuotientMulEquiv.symm⟩, hn⟩
  · rintro p hprime ⟨S, hS, hD⟩
    have : Fact p.Prime := ⟨hprime⟩
    exact hn ⟨S,hS,S.isPGroup'.isNilpotent,hD⟩
  · intro hnil
    exact hn ⟨⊤, inferInstance, inferInstance, le_top⟩

end GroupMatching
