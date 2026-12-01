/-
The three nilpotent cases of Theorem 1.3(a) and the reduction of Theorem 1.3(c).
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups
public import GroupMatching.Proofs.Identities
public import GroupMatching.Proofs.Classes
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-! ### Commutators with a central value -/

section Central

variable {Γ : Type} [Group Γ]

lemma commutator_inv_right_central (a b : Γ) (h : ⁅a, b⁆ ∈ Subgroup.center Γ) :
    ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
  have e : ⁅a, b⁻¹⁆ = b⁻¹ * ⁅a, b⁆⁻¹ * b := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [e, Subgroup.mem_center_iff.mp (inv_mem h) b⁻¹, inv_mul_cancel_right]

lemma commutator_inv_left_central (a b : Γ) (h : ⁅a, b⁆ ∈ Subgroup.center Γ) :
    ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  have e : ⁅a⁻¹, b⁆ = a⁻¹ * ⁅a, b⁆⁻¹ * a := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [e, Subgroup.mem_center_iff.mp (inv_mem h) a⁻¹, inv_mul_cancel_right]

/-- The four letters `commLetters` give `⁅g^x, h^y⁆`. -/
lemma commLetters_value {ι : Type} {n : ι → ℕ} (x y : ι) (g h : Γ) (z : ∀ j, Fin (n j))
    (hc : ⁅g, h⁆ ∈ Subgroup.center Γ) :
    wordEval (commLetters x y g h) z = ⁅g, h⁆ ^ ((z x).val * (z y).val) := by
  rw [← central_commutator_pow g h hc]
  simp only [commLetters, wordEval_cons, wordEval_nil, powLetter, Letter.eval, mul_one,
    commutatorElement_def, inv_pow, mul_assoc]

end Central

/-! ### Case 1 -/

lemma two_weights (p : ℕ) (q r : Fin 2) :
    (∑ s : Fin 2, ∑ t : Fin 2,
      (Complex.exp (2 * Real.pi * Complex.I / p)) ^ (s.val * q.val)
        * (Complex.exp (2 * Real.pi * Complex.I / p))⁻¹ ^ (s.val * r.val)
        * ((Complex.exp (2 * Real.pi * Complex.I / p))⁻¹ ^ (t.val * q.val)
          * (Complex.exp (2 * Real.pi * Complex.I / p)) ^ (t.val * r.val)))
      = 4 * ((Real.cos (Real.pi / p) : ℂ) ^ 2) ^ (if q = r then 0 else 1) := by
  set w := Complex.exp (2 * Real.pi * Complex.I / p) with hw
  have w0 : w ≠ 0 := Complex.exp_ne_zero _
  have key : (1 + w) * (1 + w⁻¹) = 4 * (Real.cos (Real.pi / p) : ℂ) ^ 2 :=
    one_add_mul_one_add_inv p
  have two : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases two q with rfl | rfl <;> rcases two r with rfl | rfl
  · simp
    norm_num
  · rw [ite_eq_right zero_ne_one, pow_one, ← key]
    simp [Fin.sum_univ_two]
    ring
  · rw [ite_eq_right one_ne_zero, pow_one, ← key]
    simp [Fin.sum_univ_two]
    ring
  · simp [w0]
    norm_num

set_option linter.unusedVariables false in
theorem wall_one_proved {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (a b : Γ) (hz : ⁅a, b⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅a, b⁆ = p)
    [Fintype (Subgroup.zpowers ⁅a, b⁆)] (chi : Subgroup.zpowers ⁅a, b⁆ →* ℂˣ)
    (hchi : ((chi ⟨⁅a, b⁆, Subgroup.mem_zpowers _⟩ : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / p)) {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    ∑ g : Subgroup.zpowers ⁅a, b⁆,
        ((chi g : ℂˣ) : ℂ) * (wordCount (wallOneWord H k a b) (g : Γ) : ℂ) =
      4 ^ (k * m) * ∑ x : Fin n → Bool,
        ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k)) ^ (m - monoCount H x) := by
  classical
  set Z : Subgroup.zpowers ⁅a, b⁆ := ⟨⁅a, b⁆, Subgroup.mem_zpowers _⟩ with hZ
  set w := Complex.exp (2 * Real.pi * Complex.I / p) with hw
  let I := Fin m × Fin k × Bool
  let e : (∀ j, Fin (twoThen (Fin n) I 2 j)) ≃ (Fin n → Fin 2) × (I → Fin 2) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) I 2 j)
  let g : (Fin n → Fin 2) × (I → Fin 2) → Fin m → Fin k → Subgroup.zpowers ⁅a, b⁆ := fun z j c =>
    Z ^ ((z.2 (j, c, false)).val * (z.1 (H j).1).val)
      * Z⁻¹ ^ ((z.2 (j, c, false)).val * (z.1 (H j).2).val)
      * (Z⁻¹ ^ ((z.2 (j, c, true)).val * (z.1 (H j).1).val)
        * Z ^ ((z.2 (j, c, true)).val * (z.1 (H j).2).val))
  let total : (Fin n → Fin 2) × (I → Fin 2) → Subgroup.zpowers ⁅a, b⁆ := fun z =>
    ((List.finRange m).map fun j => ((List.finRange k).map (g z j)).prod).prod
  have right := commutator_inv_right_central a b hz
  have left := commutator_inv_left_central a b hz
  have both : ⁅a⁻¹, b⁻¹⁆ = ⁅a, b⁆ := by
    rw [commutator_inv_left_central a b⁻¹ (by rw [right]; exact inv_mem hz), right, inv_inv]
  have hval : ∀ z, wordEval (wallOneWord H k a b) z = total (e z) := by
    intro z
    refine flatMap_blocks _ _ _ z fun j => ?_
    refine flatMap_blocks _ _ _ z fun c => ?_
    rw [wordEval_append, wordEval_append, wordEval_append,
      commLetters_value _ _ a b z hz,
      commLetters_value _ _ a b⁻¹ z (by rw [right]; exact inv_mem hz),
      commLetters_value _ _ a⁻¹ b z (by rw [left]; exact inv_mem hz),
      commLetters_value _ _ a⁻¹ b⁻¹ z (by rw [both]; exact hz), right, left, both]
    simp only [g, MulMemClass.coe_mul, SubmonoidClass.coe_pow, InvMemClass.coe_inv, hZ,
      mul_assoc]
    rfl
  let f : Subgroup.zpowers ⁅a, b⁆ →* ℂ := (Units.coeHom ℂ).comp chi
  have fZ : f Z = w := hchi
  have fZi : f Z⁻¹ = w⁻¹ := by
    change ((chi Z⁻¹ : ℂˣ) : ℂ) = w⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact congrArg _ hchi
  change ∑ g, f g * _ = _
  rw [sum_mul_wordCount _ _ (fun z => total (e z)) hval f,
    Equiv.sum_comp e (fun z => f (total z)), Fintype.sum_prod_type]
  have inner : ∀ x : Fin n → Fin 2, ∑ y : I → Fin 2, f (total (x, y))
      = 4 ^ (k * m) * ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k))
          ^ (m - monoCount H (fun i => finTwoEquiv (x i))) := by
    intro x
    let h : I → Fin 2 → ℂ := fun i t =>
      if i.2.2 then w⁻¹ ^ (t.val * (x (H i.1).1).val) * w ^ (t.val * (x (H i.1).2).val)
      else w ^ (t.val * (x (H i.1).1).val) * w⁻¹ ^ (t.val * (x (H i.1).2).val)
    have term : ∀ y : I → Fin 2, f (total (x, y)) = ∏ i, h i (y i) := by
      intro y
      rw [map_prod_finRange, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_prod_finRange, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      simp only [g, h, map_mul, map_pow, fZ, fZi, ite_true, Bool.false_eq_true, ite_false]
    simp only [term]
    rw [sum_prod_apply h, Fintype.prod_prod_type]
    have edge : ∀ j : Fin m, ∏ y : Fin k × Bool, ∑ t, h (j, y) t
        = 4 ^ k * ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k))
            ^ (if x (H j).1 = x (H j).2 then 0 else 1) := by
      intro j
      have value : ∀ c : Fin k, (∑ t, h (j, c, true) t) * (∑ t, h (j, c, false) t)
          = 4 * ((Real.cos (Real.pi / p) : ℂ) ^ 2)
              ^ (if x (H j).1 = x (H j).2 then 0 else 1) := by
        intro c
        rw [← two_weights p (x (H j).1) (x (H j).2), mul_comm, Finset.sum_mul_sum]
        simp only [h, ite_true, Bool.false_eq_true, ite_false, ← hw]
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, value]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul,
        ← pow_mul]
      congr 2
      ring
    simp only [edge]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 2
    have count : ∑ j : Fin m, (if x (H j).1 = x (H j).2 then 0 else 1)
        + monoCount H (fun i => finTwoEquiv (x i)) = m := by
      unfold monoCount
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      have one : ∀ j : Fin m, ((if x (H j).1 = x (H j).2 then 0 else 1)
          + if finTwoEquiv (x (H j).1) = finTwoEquiv (x (H j).2) then 1 else 0) = 1 := by
        intro j
        simp only [finTwoEquiv.injective.eq_iff]
        split_ifs <;> rfl
      simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  simp only [inner]
  rw [← Finset.mul_sum, sum_bool_assign (fun x : Fin n → Bool =>
    ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k)) ^ (m - monoCount H x))]

/-! ### Case 2 -/

set_option linter.unusedVariables false in
theorem wall_two_proved {Γ : Type} [Group Γ] [Finite Γ] (a b c : Γ)
    (hz : ⁅a, b⁆ ∈ Subgroup.center Γ)
    (hord : orderOf ⁅a, b⁆ = 2) (A : Subgroup Γ) [Fintype A]
    (hA : A = Subgroup.closure {⁅a, b⁆, c}) (chi : A →* ℂˣ) (hzA : ⁅a, b⁆ ∈ A) (hcA : c ∈ A)
    (hchiz : ((chi ⟨⁅a, b⁆, hzA⟩ : ℂˣ) : ℂ) = -1) (ω : ℂ)
    (hchic : ((chi ⟨c, hcA⟩ : ℂˣ) : ℂ) = ω) {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    ∑ g : A, ((chi g : ℂˣ) : ℂ) * (wordCount (wallTwoWord H k a b c) (g : Γ) : ℂ) =
      ∑ x : Fin n → Bool, ∏ j : Fin m,
        ((1 + ω) ^ (4 * k) +
          (-1) ^ ((x (H j).1).toNat + (x (H j).2).toNat) * (1 - ω) ^ (4 * k)) := by
  classical
  have comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    have gens : Set.Pairwise ({⁅a, b⁆, c} : Set Γ) Commute := by
      rintro x (rfl | rfl) y (rfl | rfl) ne
      · exact absurd rfl ne
      · exact (Subgroup.mem_center_iff.mp hz y).symm
      · exact Subgroup.mem_center_iff.mp hz x
      · exact absurd rfl ne
    have := Subgroup.isMulCommutative_closure gens
    intro x hx y hy
    rw [hA] at hx hy
    exact congrArg Subtype.val (this.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  let : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (comm _ x.2 _ y.2) }
  set Z : A := ⟨⁅a, b⁆, hzA⟩ with hZ
  set C : A := ⟨c, hcA⟩ with hC
  let I := Fin m × Option (Fin (4 * k))
  let e : (∀ j, Fin (twoThen (Fin n) I 2 j)) ≃ (Fin n → Fin 2) × (I → Fin 2) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) I 2 j)
  let g : (Fin n → Fin 2) × (I → Fin 2) → Fin m → A := fun z j =>
    Z ^ ((z.2 (j, none)).val * (z.1 (H j).1).val)
      * Z ^ ((z.2 (j, none)).val * (z.1 (H j).2).val)
      * ((List.finRange (4 * k)).map fun t =>
          Z ^ ((z.2 (j, none)).val * (z.2 (j, some t)).val) * C ^ (z.2 (j, some t)).val).prod
  have hval : ∀ z, wordEval (wallTwoWord H k a b c) z
      = (((List.finRange m).map (g (e z))).prod : A) := by
    intro z
    refine flatMap_blocks _ _ _ z fun j => ?_
    rw [wordEval_append, wordEval_append, commLetters_value _ _ a b z hz,
      commLetters_value _ _ a b z hz, MulMemClass.coe_mul, MulMemClass.coe_mul]
    congr 1
    refine flatMap_blocks _ _ _ z fun t => ?_
    rw [wordEval_append, commLetters_value _ _ a b z hz, wordEval_cons, wordEval_nil, mul_one]
    rfl
  let f : A →* ℂ := (Units.coeHom ℂ).comp chi
  have fZ : f Z = -1 := hchiz
  have fC : f C = ω := hchic
  change ∑ g, f g * _ = _
  rw [sum_mul_wordCount _ _ (fun z => ((List.finRange m).map (g (e z))).prod) hval f,
    Equiv.sum_comp e (fun z => f ((List.finRange m).map (g z)).prod), Fintype.sum_prod_type]
  rw [← sum_bool_assign (fun x : Fin n → Bool => ∏ j : Fin m,
    ((1 + ω) ^ (4 * k) + (-1) ^ ((x (H j).1).toNat + (x (H j).2).toNat) * (1 - ω) ^ (4 * k)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  let h : Fin m → (Option (Fin (4 * k)) → Fin 2) → ℂ := fun j w =>
    (-1) ^ ((w none).val * (x (H j).1).val) * (-1) ^ ((w none).val * (x (H j).2).val)
      * ∏ t : Fin (4 * k), (-1) ^ ((w none).val * (w (some t)).val) * ω ^ (w (some t)).val
  have term : ∀ y : I → Fin 2, f ((List.finRange m).map (g (x, y))).prod
      = ∏ j, h j (fun o => y (j, o)) := by
    intro y
    rw [map_prod_finRange]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [g, h, map_mul, map_pow, fZ, map_prod_finRange, fC]
  have curry : ∑ y : I → Fin 2, ∏ j, h j (fun o => y (j, o))
      = ∑ y : Fin m → Option (Fin (4 * k)) → Fin 2, ∏ j, h j (y j) :=
    Fintype.sum_equiv (Equiv.curry (Fin m) (Option (Fin (4 * k))) (Fin 2)) _ _ fun _ => rfl
  simp only [term]
  rw [curry, sum_prod_apply h]
  refine Finset.prod_congr rfl fun j _ => ?_
  have split : ∑ w : Option (Fin (4 * k)) → Fin 2, h j w
      = ∑ s : Fin 2, (-1) ^ (s.val * (x (H j).1).val) * (-1) ^ (s.val * (x (H j).2).val)
          * ∑ q : Fin (4 * k) → Fin 2, ∏ t, (-1 : ℂ) ^ (s.val * (q t).val) * ω ^ (q t).val := by
    rw [← Equiv.sum_comp
        (Equiv.piOptionEquivProd (β := fun _ : Option (Fin (4 * k)) => Fin 2)).symm,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    rfl
  have pendant : ∀ s : Fin 2, ∑ q : Fin (4 * k) → Fin 2,
      ∏ t, (-1 : ℂ) ^ (s.val * (q t).val) * ω ^ (q t).val = (1 + (-1) ^ s.val * ω) ^ (4 * k) := by
    intro s
    rw [sum_prod_apply (fun (_ : Fin (4 * k)) (u : Fin 2) =>
      (-1 : ℂ) ^ (s.val * u.val) * ω ^ u.val), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [Fin.sum_univ_two]
    simp
  rw [split]
  simp only [pendant, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero,
    pow_one]
  have bool : ∀ t : Fin 2, (finTwoEquiv t).toNat = t.val := by decide
  rw [bool, bool, pow_add, neg_one_mul, ← sub_eq_add_neg]

theorem wall_two_points_proved (m : ℕ) (hm : m = 8 ∨ m.Prime ∧ Odd m) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    let plus : ℕ → ℂ := fun k => (1 + ω) ^ (4 * k) + (1 - ω) ^ (4 * k)
    let minus : ℕ → ℂ := fun k => (1 + ω) ^ (4 * k) - (1 - ω) ^ (4 * k)
    (∀ k : ℕ, 1 ≤ k → minus k ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → (plus k / minus k).im = 0) ∧
      Set.InjOn (fun k => plus k / minus k) {k : ℕ | 1 ≤ k} := by
  intro ω plus minus
  have m3 : 3 ≤ m ∧ m ≠ 4 := by
    rcases hm with rfl | ⟨hp, hodd⟩
    · omega
    · have := hp.two_le
      rcases hodd with ⟨j, hj⟩
      omega
  set θ : ℝ := Real.pi / m with hθ
  have mpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have θ0 : 0 < θ := div_pos Real.pi_pos mpos
  have θ2 : θ < Real.pi / 2 := by
    refine div_lt_div_of_pos_left Real.pi_pos two_pos ?_
    exact_mod_cast (show 2 < m by omega)
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith [Real.pi_pos])
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], θ2⟩
  have tan_ne : Real.tan θ ≠ 1 := by
    intro h
    have quarter : θ = Real.pi / 4 := by
      refine Real.strictMonoOn_tan.injOn ⟨by linarith [Real.pi_pos], θ2⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
      rw [h, Real.tan_pi_div_four]
    have : (m : ℝ) = 4 := by
      rw [hθ] at quarter
      field_simp at quarter
      linarith
    exact m3.2 (by exact_mod_cast this)
  set r : ℝ := Real.tan θ ^ 4 with hr
  have tpos : 0 < Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos s0 c0
  have r0 : 0 < r := pow_pos tpos 4
  have r1 : r ≠ 1 := by
    intro h
    exact tan_ne ((pow_eq_one_iff_of_nonneg tpos.le (by omega : 4 ≠ 0)).mp h)
  have rk : ∀ k : ℕ, 1 ≤ k → r ^ k ≠ 1 := by
    intro k hk h
    exact r1 ((pow_eq_one_iff_of_nonneg r0.le (by omega : k ≠ 0)).mp h)
  set E := Complex.exp ((θ : ℂ) * Complex.I) with hE
  have E0 : E ≠ 0 := Complex.exp_ne_zero _
  have ω_eq : ω = E * E := by
    rw [hE, ← Complex.exp_add]
    simp only [ω, hθ]
    congr 1
    push_cast
    ring
  have cosE : (Real.cos θ : ℂ) = (E + E⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, hE, ← Complex.exp_neg, neg_mul]
  have sinE : (Real.sin θ : ℂ) = (E⁻¹ - E) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, hE, ← Complex.exp_neg, neg_mul]
  have plus1 : 1 + ω = 2 * (Real.cos θ : ℂ) * E := by
    rw [cosE, ω_eq]
    field_simp
    ring
  have minus1 : 1 - ω = -2 * Complex.I * (Real.sin θ : ℂ) * E := by
    rw [sinE, ω_eq]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have fourth_plus : (1 + ω) ^ 4 = (2 * (Real.cos θ : ℂ)) ^ 4 * E ^ 4 := by
    rw [plus1, mul_pow]
  have fourth_minus : (1 - ω) ^ 4 = (2 * (Real.cos θ : ℂ)) ^ 4 * E ^ 4 * (r : ℂ) := by
    have tanc : (Real.sin θ : ℂ) = (Real.tan θ : ℂ) * (Real.cos θ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.tan_mul_cos c0.ne']
    rw [minus1, tanc, hr]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, I4]
    ring
  set common : ℕ → ℂ := fun k => ((2 * (Real.cos θ : ℂ)) ^ 4 * E ^ 4) ^ k with hcommon
  have common0 : ∀ k, common k ≠ 0 := by
    intro k
    refine pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero ?_))
      (pow_ne_zero _ E0))
    exact_mod_cast c0.ne'
  have plusk : ∀ k, plus k = common k * (1 + (r : ℂ) ^ k) := by
    intro k
    simp only [plus, hcommon]
    rw [pow_mul, pow_mul, fourth_plus, fourth_minus, mul_pow _ (r : ℂ)]
    ring
  have minusk : ∀ k, minus k = common k * (1 - (r : ℂ) ^ k) := by
    intro k
    simp only [minus, hcommon]
    rw [pow_mul, pow_mul, fourth_plus, fourth_minus, mul_pow _ (r : ℂ)]
    ring
  have denom : ∀ k : ℕ, 1 ≤ k → (1 - (r : ℂ) ^ k) ≠ 0 := by
    intro k hk h
    have : (r : ℂ) ^ k = 1 := (sub_eq_zero.mp h).symm
    exact rk k hk (by exact_mod_cast this)
  have ratio : ∀ k : ℕ, plus k / minus k = (((1 + r ^ k) / (1 - r ^ k) : ℝ) : ℂ) := by
    intro k
    rw [plusk, minusk, mul_div_mul_left _ _ (common0 k)]
    push_cast
    rfl
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk k' hk' h => ?_⟩
  · rw [minusk]
    exact mul_ne_zero (common0 k) (denom k hk)
  · rw [ratio, Complex.ofReal_im]
  · simp only [ratio, Complex.ofReal_inj] at h
    have d : (1 - r ^ k) ≠ 0 := sub_ne_zero.mpr (Ne.symm (rk k hk))
    have d' : (1 - r ^ k') ≠ 0 := sub_ne_zero.mpr (Ne.symm (rk k' hk'))
    rw [div_eq_div_iff d d'] at h
    have e : r ^ k = r ^ k' := by nlinarith
    exact pow_right_injective₀ r0 r1 e

lemma exp_unit_eighth (N : ℕ) (h8 : N = 8) :
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N)) (Complex.exp_ne_zero _)) ^ (4 : ℤ)
      = -1 := by
  subst h8
  refine Units.ext ?_
  rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul,
    Units.val_neg, Units.val_one]
  rw [show ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 : ℕ)) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- The character with `z ↦ -1`, `c ↦ w` is trivial on every relation `z ^ i * c ^ j = 1`. -/
lemma character_kernel {Γ : Type} [Group Γ] (z c : Γ) (z2 : z ^ 2 = 1) (z1 : z ≠ 1)
    (hord : orderOf z = 2) (w : ℂˣ) (root : IsPrimitiveRoot w (orderOf c))
    (hc : orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c))
    (eighth : orderOf c = 8 → w ^ (4 : ℤ) = -1) (i j : ℤ) (h : z ^ i * c ^ j = 1) :
    (-1 : ℂˣ) ^ i * w ^ j = 1 := by
  have zpar : ∀ i : ℤ, z ^ i = 1 ↔ Even i := by
    intro i
    rw [← orderOf_dvd_iff_zpow_eq_one, hord, even_iff_two_dvd]
    rfl
  have signs : ∀ i : ℤ, Even i → (-1 : ℂˣ) ^ i = 1 := fun i hi => hi.neg_one_zpow
  have cj : c ^ j = (z ^ i)⁻¹ := eq_inv_of_mul_eq_one_right h
  have c2j : c ^ (2 * j) = 1 := by
    rw [mul_comm, zpow_mul, cj, inv_zpow, ← zpow_mul, mul_comm i, zpow_mul]
    have : z ^ (2 : ℤ) = 1 := by exact_mod_cast z2
    rw [this, one_zpow, inv_one]
  have dvd : (orderOf c : ℤ) ∣ 2 * j := orderOf_dvd_iff_zpow_eq_one.mpr c2j
  rcases Int.even_or_odd i with hi | hi
  · have : c ^ j = 1 := by rw [cj, (zpar i).mpr hi, inv_one]
    rw [signs i hi, one_mul]
    exact (root.zpow_eq_one_iff_dvd j).mpr (orderOf_dvd_iff_zpow_eq_one.mpr this)
  · have zi : z ^ i = z := by
      obtain ⟨t, ht⟩ := hi
      rw [ht, zpow_add, zpow_one, (zpar _).mpr (even_two_mul t), one_mul]
    have ne : c ^ j ≠ 1 := by
      rw [cj, zi]
      exact fun h => z1 (inv_eq_one.mp h)
    have notdvd : ¬(orderOf c : ℤ) ∣ j := fun d => ne (orderOf_dvd_iff_zpow_eq_one.mp d)
    rcases hc with h8 | ⟨hp, hodd⟩
    · have w4 := eighth h8
      have w8 : ∀ t : ℤ, w ^ (8 * t) = 1 := fun t => (root.zpow_eq_one_iff_dvd _).mpr (by
        rw [h8]
        exact dvd_mul_right _ _)
      rw [h8] at dvd notdvd
      obtain ⟨t, ht⟩ : ∃ t : ℤ, j = 4 + 8 * t := ⟨(j - 4) / 8, by omega⟩
      rw [ht, zpow_add, w4, w8, mul_one, hi.neg_one_zpow, neg_mul_neg, one_mul]
    · exfalso
      have two : ¬(orderOf c : ℤ) ∣ 2 := fun d => by
        have d' : orderOf c ∣ 2 := by exact_mod_cast d
        have := Nat.le_of_dvd two_pos d'
        have := hp.two_le
        rcases hodd with ⟨t, ht⟩
        omega
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dvd with d | d
      · exact two d
      · exact notdvd d

/-- A character of `⟨z, c⟩` from values `u`, `v` that satisfy every relation of `z`, `c`. -/
lemma character_of_relations {Γ G : Type} [Group Γ] [CommGroup G] (z c : Γ) (commute : Commute z c)
    (u v : G) (rel : ∀ i j : ℤ, z ^ i * c ^ j = 1 → u ^ i * v ^ j = 1) :
    ∃ chi : Subgroup.closure ({z, c} : Set Γ) →* G,
      chi ⟨z, Subgroup.subset_closure (Set.mem_insert _ _)⟩ = u ∧
      chi ⟨c, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ = v := by
  let A : Subgroup Γ := Subgroup.closure ({z, c} : Set Γ)
  let src : Multiplicative (ℤ × ℤ) →* Γ :=
    { toFun := fun x => z ^ x.toAdd.1 * c ^ x.toAdd.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact (commute.zpow_zpow y.toAdd.1 x.toAdd.2).mul_mul_mul_comm _ _ }
  let dst : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun x => u ^ x.toAdd.1 * v ^ x.toAdd.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact mul_mul_mul_comm _ _ _ _ }
  have zA : z ∈ A := Subgroup.subset_closure (Set.mem_insert z {c})
  have cA : c ∈ A := Subgroup.subset_closure (Set.mem_insert_of_mem z (Set.mem_singleton c))
  have into : ∀ x, src x ∈ A := by
    intro x
    change z ^ x.toAdd.1 * c ^ x.toAdd.2 ∈ A
    exact A.mul_mem (A.zpow_mem zA _) (A.zpow_mem cA _)
  let onto : Multiplicative (ℤ × ℤ) →* A := src.codRestrict A into
  have surj : Function.Surjective onto := by
    have range : A ≤ src.range := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro g (rfl | rfl)
      · exact ⟨Multiplicative.ofAdd (1, 0), by simp [src]⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), by simp [src]⟩
    rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ := range hg
    exact ⟨x, Subtype.ext hx⟩
  have kernel : onto.ker ≤ dst.ker := by
    intro x hx
    have h : z ^ x.toAdd.1 * c ^ x.toAdd.2 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact MonoidHom.mem_ker.mpr (rel _ _ h)
  let chi : A →* G := onto.liftOfSurjective surj ⟨dst, kernel⟩
  have value : ∀ x, chi (onto x) = dst x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨chi, ?_, ?_⟩
  · have e : (⟨z, Subgroup.subset_closure (Set.mem_insert _ _)⟩ : A)
        = onto (Multiplicative.ofAdd (1, 0)) := Subtype.ext (by
      change z = z ^ (1 : ℤ) * c ^ (0 : ℤ)
      simp)
    rw [e, value]
    change u ^ (1 : ℤ) * v ^ (0 : ℤ) = u
    simp
  · have e : (⟨c, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ : A)
        = onto (Multiplicative.ofAdd (0, 1)) := Subtype.ext (by
      change c = z ^ (0 : ℤ) * c ^ (1 : ℤ)
      simp)
    rw [e, value]
    change u ^ (0 : ℤ) * v ^ (1 : ℤ) = v
    simp

lemma exists_two_generator_character {Γ : Type} [Group Γ] [Finite Γ] (z c : Γ)
    (commute : Commute z c) (hord : orderOf z = 2)
    (hc : orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c)) :
    ∃ chi : Subgroup.closure ({z, c} : Set Γ) →* ℂˣ,
      ((chi ⟨z, Subgroup.subset_closure (Set.mem_insert _ _)⟩ : ℂˣ) : ℂ) = -1 ∧
      ((chi ⟨c, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ : ℂˣ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / orderOf c) := by
  have N0 : orderOf c ≠ 0 := (orderOf_pos c).ne'
  have z2 : z ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one z
  have z1 : z ≠ 1 := fun h => by
    rw [h, orderOf_one] at hord
    omega
  obtain ⟨w, wval⟩ : ∃ w : ℂˣ, (w : ℂ) = Complex.exp (2 * Real.pi * Complex.I / orderOf c) :=
    ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl⟩
  have root : IsPrimitiveRoot w (orderOf c) := by
    refine IsPrimitiveRoot.coe_units_iff.mp ?_
    rw [wval]
    exact Complex.isPrimitiveRoot_exp _ N0
  have eighth : orderOf c = 8 → w ^ (4 : ℤ) = -1 := by
    intro h8
    have e : w = Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / orderOf c))
        (Complex.exp_ne_zero _) := Units.ext wval
    rw [e]
    exact exp_unit_eighth _ h8
  obtain ⟨chi, cz, cc⟩ := character_of_relations z c commute (-1 : ℂˣ) w
    (character_kernel z c z2 z1 hord w root hc eighth)
  exact ⟨chi, by rw [cz, Units.val_neg, Units.val_one], by rw [cc, wval]⟩

theorem wall_two_character_proved {Γ : Type} [Group Γ] [Finite Γ] (a b c : Γ)
    (hz : ⁅a, b⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅a, b⁆ = 2)
    (hc : orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c)) :
    ∃ chi : Subgroup.closure ({⁅a, b⁆, c} : Set Γ) →* ℂˣ,
      ((chi ⟨⁅a, b⁆, Subgroup.subset_closure (Set.mem_insert _ _)⟩ : ℂˣ) : ℂ) = -1 ∧
      ((chi ⟨c, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ : ℂˣ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / orderOf c) :=
  exists_two_generator_character ⁅a, b⁆ c (Subgroup.mem_center_iff.mp hz c).symm hord hc

/-! ### Case 3 and Theorem 1.3(c) -/

set_option linter.unusedVariables false in
theorem wall_three_proved {Γ : Type} [Group Γ] [Finite Γ] (a b c : Γ)
    (hz : ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅⁅a, b⁆, c⁆ = 2)
    {n m : ℕ} (H : EdgeList n m) :
    (wordCount (wallThreeWord H a b c) 1 : ℤ) -
        wordCount (wallThreeWord H a b c) ⁅⁅a, b⁆, c⁆ = 2 ^ m * indepCount H := by
  classical
  set z := ⁅⁅a, b⁆, c⁆ with hzdef
  let e : (∀ j, Fin (twoThen (Fin n) (Fin m) 2 j)) ≃ (Fin n → Fin 2) × (Fin m → Fin 2) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) (Fin m) 2 j)
  let E : (Fin n → Fin 2) × (Fin m → Fin 2) → ℕ := fun w =>
    ∑ j, (w.2 j).val * (w.1 (H j).1).val * (w.1 (H j).2).val
  have block : ∀ s q t : Fin 2, a ^ s.val * (b ^ q.val * (a⁻¹ ^ s.val * (b⁻¹ ^ q.val *
      (c ^ t.val * (b ^ q.val * (a ^ s.val * (b⁻¹ ^ q.val * (a⁻¹ ^ s.val * c⁻¹ ^ t.val))))))))
      = z ^ (s.val * q.val * t.val) := by
    intro s q t
    have shape : a ^ s.val * (b ^ q.val * (a⁻¹ ^ s.val * (b⁻¹ ^ q.val *
        (c ^ t.val * (b ^ q.val * (a ^ s.val * (b⁻¹ ^ q.val * (a⁻¹ ^ s.val * c⁻¹ ^ t.val))))))))
        = ⁅⁅a ^ s.val, b ^ q.val⁆, c ^ t.val⁆ := by
      simp only [commutatorElement_def, inv_pow, mul_inv_rev, inv_inv, mul_assoc]
    rw [shape]
    have two : ∀ u : Fin 2, u = 0 ∨ u = 1 := by decide
    rcases two s with rfl | rfl <;> rcases two q with rfl | rfl <;> rcases two t with rfl | rfl <;>
      simp [hzdef, commutatorElement_one_left, commutatorElement_one_right]
  have value : ∀ y, wordEval (wallThreeWord H a b c) y = z ^ E (e y) := by
    intro y
    unfold wallThreeWord
    rw [wordEval_flatMap]
    have each : ∀ j : Fin m, wordEval
        (commLetters (.inr j) (.inl (H j).1) a b ++ [powLetter (.inl (H j).2) c] ++
          commLetters (.inl (H j).1) (.inr j) b a ++ [powLetter (.inl (H j).2) c⁻¹]) y
        = z ^ (((e y).2 j).val * ((e y).1 (H j).1).val * ((e y).1 (H j).2).val) := by
      intro j
      rw [← block]
      simp only [commLetters, List.cons_append, List.nil_append, wordEval_cons, wordEval_nil,
        powLetter, Letter.eval, mul_one]
      rfl
    simp only [each]
    rw [list_prod_map_pow, ← Fin.sum_univ_def]
  rw [signed_count _ z hord (fun y => E (e y)) value, Equiv.sum_comp e (fun w => (-1 : ℤ) ^ E w),
    Fintype.sum_prod_type]
  have inner : ∀ x : Fin n → Fin 2, ∑ y : Fin m → Fin 2, (-1 : ℤ) ^ E (x, y)
      = 2 ^ m * if ∀ j, ¬(finTwoEquiv (x (H j).1) = true ∧ finTwoEquiv (x (H j).2) = true)
          then 1 else 0 := by
    intro x
    simp only [E, ← Finset.prod_pow_eq_pow_sum]
    rw [sum_prod_apply (fun (j : Fin m) (t : Fin 2) =>
      (-1 : ℤ) ^ (t.val * (x (H j).1).val * (x (H j).2).val))]
    have one : ∀ s t : Fin 2, ∑ k : Fin 2, (-1 : ℤ) ^ (k.val * s.val * t.val)
        = 2 * if ¬(finTwoEquiv s = true ∧ finTwoEquiv t = true) then 1 else 0 := by decide
    simp only [one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_boole, Finset.mem_univ, true_implies]
  simp only [inner]
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_bool_assign (fun x : Fin n → Bool =>
    if ∀ j, ¬(x (H j).1 = true ∧ x (H j).2 = true) then (1 : ℤ) else 0), Finset.sum_boole]
  unfold indepCount
  rfl

theorem thm_1_3_c_ising_proved {Γ : Type} [Group Γ] [Finite Γ] (a b : Γ)
    (hz : ⁅a, b⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅a, b⁆ = 2)
    {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    (wordCount (o10Word H k a b) 1 : ℤ) - wordCount (o10Word H k a b) ⁅a, b⁆ =
      ∑ x : Fin n → Bool, ((3 : ℤ) ^ k) ^ monoCount H x := by
  classical
  set z := ⁅a, b⁆ with hzdef
  let I := Fin m × Fin k
  let e : (∀ j, Fin (twoThen (Fin n) I 3 j)) ≃ (Fin n → Fin 2) × (I → Fin 3) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) I 3 j)
  let on : Fin 3 → ℕ := fun t => if t.val = 1 then 1 else 0
  let E : (Fin n → Fin 2) × (I → Fin 3) → ℕ := fun w => ∑ i : I,
    on (w.2 i) * ((w.1 (H i.1).1).val + (w.1 (H i.1).2).val)
  have block : ∀ (s : ℕ) (q r : ℕ), a ^ s * (b ^ q * (a⁻¹ ^ s * (b⁻¹ ^ q *
      (a ^ s * (b ^ r * (a⁻¹ ^ s * b⁻¹ ^ r)))))) = z ^ (s * (q + r)) := by
    intro s q r
    rw [mul_add, pow_add, ← central_commutator_pow a b hz, ← central_commutator_pow a b hz]
    simp only [commutatorElement_def, inv_pow, mul_assoc]
  have value : ∀ y, wordEval (o10Word H k a b) y = z ^ E (e y) := by
    intro y
    unfold o10Word
    rw [wordEval_flatMap]
    have letter : ∀ (i : I) (g : Γ),
        (onMatching (n := twoThen (Fin n) I 3) (.inr i) 1 g).eval y = g ^ on ((e y).2 i) := by
      intro i g
      change (if ((e y).2 i).val = 1 then g else 1) = _
      simp only [on]
      split_ifs <;> simp
    have each : ∀ (j : Fin m) (c : Fin k), wordEval
        [onMatching (.inr (j, c)) 1 a, powLetter (.inl (H j).1) b,
          onMatching (.inr (j, c)) 1 a⁻¹, powLetter (.inl (H j).1) b⁻¹,
          onMatching (.inr (j, c)) 1 a, powLetter (.inl (H j).2) b,
          onMatching (.inr (j, c)) 1 a⁻¹, powLetter (.inl (H j).2) b⁻¹] y
        = z ^ (on ((e y).2 (j, c)) * (((e y).1 (H j).1).val + ((e y).1 (H j).2).val)) := by
      intro j c
      rw [← block]
      simp only [wordEval_cons, wordEval_nil, letter, mul_one]
      rfl
    have row : ∀ j : Fin m, wordEval ((List.finRange k).flatMap fun c =>
        [onMatching (.inr (j, c)) 1 a, powLetter (.inl (H j).1) b,
          onMatching (.inr (j, c)) 1 a⁻¹, powLetter (.inl (H j).1) b⁻¹,
          onMatching (.inr (j, c)) 1 a, powLetter (.inl (H j).2) b,
          onMatching (.inr (j, c)) 1 a⁻¹, powLetter (.inl (H j).2) b⁻¹]) y
        = z ^ ∑ c : Fin k,
            on ((e y).2 (j, c)) * (((e y).1 (H j).1).val + ((e y).1 (H j).2).val) := by
      intro j
      rw [wordEval_flatMap]
      simp only [each]
      rw [list_prod_map_pow, ← Fin.sum_univ_def]
    simp only [row]
    rw [list_prod_map_pow, ← Fin.sum_univ_def]
    exact congrArg (z ^ ·) (Fintype.sum_prod_type (f := fun i : Fin m × Fin k =>
      on ((e y).2 i) * (((e y).1 (H i.1).1).val + ((e y).1 (H i.1).2).val))).symm
  rw [signed_count _ z hord (fun y => E (e y)) value, Equiv.sum_comp e (fun w => (-1 : ℤ) ^ E w),
    Fintype.sum_prod_type,
    ← sum_bool_assign (fun x : Fin n → Bool => ((3 : ℤ) ^ k) ^ monoCount H x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [E, ← Finset.prod_pow_eq_pow_sum]
  rw [sum_prod_apply (fun (i : I) (t : Fin 3) =>
    (-1 : ℤ) ^ (on t * ((x (H i.1).1).val + (x (H i.1).2).val))), Fintype.prod_prod_type]
  have one : ∀ s t : Fin 2, ∑ u : Fin 3, (-1 : ℤ) ^ (on u * (s.val + t.val))
      = 3 ^ (if finTwoEquiv s = finTwoEquiv t then 1 else 0) := by
    intro s t
    revert s t
    decide
  simp only [one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_mul]
  unfold monoCount
  rw [Finset.card_filter, mul_comm]

/-! ### The three cases are exhaustive -/

theorem thm_1_3_walls_exhaustive_proved (Γ : Type) [Group Γ] [Finite Γ]
    (hnil : Group.IsNilpotent Γ) (hna : ¬ IsAbelianGroup Γ) (hq : ¬ InQ4 Γ) :
    (∃ (p : ℕ) (a b : Γ), p.Prime ∧ Odd p ∧ ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = p) ∨
    (∃ a b c : Γ, ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = 2 ∧
      (orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c))) ∨
    (∃ a b c : Γ, ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅⁅a, b⁆, c⁆ = 2) := by
  classical
  -- an element of prime order from a central commutator
  have central_pow : ∀ x y : Γ, ⁅x, y⁆ ∈ Subgroup.center Γ → ∀ q : ℕ, q ∣ orderOf ⁅x, y⁆ →
      ⁅x, y ^ (orderOf ⁅x, y⁆ / q)⁆ ∈ Subgroup.center Γ ∧
        orderOf ⁅x, y ^ (orderOf ⁅x, y⁆ / q)⁆ = q := by
    intro x y hc q hdvd
    have order : orderOf ⁅x, y⁆ ≠ 0 := (orderOf_pos _).ne'
    have e : ⁅x, y ^ (orderOf ⁅x, y⁆ / q)⁆ = ⁅x, y⁆ ^ (orderOf ⁅x, y⁆ / q) := by
      have := central_commutator_pow x y hc 1 (orderOf ⁅x, y⁆ / q)
      rwa [pow_one, one_mul] at this
    rw [e]
    exact ⟨pow_mem hc _, orderOf_pow_orderOf_div order hdvd⟩
  have odd_of : ∀ q : ℕ, q.Prime → q ≠ 2 → Odd q := fun q hq' h => hq'.odd_of_ne_two h
  by_cases class2 : ∀ x y : Γ, ⁅x, y⁆ ∈ Subgroup.center Γ
  swap
  · -- class at least three
    obtain ⟨N, hN⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
    set S : ℕ → Subgroup Γ := (⊤ : Subgroup Γ).lowerCentralSeries with hS
    have anti : Antitone S := by
      refine antitone_nat_of_succ_le fun k => ?_
      have : (S k).Normal := inferInstanceAs ((⊤ : Subgroup Γ).lowerCentralSeries k).Normal
      change ⁅S k, (⊤ : Subgroup Γ)⁆ ≤ S k
      exact Subgroup.commutator_le_left _ _
    have deepest : ∀ d k, N - k = d → ∀ a b c : Γ, ⁅⁅a, b⁆, c⁆ ∈ S k → ⁅⁅a, b⁆, c⁆ ≠ 1 →
        ∃ a b c : Γ, ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ ∧ ⁅⁅a, b⁆, c⁆ ≠ 1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k hk a b c mem ne
        by_cases central : ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ
        · exact ⟨a, b, c, central, ne⟩
        have kN : k < N := by
          by_contra h
          have := anti (not_lt.mp h) mem
          rw [hN] at this
          exact ne (Subgroup.mem_bot.mp this)
        obtain ⟨g, hg⟩ : ∃ g : Γ, ⁅⁅⁅a, b⁆, c⁆, g⁆ ≠ 1 := by
          by_contra h
          push Not at h
          exact central (Subgroup.mem_center_iff.mpr fun g =>
            (commutatorElement_eq_one_iff_mul_comm.mp (h g)).symm)
        have deeper : ⁅⁅⁅a, b⁆, c⁆, g⁆ ∈ S (k + 1) :=
          Subgroup.commutator_mem_commutator mem (Subgroup.mem_top g)
        exact ih (N - (k + 1)) (by omega) (k + 1) rfl ⁅a, b⁆ c g deeper hg
    obtain ⟨x, y, hxy⟩ : ∃ x y : Γ, ⁅x, y⁆ ∉ Subgroup.center Γ := by
      push Not at class2
      exact class2
    obtain ⟨c, hc⟩ : ∃ c : Γ, ⁅⁅x, y⁆, c⁆ ≠ 1 := by
      by_contra h
      push Not at h
      exact hxy (Subgroup.mem_center_iff.mpr fun g =>
        (commutatorElement_eq_one_iff_mul_comm.mp (h g)).symm)
    obtain ⟨a, b, c', central, ne⟩ := deepest N 0 (Nat.sub_zero N) x y c
      (Subgroup.mem_top _) hc
    obtain ⟨q, hq', hdvd⟩ := Nat.exists_prime_and_dvd
      (show orderOf ⁅⁅a, b⁆, c'⁆ ≠ 1 from fun h => ne (orderOf_eq_one_iff.mp h))
    obtain ⟨m1, m2⟩ := central_pow ⁅a, b⁆ c' central q hdvd
    by_cases h2 : q = 2
    · exact Or.inr (Or.inr ⟨a, b, _, m1, m2.trans h2⟩)
    · exact Or.inl ⟨q, ⁅a, b⁆, _, hq', odd_of q hq' h2, m1, m2⟩
  by_cases odd : ∃ (x y : Γ) (q : ℕ), q.Prime ∧ q ≠ 2 ∧ q ∣ orderOf ⁅x, y⁆
  · obtain ⟨x, y, q, hq', h2, hdvd⟩ := odd
    obtain ⟨m1, m2⟩ := central_pow x y (class2 x y) q hdvd
    exact Or.inl ⟨q, x, _, hq', odd_of q hq' h2, m1, m2⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : Γ, x * y ≠ y * x := by
    unfold IsAbelianGroup at hna
    push Not at hna
    exact hna
  have c1 : ⁅x, y⁆ ≠ 1 := fun h => hxy (commutatorElement_eq_one_iff_mul_comm.mp h)
  obtain ⟨q, hq', hdvd⟩ := Nat.exists_prime_and_dvd
    (show orderOf ⁅x, y⁆ ≠ 1 from fun h => c1 (orderOf_eq_one_iff.mp h))
  have q2 : q = 2 := by
    by_contra h
    exact odd ⟨x, y, q, hq', h, hdvd⟩
  obtain ⟨m1, m2⟩ := central_pow x y (class2 x y) q hdvd
  by_cases special : ∃ c : Γ, orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c)
  · obtain ⟨c, hc⟩ := special
    exact Or.inr (Or.inl ⟨x, _, c, m1, m2.trans q2, hc⟩)
  refine absurd ?_ hq
  have fourth : ∀ g : Γ, g ^ 4 = 1 := by
    intro g
    have order : orderOf g ≠ 0 := (orderOf_pos _).ne'
    have only2 : ∀ {d : ℕ}, d.Prime → d ∣ orderOf g → d = 2 := by
      intro d hd hdg
      by_contra h
      have e := orderOf_pow_orderOf_div order hdg
      exact special ⟨_, Or.inr ⟨by rw [e]; exact hd, by rw [e]; exact odd_of d hd h⟩⟩
    have power := Nat.eq_prime_pow_of_unique_prime_dvd order only2
    set k := (orderOf g).primeFactorsList.length with hk
    have small : k ≤ 2 := by
      by_contra h
      have eight : 8 ∣ orderOf g := by
        rw [power]
        exact pow_dvd_pow 2 (by omega : 3 ≤ k)
      exact special ⟨_, Or.inl (orderOf_pow_orderOf_div order eight)⟩
    have : orderOf g ∣ 4 := by
      rw [power]
      exact pow_dvd_pow 2 small
    exact orderOf_dvd_iff_pow_eq_one.mp this
  refine ⟨fun g => ⟨2, fourth g⟩, ?_, fourth⟩
  exact Subgroup.commutator_le.mpr fun g _ h _ => class2 g h

end GroupMatching
