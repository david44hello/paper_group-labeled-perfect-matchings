/-
The word identities of Proposition 5.3, of the three nilpotent cases and of Theorem 1.3(c).
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.WordSums
public import GroupMatching.Proofs.Cyclotomic
public import GroupMatching.Proofs.Elements
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-! ### Sums over assignments -/

section Sums

variable {ι : Type} {n : ι → ℕ} {Γ : Type} [Group Γ]

lemma sum_mul_wordCount [Fintype ι] [DecidableEq ι] (W : List (Letter ι n Γ)) (V : Subgroup Γ)
    [Fintype V] {R : Type*} [CommSemiring R] (val : (∀ j, Fin (n j)) → V)
    (hval : ∀ z, wordEval W z = val z) (f : V → R) :
    ∑ g : V, f g * (wordCount W (g : Γ) : R) = ∑ z, f (val z) := by
  classical
  have fibre : ∀ g : V, wordCount W (g : Γ) = (Finset.univ.filter fun z => val z = g).card := by
    intro g
    rw [wordCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext z
    simp [hval]
  rw [← Finset.sum_fiberwise' Finset.univ val f]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, fibre]

/-- For an element of order two, the difference of the two counts is a signed sum. -/
lemma signed_count [Fintype ι] [DecidableEq ι] (W : List (Letter ι n Γ)) (z : Γ)
    (hz : orderOf z = 2) (E : (∀ j, Fin (n j)) → ℕ) (hval : ∀ y, wordEval W y = z ^ E y) :
    (wordCount W 1 : ℤ) - wordCount W z = ∑ y, (-1) ^ E y := by
  classical
  have z2 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have z1 : z ≠ 1 := fun h => by
    rw [h, orderOf_one] at hz
    omega
  have value : ∀ y, (wordEval W y = 1 ↔ E y % 2 = 0) ∧ (wordEval W y = z ↔ E y % 2 = 1) := by
    intro y
    rw [hval, pow_eq_pow_mod (E y) z2]
    rcases Nat.mod_two_eq_zero_or_one (E y) with h | h <;> rw [h]
    · simp [Ne.symm z1]
    · simp [z1]
  have count : ∀ g : Γ, (wordCount W g : ℤ) = ∑ y, if wordEval W y = g then (1 : ℤ) else 0 := by
    intro g
    rw [Finset.sum_boole, wordCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [count, count, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [if_congr (value y).1 rfl rfl, if_congr (value y).2 rfl rfl, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (E y) with h | h <;> simp [h]

lemma map_prod_finRange {G M : Type*} [Monoid G] [CommMonoid M] (f : G →* M) {m : ℕ}
    (g : Fin m → G) : f ((List.finRange m).map g).prod = ∏ j, f (g j) := by
  rw [map_list_prod, List.map_map, Fin.prod_univ_def]
  rfl

/-- Summing a product of independent factors over all functions. -/
lemma sum_prod_apply {I K R : Type*} [Fintype I] [DecidableEq I] [Fintype K] [CommSemiring R]
    (h : I → K → R) : ∑ y : I → K, ∏ i, h i (y i) = ∏ i, ∑ k, h i k :=
  (Fintype.prod_sum h).symm

end Sums

lemma finTwoEquiv_zero : finTwoEquiv 0 = false := rfl

lemma finTwoEquiv_one : finTwoEquiv 1 = true := rfl

/-- A functional over `ℤ/p` that is `1` on a given nonzero vector. -/
lemma exists_dual_eq_one {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (x : M) (hx : x ≠ 0) : ∃ f : M →+ ZMod p, f x = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hx
  refine ⟨((f x)⁻¹ • f).toAddMonoidHom, ?_⟩
  change (f x)⁻¹ * f x = 1
  exact inv_mul_cancel₀ hf

/-! ### Proposition 5.3 -/

section Section

variable {Γ : Type} [Group Γ]

set_option linter.unusedVariables false in
theorem prop_5_3_block_proved {Γ : Type} [Group Γ] (V : Subgroup Γ) (a v : Γ) (hv : v ∈ V)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (xu xv y : Fin 2) :
    ⁅a ^ xv.val, ⁅a ^ xu.val, v ^ y.val⁆⁆ = ⁅a, ⁅a, v⁆⁆ ^ (y.val * xu.val * xv.val) := by
  have two : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases two xu with rfl | rfl <;> rcases two xv with rfl | rfl <;> rcases two y with rfl | rfl <;>
    simp [commutatorElement_one_left, commutatorElement_one_right]

lemma commutator_mem_section (V : Subgroup Γ) (a w : Γ) (hw : w ∈ V)
    (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V) : ⁅a, w⁆ ∈ V := by
  rw [commutatorElement_def]
  exact mul_mem (hnorm w hw) (inv_mem hw)

lemma commutator_inv_section (V : Subgroup Γ) (a w : Γ) (hw : w ∈ V)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V) :
    ⁅a, w⁻¹⁆ = ⁅a, w⁆⁻¹ := by
  have h := hcomm _ (inv_mem (hnorm w hw)) w hw
  calc ⁅a, w⁻¹⁆ = (a * w * a⁻¹)⁻¹ * w := by rw [commutatorElement_def]; group
    _ = w * (a * w * a⁻¹)⁻¹ := h
    _ = ⁅a, w⁆⁻¹ := by rw [commutatorElement_def]; group

set_option linter.unusedVariables false in
theorem prop_5_3_u0_proved {Γ : Type} [Group Γ] (V : Subgroup Γ) (a v : Γ) (hv : v ∈ V)
    (hv1 : v ≠ 1) (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (hfree : ∀ x ∈ V, a * x * a⁻¹ = x → x = 1) : ⁅a, ⁅a, v⁆⁆ ∈ V ∧ ⁅a, ⁅a, v⁆⁆ ≠ 1 := by
  have step : ∀ w ∈ V, w ≠ 1 → ⁅a, w⁆ ∈ V ∧ ⁅a, w⁆ ≠ 1 := by
    intro w hw hw1
    refine ⟨commutator_mem_section V a w hw hnorm, fun h => hw1 (hfree w hw ?_)⟩
    rw [commutatorElement_def] at h
    exact mul_inv_eq_one.mp h
  obtain ⟨m1, n1⟩ := step v hv hv1
  exact step _ m1 n1

/-- The ten letters of one block. -/
lemma block_value {ι : Type} {n : ι → ℕ} (V : Subgroup Γ) (a v : Γ) (hv : v ∈ V)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (xu xv y : ι) (z : ∀ j, Fin (n j)) (hu : (z xu).val < 2) (hv' : (z xv).val < 2)
    (hy : (z y).val < 2) :
    wordEval (doubleCommutatorBlock xu xv y a v) z
      = ⁅a, ⁅a, v⁆⁆ ^ ((z y).val * (z xu).val * (z xv).val) := by
  have h := prop_5_3_block_proved V a v hv hcomm hnorm ⟨_, hu⟩ ⟨_, hv'⟩ ⟨_, hy⟩
  change ⁅a ^ (z xv).val, ⁅a ^ (z xu).val, v ^ (z y).val⁆⁆ = _ at h
  rw [← h]
  simp only [doubleCommutatorBlock, wordEval_cons, wordEval_nil, powLetter, Letter.eval, mul_one,
    commutatorElement_def, inv_pow, mul_inv_rev, inv_inv, mul_assoc]

end Section

/-- A homomorphism `ℤ/p → G` from an element whose `p`-th power is `1`. -/
def powHom {G : Type*} [Monoid G] (p : ℕ) [NeZero p] (w : G) (hw : w ^ p = 1) :
    Multiplicative (ZMod p) →* G where
  toFun x := w ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hw).symm

theorem prop_5_3_characters_proved {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (V : Subgroup Γ) (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hexp : ∀ x ∈ V, x ^ p = 1)
    (u0 : V) (hu0 : u0 ≠ 1) :
    (∃ chi : V →* ℂˣ, ((chi u0 : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p)) ∧
      (p = 2 → ∃ chi : V →* ℤˣ, chi u0 = -1) ∧
      ∃ c : V →* Multiplicative (ZMod p), (c u0).toAdd = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun x y => Subtype.ext (hcomm _ x.2 _ y.2) }
  have expo : ∀ x : Additive V, p • x = 0 := fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by
      rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      exact hexp _ x.toMul.2)
  let : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule expo
  have ne : Additive.ofMul u0 ≠ 0 := fun h => hu0 (Additive.ofMul.injective h)
  obtain ⟨f, hf⟩ := exists_dual_eq_one (p := p) _ ne
  let c : V →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (f (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y => by rw [ofMul_mul, map_add, ofAdd_add] }
  have hc : (c u0).toAdd = 1 := hf
  have value : ∀ {G : Type} [Monoid G] (w : G) (hw : w ^ p = 1), (powHom p w hw).comp c u0 = w := by
    intro G _ w hw
    change w ^ (c u0).toAdd.val = w
    rw [hc, ZMod.val_one, pow_one]
  refine ⟨?_, ?_, c, hc⟩
  · have root := Complex.isPrimitiveRoot_exp p hp.ne_zero
    set w : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / p)) (Complex.exp_ne_zero _)
      with hw
    have wp : w ^ p = 1 := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact root.pow_eq_one
    refine ⟨(powHom p w wp).comp c, ?_⟩
    rw [value]
    rfl
  · intro h2
    have m1 : (-1 : ℤˣ) ^ p = 1 := by
      rw [h2]
      rfl
    exact ⟨(powHom p (-1 : ℤˣ) m1).comp c, value _ m1⟩

lemma insideCount_prod {n m : ℕ} (H : EdgeList n m) (x : Fin n → Bool) {R : Type*} [CommMonoid R]
    (w : R) : ∏ j, w ^ (if x (H j).1 = true ∧ x (H j).2 = true then 1 else 0)
      = w ^ insideCount H x := by
  rw [Finset.prod_pow_eq_pow_sum]
  unfold insideCount
  rw [Finset.card_filter]

lemma fin_two_val (t : Fin 2) : t.val = if finTwoEquiv t = true then 1 else 0 := by
  revert t
  decide

/-- Sums over `Fin 2`-valued assignments as sums over Boolean ones. -/
lemma sum_bool_assign {n : ℕ} {R : Type*} [AddCommMonoid R] (F : (Fin n → Bool) → R) :
    ∑ x : Fin n → Fin 2, F (fun i => finTwoEquiv (x i)) = ∑ x : Fin n → Bool, F x :=
  Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin n => finTwoEquiv) F

theorem prop_5_3_two_proved {Γ : Type} [Group Γ] [Finite Γ] (V : Subgroup Γ) [Fintype V] (a v : Γ)
    (hv : v ∈ V) (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V) (chi : V →* ℤˣ) (hu0 : ⁅a, ⁅a, v⁆⁆ ∈ V)
    (hchi : chi ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ = -1) {n m : ℕ} (H : EdgeList n m) :
    ∑ g : V, ((chi g : ℤˣ) : ℤ) * (wordCount (doubleCommutatorWord H a v) (g : Γ) : ℤ) =
      2 ^ m * indepCount H := by
  classical
  set U : V := ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ with hU
  let e : (∀ j, Fin (twoThen (Fin n) (Fin m) 2 j)) ≃ (Fin n → Fin 2) × (Fin m → Fin 2) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) (Fin m) 2 j)
  let g : (Fin n → Fin 2) × (Fin m → Fin 2) → Fin m → V := fun w j =>
    U ^ ((w.2 j).val * (w.1 (H j).1).val * (w.1 (H j).2).val)
  have hval : ∀ z, wordEval (doubleCommutatorWord H a v) z
      = (((List.finRange m).map (g (e z))).prod : V) := by
    intro z
    refine flatMap_blocks V _ (g (e z)) z fun j => ?_
    rw [SubmonoidClass.coe_pow]
    exact block_value V a v hv hcomm hnorm _ _ _ z ((e z).1 (H j).1).isLt ((e z).1 (H j).2).isLt
      ((e z).2 j).isLt
  let f : V →* ℤ := (Units.coeHom ℤ).comp chi
  have fU : f U = -1 := by
    change ((chi U : ℤˣ) : ℤ) = -1
    rw [hchi]
    rfl
  change ∑ g : V, f g * _ = _
  rw [sum_mul_wordCount _ V (fun z => ((List.finRange m).map (g (e z))).prod) hval f,
    Equiv.sum_comp e (fun w => f ((List.finRange m).map (g w)).prod), Fintype.sum_prod_type]
  have inner : ∀ x : Fin n → Fin 2,
      ∑ y : Fin m → Fin 2, f ((List.finRange m).map (g (x, y))).prod
        = 2 ^ m * if ∀ j, ¬(finTwoEquiv (x (H j).1) = true ∧ finTwoEquiv (x (H j).2) = true)
            then 1 else 0 := by
    intro x
    have term : ∀ y : Fin m → Fin 2, f ((List.finRange m).map (g (x, y))).prod
        = ∏ j, (-1 : ℤ) ^ ((y j).val * (x (H j).1).val * (x (H j).2).val) := by
      intro y
      rw [map_prod_finRange]
      exact Finset.prod_congr rfl fun j _ => by rw [map_pow, fU]
    simp only [term]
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

lemma one_add_mul_one_add_inv (p : ℕ) :
    (1 + Complex.exp (2 * Real.pi * Complex.I / p))
        * (1 + (Complex.exp (2 * Real.pi * Complex.I / p))⁻¹)
      = 4 * (Real.cos (Real.pi / p) : ℂ) ^ 2 := by
  have angle : (2 * Real.pi * Complex.I / p : ℂ) = ((Real.pi / p : ℝ) : ℂ) * Complex.I
      + ((Real.pi / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [angle, Complex.exp_add, Complex.ofReal_cos, Complex.cos]
  set w := Complex.exp (((Real.pi / p : ℝ) : ℂ) * Complex.I) with hw
  have w0 : w ≠ 0 := Complex.exp_ne_zero _
  have neg : Complex.exp (-((Real.pi / p : ℝ) : ℂ) * Complex.I) = w⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  rw [neg]
  field_simp
  ring

set_option linter.unusedVariables false in
theorem prop_5_3_odd_exact_proved {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (V : Subgroup Γ) [Fintype V] (a v : Γ) (hv : v ∈ V)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (chi : V →* ℂˣ) (hu0 : ⁅a, ⁅a, v⁆⁆ ∈ V)
    (hchi : ((chi ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p))
    {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    ∑ g : V, ((chi g : ℂˣ) : ℂ) * (wordCount (pairedWord H k a v) (g : Γ) : ℂ) =
      4 ^ (k * m) *
        ∑ x : Fin n → Bool, ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k)) ^ insideCount H x := by
  classical
  set U : V := ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ with hU
  set w := Complex.exp (2 * Real.pi * Complex.I / p) with hw
  let I := Fin m × Fin k × Bool
  let e : (∀ j, Fin (twoThen (Fin n) I 2 j)) ≃ (Fin n → Fin 2) × (I → Fin 2) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) I 2 j)
  let g : (Fin n → Fin 2) × (I → Fin 2) → Fin m → Fin k → V := fun z j c =>
    U ^ ((z.2 (j, c, false)).val * (z.1 (H j).1).val * (z.1 (H j).2).val)
      * U⁻¹ ^ ((z.2 (j, c, true)).val * (z.1 (H j).1).val * (z.1 (H j).2).val)
  let total : (Fin n → Fin 2) × (I → Fin 2) → V := fun z =>
    ((List.finRange m).map fun j => ((List.finRange k).map (g z j)).prod).prod
  have inverse : ⁅a, ⁅a, v⁻¹⁆⁆ = ⁅a, ⁅a, v⁆⁆⁻¹ := by
    rw [commutator_inv_section V a v hv hcomm hnorm,
      commutator_inv_section V a _ (commutator_mem_section V a v hv hnorm) hcomm hnorm]
  have hval : ∀ z, wordEval (pairedWord H k a v) z = total (e z) := by
    intro z
    refine flatMap_blocks V _ _ z fun j => ?_
    refine flatMap_blocks V _ _ z fun c => ?_
    rw [wordEval_append, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow,
      InvMemClass.coe_inv]
    congr 1
    · exact block_value V a v hv hcomm hnorm _ _ _ z ((e z).1 (H j).1).isLt
        ((e z).1 (H j).2).isLt ((e z).2 (j, c, false)).isLt
    · have h := block_value V a v⁻¹ (inv_mem hv) hcomm hnorm (.inl (H j).1) (.inl (H j).2)
        (.inr (j, c, true)) z ((e z).1 (H j).1).isLt ((e z).1 (H j).2).isLt
        ((e z).2 (j, c, true)).isLt
      rw [inverse] at h
      exact h
  let f : V →* ℂ := (Units.coeHom ℂ).comp chi
  have fU : f U = w := hchi
  have fUi : f U⁻¹ = w⁻¹ := by
    change ((chi U⁻¹ : ℂˣ) : ℂ) = w⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact congrArg _ hchi
  change ∑ g : V, f g * _ = _
  rw [sum_mul_wordCount _ V (fun z => total (e z)) hval f,
    Equiv.sum_comp e (fun z => f (total z)), Fintype.sum_prod_type]
  have inner : ∀ x : Fin n → Fin 2, ∑ y : I → Fin 2, f (total (x, y))
      = 4 ^ (k * m) * ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k))
          ^ insideCount H (fun i => finTwoEquiv (x i)) := by
    intro x
    let h : I → Fin 2 → ℂ := fun i t =>
      (if i.2.2 then w⁻¹ else w) ^ (t.val * (x (H i.1).1).val * (x (H i.1).2).val)
    have term : ∀ y : I → Fin 2, f (total (x, y)) = ∏ i, h i (y i) := by
      intro y
      rw [map_prod_finRange, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_prod_finRange, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      simp only [g, h, map_mul, map_pow, fU, fUi, ite_true, Bool.false_eq_true, ite_false]
    simp only [term]
    rw [sum_prod_apply h, Fintype.prod_prod_type]
    have edge : ∀ j : Fin m, ∏ y : Fin k × Bool, ∑ t, h (j, y) t
        = 4 ^ k * ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k))
            ^ (if finTwoEquiv (x (H j).1) = true ∧ finTwoEquiv (x (H j).2) = true
                then 1 else 0) := by
      intro j
      have value : ∀ c : Fin k, (∑ t, h (j, c, true) t) * (∑ t, h (j, c, false) t)
          = 4 * ((Real.cos (Real.pi / p) : ℂ) ^ 2)
              ^ (if finTwoEquiv (x (H j).1) = true ∧ finTwoEquiv (x (H j).2) = true
                  then 1 else 0) := by
        intro c
        simp only [h, Fin.sum_univ_two, ite_true, Bool.false_eq_true, ite_false, Fin.val_zero,
          Fin.val_one, zero_mul, pow_zero, one_mul]
        have two : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
        rcases two (x (H j).1) with h1 | h1 <;> rcases two (x (H j).2) with h2 | h2 <;>
          simp only [h1, h2, Fin.val_zero, Fin.val_one, mul_zero, mul_one, pow_zero, pow_one,
            finTwoEquiv_zero, finTwoEquiv_one, Bool.false_eq_true, and_true, and_false,
            ite_true, ite_false]
        · norm_num
        · norm_num
        · norm_num
        · rw [mul_comm]
          exact one_add_mul_one_add_inv p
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
    unfold insideCount
    rw [Finset.card_filter]
  simp only [inner]
  rw [← Finset.mul_sum, sum_bool_assign (fun x : Fin n → Bool =>
    ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k)) ^ insideCount H x)]

theorem prop_5_3_points_proved (p : ℕ) (hp : 3 ≤ p) :
    Function.Injective (fun k : ℕ => Real.cos (Real.pi / p) ^ (2 * k)) ∧
      ∀ {n m : ℕ} (H : EdgeList n m),
        ∑ x : Fin n → Bool, (0 : ℂ) ^ insideCount H x = indepCount H := by
  have pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have angle0 : 0 < Real.pi / p := div_pos Real.pi_pos pos
  have angle1 : Real.pi / p ≤ Real.pi / 3 := by
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ?_
    exact_mod_cast hp
  have c0 : 0 < Real.cos (Real.pi / p) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have c1 : Real.cos (Real.pi / p) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) angle0
    rwa [Real.cos_zero] at this
  constructor
  · intro k k' h
    have := pow_right_injective₀ c0 c1.ne h
    omega
  · intro n m H
    unfold indepCount
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zero_pow_eq]
    refine if_congr ?_ rfl rfl
    unfold insideCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun h j => h (Finset.mem_univ j), fun h j _ => h j⟩

theorem prop_5_3_parity_proved (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ copies : ℕ, 1 ≤ copies ∧
      ∀ (Γ : Type) [Group Γ] [Finite Γ] (V : Subgroup Γ) (a v : Γ), v ∈ V →
        (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) → (∀ x ∈ V, a * x * a⁻¹ ∈ V) →
        ∀ (c : V →* Multiplicative (ZMod p)) (hu0 : ⁅a, ⁅a, v⁆⁆ ∈ V),
          (c ⟨⁅a, ⁅a, v⁆⁆, hu0⟩).toAdd = 1 → ∀ {n m : ℕ} (H : EdgeList n m),
            (indepCount H : ZMod 2) =
              (classCount (parityWord H copies a v ⁅a, ⁅a, v⁆⁆) V c 0 : ZMod 2) -
                classCount (parityWord H copies a v ⁅a, ⁅a, v⁆⁆) V c ((p - 1 : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := CycRing.finite p 2
  have := CycRing.nontrivial p 2
  have hne : (2 : ℕ) ≠ p := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  refine ⟨Nat.card (CycRing p 2)ˣ, Nat.card_pos,
    fun Γ _ _ V a v hv hcomm hnorm c hu0 hc n m H => ?_⟩
  classical
  set copies := Nat.card (CycRing p 2)ˣ with hcopies
  set U : V := ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ with hU
  let I := Fin m × Fin copies
  let e : (∀ j, Fin (twoThen (Fin n) I 2 j)) ≃ (Fin n → Fin 2) × (I → Fin 2) :=
    Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) I 2 j)
  let g : (Fin n → Fin 2) × (I → Fin 2) → Fin m → Fin copies → V := fun z j d =>
    U ^ ((z.2 (j, d)).val * (z.1 (H j).1).val * (z.1 (H j).2).val) * U⁻¹ ^ (z.2 (j, d)).val
  let total : (Fin n → Fin 2) × (I → Fin 2) → V := fun z =>
    ((List.finRange m).map fun j => ((List.finRange copies).map (g z j)).prod).prod
  let E : (Fin n → Fin 2) × (I → Fin 2) → ℕ := fun z => ∑ i : I,
    (z.2 i).val * ((z.1 (H i.1).1).val * (z.1 (H i.1).2).val + (p - 1))
  have hval : ∀ z, wordEval (parityWord H copies a v ⁅a, ⁅a, v⁆⁆) z = total (e z) := by
    intro z
    refine flatMap_blocks V _ _ z fun j => ?_
    refine flatMap_blocks V _ _ z fun d => ?_
    rw [wordEval_append, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow,
      InvMemClass.coe_inv]
    congr 1
    · exact block_value V a v hv hcomm hnorm _ _ _ z ((e z).1 (H j).1).isLt
        ((e z).1 (H j).2).isLt ((e z).2 (j, d)).isLt
    · rw [wordEval_cons, wordEval_nil, mul_one]
      rfl
  have p1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have cval : ∀ w, (c (total w)).toAdd = (E w : ZMod p) := by
    intro w
    have step : ∀ j d, (c (g w j d)).toAdd
        = ((w.2 (j, d)).val * ((w.1 (H j).1).val * (w.1 (H j).2).val + (p - 1)) : ℕ) := by
      intro j d
      simp only [g, map_mul, map_pow, map_inv, toAdd_mul, toAdd_pow, toAdd_inv, hc]
      rw [Nat.cast_mul, Nat.cast_add, p1]
      simp only [nsmul_eq_mul, Nat.cast_mul]
      ring
    change (c ((List.finRange m).map fun j =>
      ((List.finRange copies).map (g w j)).prod).prod).toAdd = _
    rw [toAdd_prod_blocks]
    simp only [toAdd_prod_blocks, step, E, Nat.cast_sum]
    exact (Fintype.sum_prod_type' fun (j : Fin m) (d : Fin copies) =>
      (((w.2 (j, d)).val * ((w.1 (H j).1).val * (w.1 (H j).2).val + (p - 1)) : ℕ) : ZMod p)).symm
  have counts : ∀ r : ZMod p, classCount (parityWord H copies a v ⁅a, ⁅a, v⁆⁆) V c r
      = Nat.card {w // (E w : ZMod p) = r} := by
    intro r
    rw [classCount_eq_natCard _ V c r (fun z => total (e z)) hval]
    refine Nat.card_congr (e.subtypeEquiv fun z => ?_)
    rw [cval]
  rw [counts, counts]
  refine CycRing.count_eq p 2 E (indepCount H) ?_
  set zeta := CycRing.zeta p 2 with hzeta
  have two : (2 : CycRing p 2) = 0 := by exact_mod_cast CycRing.natCast_ell p 2
  have zp : zeta ^ p = 1 := CycRing.zeta_pow_p p 2
  have unit : IsUnit (1 + zeta ^ (p - 1)) := by
    have last : zeta ^ (p - 1) * zeta = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, zp]
    have e1 : 1 + zeta ^ (p - 1) = zeta ^ (p - 1) * (zeta - 1) := by
      rw [mul_sub, last, mul_one]
      linear_combination (zeta ^ (p - 1)) * two
    rw [e1]
    exact ((CycRing.isUnit_zeta p 2).pow _).mul (CycRing.isUnit_zeta_sub_one p 2 hne)
  have power : (1 + zeta ^ (p - 1)) ^ copies = 1 := by
    have h := congrArg Units.val (pow_card_eq_one' (x := unit.unit))
    rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
  have factor : ∀ x : Fin n → Fin 2, ∑ y : I → Fin 2, zeta ^ E (x, y)
      = if ∀ j, ¬(finTwoEquiv (x (H j).1) = true ∧ finTwoEquiv (x (H j).2) = true)
          then 1 else 0 := by
    intro x
    let h : I → Fin 2 → CycRing p 2 := fun i t =>
      zeta ^ (t.val * ((x (H i.1).1).val * (x (H i.1).2).val + (p - 1)))
    have term : ∀ y : I → Fin 2, zeta ^ E (x, y) = ∏ i, h i (y i) :=
      fun y => (Finset.prod_pow_eq_pow_sum _ _ _).symm
    simp only [term]
    rw [sum_prod_apply h, Fintype.prod_prod_type]
    have edge : ∀ j : Fin m, ∏ d : Fin copies, ∑ t, h (j, d) t
        = if ¬(finTwoEquiv (x (H j).1) = true ∧ finTwoEquiv (x (H j).2) = true) then 1 else 0 := by
      intro j
      simp only [h, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, pow_zero, one_mul]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have cases : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
      have off : (1 + zeta ^ (0 + (p - 1))) ^ copies = 1 := by rwa [zero_add]
      have inside : (1 + zeta ^ (1 + (p - 1))) ^ copies = 0 := by
        rw [Nat.add_sub_cancel' hp.pos, zp, one_add_one_eq_two, two]
        exact zero_pow Nat.card_pos.ne'
      rcases cases (x (H j).1) with h1 | h1 <;> rcases cases (x (H j).2) with h2 | h2 <;>
        simp only [h1, h2, Fin.val_zero, Fin.val_one, mul_zero, mul_one, finTwoEquiv_zero,
          finTwoEquiv_one, Bool.false_eq_true, and_true, and_false,
          not_false_eq_true, not_true_eq_false, ite_true, ite_false]
      · exact off
      · exact off
      · exact off
      · exact inside
    simp only [edge]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
  rw [Fintype.sum_prod_type]
  simp only [factor]
  rw [sum_bool_assign (fun x : Fin n → Bool =>
    if ∀ j, ¬(x (H j).1 = true ∧ x (H j).2 = true) then (1 : CycRing p 2) else 0), Finset.sum_boole]
  unfold indepCount
  rfl

end GroupMatching
