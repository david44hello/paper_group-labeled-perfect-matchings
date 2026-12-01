/-
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

The factorized indicator of an ordered product in a semidirect product `P ⋊ A`, with `P` a finite
`p`-group and `A` finite abelian: over a ring `R` in which `p ^ e = 0` and which carries an
orthogonal system of characters of `A`, the indicator of "the ordered product of the chosen labels
is `g`" is a sum of products of one-variable factors, with at most `e * |P| - 1` forced positions.
-/
module

public import GroupMatching.Proofs.Augmentation
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open MonoidAlgebra

namespace GroupMatching

universe u v w

/-- Distributivity for an ordered (non-commutative) product of sums. -/
lemma prod_ofFn_sum {S : Type*} [Semiring S] {κ : Type*} [Fintype κ] :
    ∀ {m : ℕ} (f : Fin m → κ → S),
      (List.ofFn fun t => ∑ k, f t k).prod = ∑ τ : Fin m → κ, (List.ofFn fun t => f t (τ t)).prod := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun t => f t.succ), Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => κ) _ _ fun q => ?_
    simp [List.ofFn_succ, Fin.consEquiv]

/-- Central scalars can be collected out of an ordered product. -/
lemma prod_ofFn_smul {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] :
    ∀ {m : ℕ} (c : Fin m → R) (z : Fin m → S),
      (List.ofFn fun t => c t • z t).prod = (∏ t, c t) • (List.ofFn z).prod := by
  intro m
  induction m with
  | zero => intro c z; simp
  | succ m ih =>
    intro c z
    rw [List.ofFn_succ, List.prod_cons, ih (fun t => c t.succ) (fun t => z t.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, smul_mul_smul_comm]

section Labels

variable {P : Type u} {A : Type v} [Group P] [CommGroup A] (φ : A →* MulAut P)

/-- The ordered product of the labels at the chosen positions. -/
def wordProd {Γ : Type*} [Monoid Γ] {m : ℕ} (g : Fin m → Γ) (x : Fin m → Bool) : Γ :=
  (List.ofFn fun t => if x t then g t else 1).prod

/-- The `A`-part of the labels chosen before position `t`. -/
def prefixA {m : ℕ} (g : Fin m → P ⋊[φ] A) (x : Fin m → Bool) (t : Fin m) : A :=
  ∏ r, if r < t then (if x r then (g r).right else 1) else 1

lemma right_wordProd {m : ℕ} (g : Fin m → P ⋊[φ] A) (x : Fin m → Bool) :
    (wordProd g x).right = ∏ t, if x t then (g t).right else 1 := by
  unfold wordProd
  rw [show ((List.ofFn fun t => if x t then g t else 1).prod).right
      = SemidirectProduct.rightHom ((List.ofFn fun t => if x t then g t else 1).prod) from rfl,
    map_list_prod, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : x t <;> simp [h]

lemma left_wordProd : ∀ {m : ℕ} (g : Fin m → P ⋊[φ] A) (x : Fin m → Bool),
    (wordProd g x).left
      = (List.ofFn fun t => φ (prefixA φ g x t) (if x t then (g t).left else 1)).prod := by
  intro m
  induction m with
  | zero => intro g x; simp [wordProd]
  | succ m ih =>
    intro g x
    have hw : wordProd g x = (if x 0 then g 0 else 1)
        * wordProd (fun t => g t.succ) (fun t => x t.succ) := by
      simp [wordProd, List.ofFn_succ]
    set a0 : A := if x 0 then (g 0).right else 1 with ha0
    have h0 : prefixA φ g x 0 = 1 := by
      unfold prefixA
      exact Finset.prod_eq_one fun r _ => ite_eq_right (Fin.not_lt_zero r)
    have hs : ∀ t : Fin m, prefixA φ g x t.succ
        = a0 * prefixA φ (fun t => g t.succ) (fun t => x t.succ) t := by
      intro t
      unfold prefixA
      rw [Fin.prod_univ_succ, ite_eq_left (Fin.succ_pos t)]
      congr 1
      exact Finset.prod_congr rfl fun r _ => by simp only [Fin.succ_lt_succ_iff]
    have hl : (if x 0 then g 0 else 1 : P ⋊[φ] A).left = if x 0 then (g 0).left else 1 := by
      split <;> rfl
    have hr : (if x 0 then g 0 else 1 : P ⋊[φ] A).right = a0 := by
      rw [ha0]; split <;> rfl
    rw [hw, SemidirectProduct.mul_left, hl, hr, ih, List.ofFn_succ, List.prod_cons, h0, map_one,
      MulAut.one_apply, map_list_prod, List.map_ofFn]
    congr 2
    refine congrArg List.ofFn (funext fun t => ?_)
    simp only [Function.comp_apply, hs t, map_mul, MulAut.mul_apply]

end Labels

section Indicator

variable {P : Type u} {A : Type v} [Group P] [CommGroup A] (φ : A →* MulAut P)
variable {R : Type w} [CommRing R] [Fintype A] [DecidableEq A] [Fintype (A →* Rˣ)]

/-- The `χ`-component of `u - 1` under the conjugation action of `A` on the group algebra of `P`. -/
noncomputable def charPart (inv : R) (χ : A →* Rˣ) (u : P) : MonoidAlgebra R P :=
  inv • ∑ a : A, (((χ a)⁻¹ : Rˣ) : R) • (MonoidAlgebra.of R P (φ a u) - 1)

omit [DecidableEq A] [Fintype (A →* Rˣ)] in
lemma aug_charPart (inv : R) (χ : A →* Rˣ) (u : P) : aug R P (charPart φ inv χ u) = 0 := by
  unfold charPart
  rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  intro a _
  rw [map_smul, map_sub, of_apply, aug_single, map_one, sub_self, smul_zero]

/-- The orthogonality needed of the characters of `A` with values in `R`. -/
structure CharSystem (A : Type v) [CommGroup A] [Fintype A] [DecidableEq A] (R : Type w) [CommRing R]
    [Fintype (A →* Rˣ)] where
  /-- the inverse of `|A|` -/
  inv : R
  inv_mul : inv * (Fintype.card A : R) = 1
  orth : ∀ a : A, ∑ χ : A →* Rˣ, (χ a : R) = if a = 1 then (Fintype.card A : R) else 0

variable (cs : CharSystem A R)

lemma CharSystem.indicator (a b : A) :
    cs.inv * ∑ χ : A →* Rˣ, (((χ b)⁻¹ : Rˣ) : R) * (χ a : R) = if a = b then 1 else 0 := by
  have e : ∀ χ : A →* Rˣ, (((χ b)⁻¹ : Rˣ) : R) * (χ a : R) = (χ (b⁻¹ * a) : R) := by
    intro χ; rw [map_mul, map_inv, Units.val_mul]
  simp only [e, cs.orth, inv_mul_eq_one, eq_comm (a := b)]
  split
  · exact cs.inv_mul
  · exact mul_zero _

/-- The characters recover the conjugate: `Σ_χ χ(b) (u - 1)_χ = b·u - 1`. -/
lemma sum_charPart (b : A) (u : P) :
    ∑ χ : A →* Rˣ, (χ b : R) • charPart φ cs.inv χ u = MonoidAlgebra.of R P (φ b u) - 1 := by
  unfold charPart
  have e : ∀ χ : A →* Rˣ, (χ b : R) • cs.inv • ∑ a : A, (((χ a)⁻¹ : Rˣ) : R)
        • (MonoidAlgebra.of R P (φ a u) - 1)
      = ∑ a : A, (cs.inv * ((((χ a)⁻¹ : Rˣ) : R) * (χ b : R)))
        • (MonoidAlgebra.of R P (φ a u) - 1) := by
    intro χ
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, cs.indicator, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {m : ℕ} (g : Fin m → P ⋊[φ] A) (target : P ⋊[φ] A)

/-- The ordered product of the components chosen by `τ`. -/
noncomputable def compProd (τ : Fin m → Option (A →* Rˣ)) : MonoidAlgebra R P :=
  (List.ofFn fun t => (τ t).elim 1 fun χ => charPart φ cs.inv χ (g t).left).prod

/-- The character attached to position `r` by the term `(χ₀, τ)`. -/
def termChar (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (r : Fin m) : A →* Rˣ :=
  χ₀ * ∏ t, if r < t then (τ t).getD 1 else 1

/-- The coefficient of the term `(χ₀, τ)`. -/
noncomputable def termCoeff (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) : R :=
  cs.inv * (((χ₀ target.right)⁻¹ : Rˣ) : R) * (compProd φ cs g τ).coeff target.left

/-- The one-variable factor of position `r`: forced positions vanish when not chosen. -/
def termFactor (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (r : Fin m) (b : Bool) : R :=
  if b then (termChar χ₀ τ r (g r).right : R) else if (τ r).isSome then 0 else 1

omit [Fintype A] [DecidableEq A] [Fintype (A →* Rˣ)] in
lemma isUnit_termFactor_true (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (r : Fin m) :
    IsUnit (termFactor φ g χ₀ τ r true) := by
  simp [termFactor]

/-- The expansion of the group-algebra element of the `P`-part. -/
lemma of_left_wordProd (x : Fin m → Bool) :
    MonoidAlgebra.of R P (wordProd g x).left
      = ∑ τ : Fin m → Option (A →* Rˣ),
          (∏ t, (τ t).elim 1 fun χ => if x t then (χ (prefixA φ g x t) : R) else 0)
            • compProd φ cs g τ := by
  have factor : ∀ t, MonoidAlgebra.of R P (φ (prefixA φ g x t) (if x t then (g t).left else 1))
      = ∑ o : Option (A →* Rˣ),
          (o.elim 1 fun χ => if x t then (χ (prefixA φ g x t) : R) else 0)
            • (o.elim 1 fun χ => charPart φ cs.inv χ (g t).left) := by
    intro t
    rw [Fintype.sum_option]
    cases h : x t
    · simp [one_def]
    · simp only [ite_true, Option.elim_none, Option.elim_some, one_smul]
      rw [sum_charPart φ cs]
      abel
  rw [left_wordProd, map_list_prod, List.map_ofFn]
  rw [show (⇑(MonoidAlgebra.of R P) ∘ fun t => φ (prefixA φ g x t) (if x t then (g t).left else 1))
      = fun t => ∑ o : Option (A →* Rˣ),
          (o.elim 1 fun χ => if x t then (χ (prefixA φ g x t) : R) else 0)
            • (o.elim 1 fun χ => charPart φ cs.inv χ (g t).left) from funext factor]
  rw [prod_ofFn_sum]
  exact Finset.sum_congr rfl fun τ _ => prod_ofFn_smul _ _

omit [Fintype A] [DecidableEq A] [Fintype (A →* Rˣ)] in
/-- The scalar of a term is the product of its one-variable factors. -/
lemma scalar_eq_prod_termFactor (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (x : Fin m → Bool) :
    (χ₀ (wordProd g x).right : R)
        * (∏ t, (τ t).elim 1 fun χ => if x t then (χ (prefixA φ g x t) : R) else 0)
      = ∏ r, termFactor φ g χ₀ τ r (x r) := by
  set a : Fin m → A := fun r => if x r then (g r).right else 1 with ha
  set ind : Fin m → R := fun r => if (τ r).isSome then (if x r then 1 else 0) else 1 with hind
  have h1 : ∀ t, ((τ t).elim 1 fun χ => if x t then (χ (prefixA φ g x t) : R) else 0)
      = ind t * ∏ r, (if r < t then (((τ t).getD 1) (a r) : R) else 1) := by
    intro t
    have hp : ∀ χ : A →* Rˣ, (χ (prefixA φ g x t) : R)
        = ∏ r, (if r < t then (χ (a r) : R) else 1) := by
      intro χ
      unfold prefixA
      rw [map_prod, Units.coe_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases h : r < t <;> simp [h, ha]
    cases hτ : τ t with
    | none => simp [hind, hτ]
    | some χ =>
      simp only [hind, hτ, Option.elim_some, Option.isSome_some, ite_true, Option.getD_some]
      cases x t <;> simp [hp]
  have h2 : (χ₀ (wordProd g x).right : R) = ∏ r, (χ₀ (a r) : R) := by
    rw [right_wordProd, map_prod, Units.coe_prod]
  have h3 : ∀ r, termFactor φ g χ₀ τ r (x r)
      = (χ₀ (a r) : R) * ind r * ∏ t, (if r < t then (((τ t).getD 1) (a r) : R) else 1) := by
    intro r
    cases h : x r
    · have e1 : a r = 1 := by simp [ha, h]
      have e2 : ∀ t : Fin m, (if r < t then (((τ t).getD 1) (a r) : R) else 1) = 1 := by
        intro t; simp [e1]
      simp only [e2, Finset.prod_const_one, mul_one]
      simp [termFactor, hind, h, e1]
    · have e1 : a r = (g r).right := by simp [ha, h]
      have e2 : ind r = 1 := by simp [hind, h]
      rw [e2, mul_one, e1]
      simp only [termFactor, ite_true, termChar, MonoidHom.mul_apply, Units.val_mul,
        MonoidHom.finsetProd_apply, Units.coe_prod]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      by_cases hrt : r < t <;> simp [hrt]
  simp only [h1, h2, h3, Finset.prod_mul_distrib]
  rw [Finset.prod_comm, mul_assoc]

/-- **The factorized indicator.** -/
theorem indicator_eq_sum [DecidableEq P] (x : Fin m → Bool) :
    (if wordProd g x = target then (1 : R) else 0)
      = ∑ χ₀ : A →* Rˣ, ∑ τ : Fin m → Option (A →* Rˣ),
          termCoeff φ cs g target χ₀ τ * ∏ r, termFactor φ g χ₀ τ r (x r) := by
  have hsplit : (if wordProd g x = target then (1 : R) else 0)
      = (if (wordProd g x).right = target.right then (1 : R) else 0)
        * (MonoidAlgebra.of R P (wordProd g x).left).coeff target.left := by
    have hc : (MonoidAlgebra.of R P (wordProd g x).left).coeff target.left
        = if (wordProd g x).left = target.left then (1 : R) else 0 := by
      rw [of_apply, coeff_single, Finsupp.single_apply]
    rw [hc]
    by_cases hr : (wordProd g x).right = target.right
    · by_cases hl : (wordProd g x).left = target.left
      · rw [ite_eq_left (SemidirectProduct.ext hl hr), ite_eq_left hr, ite_eq_left hl, mul_one]
      · rw [ite_eq_right (fun h => hl (congrArg SemidirectProduct.left h)), ite_eq_right hl, mul_zero]
    · rw [ite_eq_right (fun h => hr (congrArg SemidirectProduct.right h)), ite_eq_right hr, zero_mul]
  rw [hsplit, ← cs.indicator, of_left_wordProd φ cs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ₀ _ => ?_
  rw [coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← scalar_eq_prod_termFactor φ g χ₀ τ x, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  unfold termCoeff
  ring

/-- If products of `N` augmentation-zero elements vanish, terms with `N` or more forced positions
have coefficient zero. -/
theorem termCoeff_eq_zero_of_vanish (N : ℕ)
    (vanish : ∀ l : List (MonoidAlgebra R P), (∀ y ∈ l, aug R P y = 0) → N ≤ l.length → l.prod = 0)
    (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ))
    (hτ : N ≤ (Finset.univ.filter fun t => (τ t).isSome).card) :
    termCoeff φ cs g target χ₀ τ = 0 := by
  have hz : compProd φ cs g τ = 0 := by
    set l : List (MonoidAlgebra R P) := (List.finRange m).filterMap fun t =>
      (τ t).map fun χ => charPart φ cs.inv χ (g t).left with hl
    have h1 : compProd φ cs g τ = l.prod := by
      unfold compProd
      rw [hl, List.ofFn_eq_map]
      generalize List.finRange m = L
      induction L with
      | nil => simp
      | cons t L ih =>
        cases h : τ t <;> simp [h, ih]
    have h2 : l.length = (Finset.univ.filter fun t => (τ t).isSome).card := by
      have hlen : ∀ L : List (Fin m), (L.filterMap fun t =>
          (τ t).map fun χ => charPart φ cs.inv χ (g t).left).length
          = (L.filter fun t => (τ t).isSome).length := by
        intro L
        induction L with
        | nil => simp
        | cons t L ih => cases h : τ t <;> simp [h, ih]
      rw [hl, hlen, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
        List.toFinset_filter, List.toFinset_finRange]
    rw [h1]
    refine vanish l (fun y hy => ?_) (h2 ▸ hτ)
    rw [hl, List.mem_filterMap] at hy
    obtain ⟨t, -, ht⟩ := hy
    obtain ⟨χ, -, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact aug_charPart φ cs.inv χ _
  unfold termCoeff
  rw [hz]
  simp

/-- Terms with `e * |P|` or more forced positions have coefficient zero. -/
theorem termCoeff_eq_zero [Finite P] {p e : ℕ} (hp : p.Prime) (he : (p : R) ^ e = 0)
    (hP : IsPGroup p P) (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ))
    (hτ : e * Nat.card P ≤ (Finset.univ.filter fun t => (τ t).isSome).card) :
    termCoeff φ cs g target χ₀ τ = 0 :=
  termCoeff_eq_zero_of_vanish φ cs g target _ (fun l hl hlen => prod_eq_zero_of_aug hp he P hP l hl hlen)
    χ₀ τ hτ

end Indicator

end GroupMatching
