/-
The formula of Theorem 1.2(b): on disjoint even cycles the indicator of an ordered product in
`P ⋊ Q` is a short sum of pinned `F_2`-quadratic signs.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Gadgets
public import GroupMatching.Proofs.NormalForm
public import GroupMatching.Proofs.Indicator
public import GroupMatching.Proofs.PrimePower
public import GroupMatching.Proofs.Algorithm
public import GroupMatching.Proofs.Classes
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement
open MonoidAlgebra

/-! ### Ordered products in a semidirect product with a non-abelian second factor -/

section Semidirect

variable {P A : Type*} [Group P] [Group A] (φ : A →* MulAut P)

/-- The `A`-part of the labels chosen before position `t`, in order. -/
def prefixProd {m : ℕ} (g : Fin m → P ⋊[φ] A) (x : Fin m → Bool) (t : Fin m) : A :=
  (List.ofFn fun s => if s < t then (if x s then (g s).right else 1) else 1).prod

lemma right_wordProd_ofFn {m : ℕ} (g : Fin m → P ⋊[φ] A) (x : Fin m → Bool) :
    (wordProd g x).right = (List.ofFn fun t => if x t then (g t).right else 1).prod := by
  unfold wordProd
  rw [show ((List.ofFn fun t => if x t then g t else 1).prod).right
      = SemidirectProduct.rightHom ((List.ofFn fun t => if x t then g t else 1).prod) from rfl,
    map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
  by_cases h : x t <;> simp [h]

lemma left_wordProd_ofFn : ∀ {m : ℕ} (g : Fin m → P ⋊[φ] A) (x : Fin m → Bool),
    (wordProd g x).left
      = (List.ofFn fun t => φ (prefixProd φ g x t) (if x t then (g t).left else 1)).prod := by
  intro m
  induction m with
  | zero => intro g x; simp [wordProd]
  | succ m ih =>
    intro g x
    have hw : wordProd g x = (if x 0 then g 0 else 1)
        * wordProd (fun t => g t.succ) (fun t => x t.succ) := by
      simp [wordProd, List.ofFn_succ]
    set a0 : A := if x 0 then (g 0).right else 1 with ha0
    have h0 : prefixProd φ g x 0 = 1 := by
      unfold prefixProd
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hy
      exact ite_eq_right (Fin.not_lt_zero s)
    have hs : ∀ t : Fin m, prefixProd φ g x t.succ
        = a0 * prefixProd φ (fun t => g t.succ) (fun t => x t.succ) t := by
      intro t
      unfold prefixProd
      rw [List.ofFn_succ, List.prod_cons, ite_eq_left (Fin.succ_pos t)]
      refine congrArg (a0 * ·) (congrArg List.prod (congrArg List.ofFn (funext fun s => ?_)))
      simp only [Fin.succ_lt_succ_iff]
    have hl : (if x 0 then g 0 else 1 : P ⋊[φ] A).left = if x 0 then (g 0).left else 1 := by
      split <;> rfl
    have hr : (if x 0 then g 0 else 1 : P ⋊[φ] A).right = a0 := by
      rw [ha0]
      split <;> rfl
    rw [hw, SemidirectProduct.mul_left, hl, hr, ih, List.ofFn_succ, List.prod_cons, h0, map_one,
      MulAut.one_apply, map_list_prod, List.map_ofFn]
    congr 2
    refine congrArg List.ofFn (funext fun t => ?_)
    simp only [Function.comp_apply, hs t, map_mul, MulAut.mul_apply]

end Semidirect

/-! ### The bits of the matchings of disjoint cycles -/

lemma mem_matching_bit {k : ℕ} (len : Fin k → ℕ) (y : Fin k → Bool) (e : Cycles.Index len) :
    e ∈ Cycles.matching len y ↔
      (if e.2.val % 2 = 0 then 1 else 0) + (if y e.1 then 1 else 0 : ZMod 2) = 1 := by
  simp only [Cycles.matching, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one e.2.val with h | h <;> cases y e.1 <;> simp [h]

lemma mem_matching_pin {k : ℕ} (len : Fin k → ℕ) (y : Fin k → Bool) (e : Cycles.Index len) :
    e ∈ Cycles.matching len y ↔ y e.1 = decide (e.2.val % 2 = 1) := by
  simp only [Cycles.matching, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one e.2.val with h | h <;> cases y e.1 <;> simp [h]

/-! ### Products in coordinates -/

namespace NormalForm

variable {Q : Type} [Group Q] (N : NormalForm Q) {m : ℕ}
variable (α : Fin m → N.W) (a : Fin m → Fin N.rank → ZMod 2)

/-- The central coordinate of the product of the factors selected by the bits `c`. -/
def centralPart (c : Fin m → ZMod 2) : N.W :=
  ∑ s, c s • α s
    + ∑ s1, ∑ s2, if s1 < s2 then N.cocycle (c s1 • a s1) (c s2 • a s2) else 0

def monomialPart (c : Fin m → ZMod 2) : Fin N.rank → ZMod 2 := ∑ s, c s • a s

lemma prod_selected (q : Fin m → Q)
    (hq : ∀ s, q s = N.zeta (Multiplicative.ofAdd (α s)) * N.sigma (a s))
    (c : Fin m → ZMod 2) :
    (List.ofFn fun s => if c s = 1 then q s else 1).prod
      = N.zeta (Multiplicative.ofAdd (N.centralPart α a c)) * N.sigma (N.monomialPart a c) := by
  have factor : ∀ s, (if c s = 1 then q s else 1)
      = N.zeta (Multiplicative.ofAdd (c s • α s)) * N.sigma (c s • a s) := by
    intro s
    rcases f2_cases (c s) with h | h
    · rw [h, ite_eq_right zero_ne_one, zero_smul, zero_smul, N.sigma_zero, mul_one, ofAdd_zero, map_one]
    · rw [h, ite_eq_left rfl, one_smul, one_smul]
      exact hq s
  rw [List.ofFn_eq_map]
  simp only [factor]
  exact cocycle_prod N.zeta N.central N.sigma N.sigma_zero N.cocycle N.sigma_mul m
    (fun s => c s • α s) (fun s => c s • a s)

lemma eval_parts (χ : N.Char) (c : Fin m → ZMod 2) :
    N.eval χ (N.centralPart α a c) (N.monomialPart a c)
      = ∑ s, c s * N.eval χ (α s) (a s)
        + ∑ s1, ∑ s2, (c s1 * c s2)
            * (if s1 < s2 then χ.1 (N.cocycle (a s1) (a s2)) else 0) := by
  have central : χ.1 (N.centralPart α a c) = ∑ s, c s * χ.1 (α s)
      + ∑ s1, ∑ s2, (c s1 * c s2) * (if s1 < s2 then χ.1 (N.cocycle (a s1) (a s2)) else 0) := by
    unfold centralPart
    rw [map_add, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    split_ifs with h
    · have e : N.cocycle (c s1 • a s1) (c s2 • a s2) = (c s1 * c s2) • N.cocycle (a s1) (a s2) := by
        rcases f2_cases (c s1) with h1 | h1 <;> rcases f2_cases (c s2) with h2 | h2 <;>
          simp [h1, h2]
      rw [e, map_smul, smul_eq_mul]
    · rw [map_zero, mul_zero]
  have linear : ∑ β, χ.2 β * N.monomialPart a c β = ∑ s, c s * ∑ β, χ.2 β * a s β := by
    simp only [monomialPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun β _ => by ring
  have split : ∑ s, c s * (χ.1 (α s) + ∑ β, χ.2 β * a s β)
      = ∑ s, c s * χ.1 (α s) + ∑ s, c s * ∑ β, χ.2 β * a s β := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => mul_add _ _ _
  unfold eval
  rw [central, linear, split]
  ring

lemma isQuad2_eval {k : ℕ} (χ : N.Char) (c : Fin m → (Fin k → ZMod 2) → ZMod 2)
    (hc : ∀ s, IsAffine2 (c s)) :
    IsQuad2 fun Y => N.eval χ (N.centralPart α a fun s => c s Y)
      (N.monomialPart a fun s => c s Y) := by
  simp only [eval_parts]
  refine IsQuad2.add ?_ ?_
  · refine isQuad2_sum _ _ fun s _ => ?_
    have h := (hc s).isQuad2.const_mul (N.eval χ (α s) (a s))
    simp only [mul_comm (N.eval χ (α s) (a s))] at h
    exact h
  · refine isQuad2_sum _ _ fun s1 _ => isQuad2_sum _ _ fun s2 _ => ?_
    have h := ((hc s1).mul (hc s2)).const_mul
      (if s1 < s2 then χ.1 (N.cocycle (a s1) (a s2)) else 0)
    simp only [mul_comm (if s1 < s2 then χ.1 (N.cocycle (a s1) (a s2)) else 0)] at h
    exact h

lemma two_zero (w : N.W) : w + w = 0 := by
  rw [← two_smul (ZMod 2) w, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- Equality of two elements given in coordinates. -/
lemma eq_iff (φ φ' : N.W) (b b' : Fin N.rank → ZMod 2) :
    N.zeta (Multiplicative.ofAdd φ) * N.sigma b = N.zeta (Multiplicative.ofAdd φ') * N.sigma b'
      ↔ φ + φ' = 0 ∧ b + b' = 0 := by
  rw [N.unique]
  have central : φ + φ' = 0 ↔ φ = φ' := by
    constructor
    · intro h
      exact add_right_cancel (h.trans (N.two_zero φ').symm)
    · rintro rfl
      exact N.two_zero φ
  have monomial : b + b' = 0 ↔ b = b' := by
    have self : ∀ v : Fin N.rank → ZMod 2, v + v = 0 := fun v => funext fun _ => f2_add_self _
    constructor
    · intro h
      exact add_right_cancel (h.trans (self b').symm)
    · rintro rfl
      exact self b
  rw [central, monomial]

lemma card_char_ne_zero (p : ℕ) [Fact p.Prime] (hodd : Odd p) :
    (Fintype.card N.Char : ZMod p) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Module.Dual (ZMod 2) N.W) :=
    Finite.of_injective (fun f => (f : N.W → ZMod 2)) DFunLike.coe_injective
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h')
    rw [this] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  have size : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V],
      ∃ d, Nat.card V = 2 ^ d := by
    intro V _ _ _
    exact ⟨Module.finrank (ZMod 2) V, by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]⟩
  obtain ⟨d, hd⟩ := size (Module.Dual (ZMod 2) N.W)
  obtain ⟨d', hd'⟩ := size (Fin N.rank → ZMod 2)
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, hd, hd', ← pow_add, Nat.cast_pow]
  exact pow_ne_zero _ (by exact_mod_cast two)

end NormalForm

/-! ### Theorem 1.2(b): the formula -/

/-- The number of choice functions with at most `ν` chosen positions. -/
lemma card_small_support {m ν : ℕ} {X : Type} [Fintype X] [DecidableEq X] :
    Fintype.card {τ : Fin m → Option X //
        (Finset.univ.filter fun t => (τ t).isSome).card ≤ ν}
      ≤ (Fintype.card X + 1) ^ ν * (m + 1) ^ ν := by
  let supp : (Fin m → Option X) → Finset (Fin m) := fun τ =>
    Finset.univ.filter fun t => (τ t).isSome
  let encode : {τ : Fin m → Option X // (supp τ).card ≤ ν} → Fin ν → Option (Fin m × X) :=
    fun τ i => ((supp τ.1).toList[i.val]?).bind fun t => (τ.1 t).map fun χ => (t, χ)
  have decode : ∀ τ (t : Fin m) (χ : X), τ.1 t = some χ ↔ ∃ i, encode τ i = some (t, χ) := by
    intro τ t χ
    constructor
    · intro h
      have ht : t ∈ (supp τ.1).toList := by simp [supp, h]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ht
      have hiν : i < ν := lt_of_lt_of_le (by simpa using hi) τ.2
      refine ⟨⟨i, hiν⟩, ?_⟩
      simp [encode, List.getElem?_eq_getElem hi, hget, h]
    · rintro ⟨i, hi⟩
      obtain ⟨t', -, h⟩ := Option.bind_eq_some_iff.mp hi
      obtain ⟨χ', hχ, heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hχ
  have inj : Function.Injective encode := by
    intro a b hab
    refine Subtype.ext (funext fun t => Option.ext fun χ => ?_)
    rw [decode, decode, hab]
  refine (Fintype.card_le_of_injective encode inj).trans ?_
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← mul_pow]
  refine Nat.pow_le_pow_left ?_ ν
  rw [add_mul, mul_add, mul_add, mul_one, one_mul, one_mul, mul_comm m]
  omega

open Classical in
theorem thm_1_2_b_formula_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (P Q : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hcl : commutator Q ≤ Subgroup.center Q) (hz : Nat.card (Subgroup.center Q) = 2)
    (hcompl : Subgroup.IsComplement' P Q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (ν C : ℕ),
      ν + 1 ≤ Nat.card P ∧
      (∀ n : ℕ, augIdeal (ZMod p) P ^ (n + 1) = ⊥ → ν ≤ n) ∧
      ∀ (k : ℕ) (len : Fin k → ℕ) [LinearOrder (Cycles.Index len)] (w : Cycles.Index len → Γ)
        (g : Γ),
        ∃ (T : Type) (_ : Fintype T) (c : T → F) (pinned : T → Finset (Fin k × Bool))
          (q : T → Quad2 k),
          Fintype.card T ≤ C * (Fintype.card (Cycles.Index len) + 1) ^ ν ∧
          (∀ τ, (pinned τ).card ≤ ν) ∧
          ∀ y : Fin k → Bool,
            (if ordProd w (Cycles.matching len y) = g then (1 : F) else 0) =
              ∑ τ, c τ * (if ∀ ib ∈ pinned τ, y ib.1 = ib.2 then 1 else 0) *
                (-1) ^ ((q τ).eval fun i => if y i then 1 else 0).val := by
  have : Fact p.Prime := ⟨hp⟩
  -- coordinates on `Q`
  have squares : ∀ x : Q, x ^ 2 ∈ Subgroup.center Q :=
    fun x => sec_4_squares_central_proved Q hQ hcl hz x
  have commutators : ∀ x y : Q, ⁅x, y⁆ ∈ Subgroup.center Q := fun x y =>
    hcl (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have exponent : ∀ x ∈ Subgroup.center Q, x ^ 2 = 1 := by
    intro x hx
    have h := pow_card_eq_one' (x := (⟨x, hx⟩ : Subgroup.center Q))
    rw [hz] at h
    exact congrArg Subtype.val h
  obtain ⟨N⟩ := exists_normalForm Q (Subgroup.center Q) le_rfl exponent squares commutators
  -- the nilpotency index of the augmentation ideal
  have vanishes : augIdeal (ZMod p) P ^ Nat.card P = ⊥ := by
    have h := sec_2_augmentation_nilpotent_proved p 1 hp (ZMod p) P hP
      (by rw [pow_one, ZMod.natCast_self])
    rwa [one_mul] at h
  have hex : ∃ j, augIdeal (ZMod p) P ^ j = ⊥ := ⟨_, vanishes⟩
  set n0 := Nat.find hex with hn0
  have n0spec : augIdeal (ZMod p) P ^ n0 = ⊥ := Nat.find_spec hex
  have n0pos : n0 ≠ 0 := by
    intro h0
    rw [h0, Submodule.pow_zero] at n0spec
    have h1 : (1 : MonoidAlgebra (ZMod p) P) ∈ (⊥ : Ideal (MonoidAlgebra (ZMod p) P)) := by
      rw [← n0spec]
      exact Submodule.one_le.mp le_rfl
    exact one_ne_zero ((Submodule.mem_bot _).mp h1)
  have n0le : n0 ≤ Nat.card P := Nat.find_min' hex vanishes
  set ν := n0 - 1 with hν
  refine ⟨ZMod p, inferInstance, inferInstance, inferInstance, ν,
    Fintype.card N.Char * (Fintype.card N.Char + 1) ^ ν, by omega, fun n h => ?_,
    fun k len _ w g => ?_⟩
  · have : n0 ≤ n + 1 := Nat.find_min' hex h
    omega
  have vanish : ∀ l : List (MonoidAlgebra (ZMod p) P), (∀ y ∈ l, aug (ZMod p) P y = 0) →
      n0 ≤ l.length → l.prod = 0 := by
    intro l hl hlen
    have := augIdeal_twoSided (ZMod p) P
    have split : l = l.take n0 ++ l.drop n0 := (List.take_append_drop _ _).symm
    have length : (l.take n0).length = n0 := by
      rw [List.length_take]
      omega
    have head : (l.take n0).prod = 0 := by
      have ne : l.take n0 ≠ [] := fun e => by
        rw [e] at length
        exact n0pos length.symm
      have mem := list_prod_mem_pow (augIdeal (ZMod p) P) (l.take n0)
        (fun y hy => hl y (List.mem_of_mem_take hy)) ne
      rwa [length, n0spec, Submodule.mem_bot] at mem
    rw [split, List.prod_append, head, zero_mul]
  -- the semidirect product
  set φ : Q →* MulAut P := MulAut.conjNormal.comp Q.subtype with hφ
  set f : P ⋊[φ] Q →* Γ := SemidirectProduct.lift P.subtype Q.subtype (fun q => by
    ext y
    simp [hφ, MulAut.conjNormal_apply]) with hf
  have hfbij : Function.Bijective f := by
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨⟨a, b⟩, hab⟩ := hcompl.surjective x
      exact ⟨⟨a, b⟩, by simpa [hf, SemidirectProduct.lift] using hab⟩
    have : Finite (P ⋊[φ] Q) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine (Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, ?_⟩
    rw [SemidirectProduct.card]
    exact hcompl.card_mul_card
  set iso : P ⋊[φ] Q ≃* Γ := MulEquiv.ofBijective f hfbij with hiso
  -- the edges in their order
  set m := Fintype.card (Cycles.Index len) with hm
  set num := monoEquivOfFin (Cycles.Index len) (rfl : Fintype.card (Cycles.Index len) = m)
    with hnum
  set g' : Fin m → P ⋊[φ] Q := fun t => iso.symm (w (num t)) with hg'
  set target := iso.symm g with htarget
  choose α a hcoord using fun s => N.surj (g' s).right
  obtain ⟨αt, at_, htcoord⟩ := N.surj target.right
  choose αq aq hqcoord using fun b : Q => N.surj b
  let : Fintype P := Fintype.ofFinite P
  let : Fintype Q := Fintype.ofFinite Q
  set X := N.Char with hX
  set card := (Fintype.card X : ZMod p) with hcard
  have card0 : card ≠ 0 := N.card_char_ne_zero p hodd
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h')
    rw [this] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  -- the components of the factors
  let comp : Fin m → X → MonoidAlgebra (ZMod p) P := fun t χ =>
    card⁻¹ • ∑ b : Q, (bitSign (N.eval χ (αq b) (aq b)) : ZMod p)
      • (MonoidAlgebra.of (ZMod p) P (φ b (g' t).left) - 1)
  have aug_comp : ∀ t χ, aug (ZMod p) P (comp t χ) = 0 := by
    intro t χ
    simp only [comp]
    rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro b _
    rw [map_smul, map_sub, of_apply, aug_single, map_one, sub_self, smul_zero]
  -- bits of the edges as functions of the cycle bits
  let bit : Fin m → (Fin k → ZMod 2) → ZMod 2 := fun s Y =>
    (if (num s).2.val % 2 = 0 then 1 else 0) + Y (num s).1
  let before : Fin m → Fin m → (Fin k → ZMod 2) → ZMod 2 := fun t s Y =>
    if s < t then bit s Y else 0
  have bit_affine : ∀ s, IsAffine2 (bit s) := fun s => isAffine2_bit _ _
  have before_affine : ∀ t s, IsAffine2 (before t s) := by
    intro t s
    by_cases h : s < t
    · have e : before t s = bit s := funext fun Y => ite_eq_left h
      rw [e]
      exact bit_affine s
    · exact ⟨0, 0, fun Y => by simp [before, h]⟩
  let rightExp : X → (Fin k → ZMod 2) → ZMod 2 := fun χ Y =>
    N.eval χ (N.centralPart α a (fun s => bit s Y) + αt)
      (N.monomialPart a (fun s => bit s Y) + at_)
  let prefixExp : Fin m → X → (Fin k → ZMod 2) → ZMod 2 := fun t χ Y =>
    N.eval χ (N.centralPart α a (fun s => before t s Y)) (N.monomialPart a (fun s => before t s Y))
  have right_quad : ∀ χ, IsQuad2 (rightExp χ) := by
    intro χ
    have h := (N.isQuad2_eval α a χ bit bit_affine).add (isQuad2_const (N.eval χ αt at_))
    have e : rightExp χ = fun Y => N.eval χ (N.centralPart α a fun s => bit s Y)
        (N.monomialPart a fun s => bit s Y) + N.eval χ αt at_ :=
      funext fun Y => N.eval_add χ _ _ _ _
    rw [e]
    exact h
  have prefix_quad : ∀ t χ, IsQuad2 (prefixExp t χ) := fun t χ =>
    N.isQuad2_eval α a χ (before t) (before_affine t)
  let supp : (Fin m → Option X) → Finset (Fin m) := fun τ =>
    Finset.univ.filter fun t => (τ t).isSome
  let total : X → (Fin m → Option X) → (Fin k → ZMod 2) → ZMod 2 := fun χ₀ τ Y =>
    rightExp χ₀ Y + ∑ t, (τ t).elim 0 fun χ => prefixExp t χ Y
  have total_quad : ∀ χ₀ τ, IsQuad2 (total χ₀ τ) := by
    intro χ₀ τ
    refine (right_quad χ₀).add (isQuad2_sum _ _ fun t _ => ?_)
    cases h : τ t with
    | none => exact isQuad2_const 0
    | some χ => exact prefix_quad t χ
  let coeffOf : X → (Fin m → Option X) → ZMod p := fun χ₀ τ =>
    card⁻¹ * (List.ofFn fun t => (τ t).elim 1 (comp t)).prod.coeff target.left
  have coeff_zero : ∀ χ₀ τ, n0 ≤ (supp τ).card → coeffOf χ₀ τ = 0 := by
    intro χ₀ τ hτ
    have zero : (List.ofFn fun t => (τ t).elim 1 (comp t)).prod = 0 := by
      set l : List (MonoidAlgebra (ZMod p) P) := (List.finRange m).filterMap fun t =>
        (τ t).map (comp t) with hl
      have h1 : (List.ofFn fun t => (τ t).elim 1 (comp t)).prod = l.prod := by
        rw [hl, List.ofFn_eq_map]
        generalize List.finRange m = L
        induction L with
        | nil => simp
        | cons t L ih => cases h : τ t <;> simp [h, ih]
      have h2 : l.length = (supp τ).card := by
        have hlen : ∀ L : List (Fin m), (L.filterMap fun t => (τ t).map (comp t)).length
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
      exact aug_comp t χ
    simp only [coeffOf, zero]
    simp
  choose q hq using fun τ : X × {τ : Fin m → Option X // (supp τ).card ≤ ν} =>
    total_quad τ.1 τ.2.1
  refine ⟨X × {τ : Fin m → Option X // (supp τ).card ≤ ν}, inferInstance,
    fun τ => coeffOf τ.1 τ.2.1,
    fun τ => (supp τ.2.1).image fun t => ((num t).1, decide ((num t).2.val % 2 = 1)),
    q, ?_, fun τ => Finset.card_image_le.trans τ.2.2, fun y => ?_⟩
  · rw [Fintype.card_prod, mul_assoc]
    exact Nat.mul_le_mul_left _ card_small_support
  set Y : Fin k → ZMod 2 := fun i => if y i then 1 else 0 with hY
  set x : Fin m → Bool := fun t => decide (num t ∈ Cycles.matching len y) with hx
  have xbit : ∀ s, x s = true ↔ bit s Y = 1 := by
    intro s
    simp only [hx, decide_eq_true_eq]
    exact mem_matching_bit len y (num s)
  have word : (ordProd w (Cycles.matching len y) = g) ↔ wordProd g' x = target := by
    have h1 : wordProd g' x = iso.symm (ordProd w (Cycles.matching len y)) := by
      rw [ordProd_eq_wordProd num w]
      unfold wordProd
      rw [map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
      simp only [Function.comp_apply, hg', hx]
      by_cases h : num t ∈ Cycles.matching len y <;> simp [h]
    rw [h1]
    exact iso.symm.injective.eq_iff.symm
  -- the right component
  have right : (wordProd g' x).right = N.zeta (Multiplicative.ofAdd
        (N.centralPart α a fun s => bit s Y)) * N.sigma (N.monomialPart a fun s => bit s Y) := by
    rw [right_wordProd_ofFn, ← N.prod_selected α a (fun s => (g' s).right) hcoord]
    refine congrArg List.prod (congrArg List.ofFn (funext fun s => ?_))
    exact if_congr (xbit s) rfl rfl
  have prefix_eq : ∀ t, prefixProd φ g' x t = N.zeta (Multiplicative.ofAdd
        (N.centralPart α a fun s => before t s Y))
          * N.sigma (N.monomialPart a fun s => before t s Y) := by
    intro t
    unfold prefixProd
    rw [← N.prod_selected α a (fun s => (g' s).right) hcoord]
    refine congrArg List.prod (congrArg List.ofFn (funext fun s => ?_))
    by_cases h : s < t
    · simp only [before, ite_eq_left h]
      exact if_congr (xbit s) rfl rfl
    · simp only [before, ite_eq_right h]
      rw [ite_eq_right zero_ne_one]
  have right_indicator : (if (wordProd g' x).right = target.right then (1 : ZMod p) else 0)
      = card⁻¹ * ∑ χ₀ : X, bitSign (rightExp χ₀ Y) := by
    have iff : (wordProd g' x).right = target.right ↔
        (N.centralPart α a fun s => bit s Y) + αt = 0
          ∧ (N.monomialPart a fun s => bit s Y) + at_ = 0 := by
      rw [right, htcoord]
      exact N.eq_iff _ _ _ _
    simp only [rightExp]
    rw [N.sum_bitSign_eval two]
    by_cases h : (wordProd g' x).right = target.right
    · rw [ite_eq_left h, ite_eq_left (iff.mp h)]
      exact (inv_mul_cancel₀ card0).symm
    · rw [ite_eq_right h, ite_eq_right (mt iff.mpr h), mul_zero]
  -- one factor of the left component
  have factor : ∀ t, MonoidAlgebra.of (ZMod p) P
        (φ (prefixProd φ g' x t) (if x t then (g' t).left else 1))
      = ∑ o : Option X, (o.elim 1 fun χ => if x t then (bitSign (prefixExp t χ Y) : ZMod p) else 0)
          • (o.elim 1 (comp t)) := by
    intro t
    rw [Fintype.sum_option]
    cases h : x t
    · simp [one_def]
    simp only [ite_true, Option.elim_none, Option.elim_some, one_smul]
    set b := prefixProd φ g' x t with hb
    have fourier : ∑ χ : X, (bitSign (prefixExp t χ Y) : ZMod p) • comp t χ
        = MonoidAlgebra.of (ZMod p) P (φ b (g' t).left) - 1 := by
      have swap : ∑ χ : X, (bitSign (prefixExp t χ Y) : ZMod p) • comp t χ
          = ∑ b' : Q, (card⁻¹ * ∑ χ : X, (bitSign (prefixExp t χ Y) : ZMod p)
              * bitSign (N.eval χ (αq b') (aq b')))
              • (MonoidAlgebra.of (ZMod p) P (φ b' (g' t).left) - 1) := by
        simp only [comp, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun χ _ => by
          congr 1
          ring
      have delta : ∀ b' : Q, (card⁻¹ * ∑ χ : X, (bitSign (prefixExp t χ Y) : ZMod p)
            * bitSign (N.eval χ (αq b') (aq b'))) = if b = b' then 1 else 0 := by
        intro b'
        have combine : ∀ χ : X, (bitSign (prefixExp t χ Y) : ZMod p)
              * bitSign (N.eval χ (αq b') (aq b'))
            = bitSign (N.eval χ ((N.centralPart α a fun s => before t s Y) + αq b')
                ((N.monomialPart a fun s => before t s Y) + aq b')) := by
          intro χ
          rw [N.eval_add, bitSign_add]
        have iff : b = b' ↔ (N.centralPart α a fun s => before t s Y) + αq b' = 0
            ∧ (N.monomialPart a fun s => before t s Y) + aq b' = 0 := by
          rw [hb, prefix_eq]
          conv_lhs => rw [hqcoord b']
          exact N.eq_iff _ _ _ _
        simp only [combine]
        rw [N.sum_bitSign_eval two]
        by_cases h' : b = b'
        · rw [ite_eq_left h', ite_eq_left (iff.mp h')]
          exact inv_mul_cancel₀ card0
        · rw [ite_eq_right h', ite_eq_right (mt iff.mpr h'), mul_zero]
      rw [swap]
      simp only [delta, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [fourier]
    abel
  have left : MonoidAlgebra.of (ZMod p) P (wordProd g' x).left
      = ∑ τ : Fin m → Option X,
          (∏ t, (τ t).elim 1 fun χ => if x t then (bitSign (prefixExp t χ Y) : ZMod p) else 0)
            • (List.ofFn fun t => (τ t).elim 1 (comp t)).prod := by
    rw [left_wordProd_ofFn, map_list_prod, List.map_ofFn]
    rw [show (⇑(MonoidAlgebra.of (ZMod p) P) ∘ fun t =>
          φ (prefixProd φ g' x t) (if x t then (g' t).left else 1))
        = fun t => ∑ o : Option X,
          (o.elim 1 fun χ => if x t then (bitSign (prefixExp t χ Y) : ZMod p) else 0)
            • (o.elim 1 (comp t)) from funext factor]
    rw [prod_ofFn_sum]
    exact Finset.sum_congr rfl fun τ _ => prod_ofFn_smul _ _
  have left_indicator : (if (wordProd g' x).left = target.left then (1 : ZMod p) else 0)
      = ∑ τ : Fin m → Option X,
          (∏ t, (τ t).elim 1 fun χ => if x t then (bitSign (prefixExp t χ Y) : ZMod p) else 0)
            * (List.ofFn fun t => (τ t).elim 1 (comp t)).prod.coeff target.left := by
    have hc : (MonoidAlgebra.of (ZMod p) P (wordProd g' x).left).coeff target.left
        = if (wordProd g' x).left = target.left then (1 : ZMod p) else 0 := by
      rw [of_apply, coeff_single, Finsupp.single_apply]
    rw [← hc, left, coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun τ _ => by rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have indicator : (if wordProd g' x = target then (1 : ZMod p) else 0)
      = (if (wordProd g' x).right = target.right then (1 : ZMod p) else 0)
        * (if (wordProd g' x).left = target.left then (1 : ZMod p) else 0) := by
    by_cases hr : (wordProd g' x).right = target.right
    · by_cases hl : (wordProd g' x).left = target.left
      · rw [ite_eq_left (SemidirectProduct.ext hl hr), ite_eq_left hr, ite_eq_left hl, mul_one]
      · rw [ite_eq_right (fun h => hl (congrArg SemidirectProduct.left h)), ite_eq_right hl, mul_zero]
    · rw [ite_eq_right (fun h => hr (congrArg SemidirectProduct.right h)), ite_eq_right hr, zero_mul]
  -- the sign and the pinned bits of one term
  have scalar : ∀ τ : Fin m → Option X,
      (∏ t, (τ t).elim 1 fun χ => if x t then (bitSign (prefixExp t χ Y) : ZMod p) else 0)
        = (if ∀ t ∈ supp τ, x t = true then 1 else 0)
          * bitSign (∑ t, (τ t).elim 0 fun χ => prefixExp t χ Y) := by
    intro τ
    have each : ∀ t, ((τ t).elim 1 fun χ => if x t then (bitSign (prefixExp t χ Y) : ZMod p) else 0)
        = (if t ∈ supp τ → x t = true then (1 : ZMod p) else 0)
          * bitSign ((τ t).elim 0 fun χ => prefixExp t χ Y) := by
      intro t
      cases h : τ t with
      | none => simp [supp, h, bitSign_zero]
      | some χ =>
        have mem : t ∈ supp τ := by simp [supp, h]
        cases hxt : x t <;> simp [mem]
    simp only [each, Finset.prod_mul_distrib, ← bitSign_sum]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
  have pins : ∀ τ : Fin m → Option X,
      (∀ ib ∈ (supp τ).image fun t => ((num t).1, decide ((num t).2.val % 2 = 1)), y ib.1 = ib.2)
        ↔ ∀ t ∈ supp τ, x t = true := by
    intro τ
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun t _ => ?_
    simp only [hx, decide_eq_true_eq]
    exact (mem_matching_pin len y (num t)).symm
  have expand : (if wordProd g' x = target then (1 : ZMod p) else 0)
      = ∑ χ₀ : X, ∑ τ : Fin m → Option X, coeffOf χ₀ τ
          * (if ∀ t ∈ supp τ, x t = true then 1 else 0) * bitSign (total χ₀ τ Y) := by
    rw [indicator, right_indicator, left_indicator, Finset.mul_sum _ _ card⁻¹, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [coeffOf, total]
    rw [scalar, bitSign_add]
    ring
  have restrict : ∀ χ₀ : X, ∑ τ : Fin m → Option X, coeffOf χ₀ τ
        * (if ∀ t ∈ supp τ, x t = true then 1 else 0) * bitSign (total χ₀ τ Y)
      = ∑ τ : {τ : Fin m → Option X // (supp τ).card ≤ ν}, coeffOf χ₀ τ.1
        * (if ∀ t ∈ supp τ.1, x t = true then 1 else 0) * bitSign (total χ₀ τ.1 Y) := by
    intro χ₀
    rw [← Finset.sum_subtype (Finset.univ.filter fun τ => (supp τ).card ≤ ν) (by simp)
      (fun τ => coeffOf χ₀ τ * (if ∀ t ∈ supp τ, x t = true then 1 else 0)
        * bitSign (total χ₀ τ Y)), Finset.sum_filter_of_ne]
    intro τ _ ne
    by_contra big
    refine ne ?_
    rw [coeff_zero χ₀ τ (by omega), zero_mul, zero_mul]
  rw [if_congr word rfl rfl, expand, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun χ₀ _ => ?_
  rw [restrict]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have sign : (bitSign (total χ₀ τ.1 Y) : ZMod p) = (-1) ^ ((q (χ₀, τ)).eval Y).val := by
    unfold bitSign
    rw [hq (χ₀, τ)]
  rw [sign]
  congr 2
  exact if_congr (pins τ.1).symm rfl rfl

end GroupMatching
