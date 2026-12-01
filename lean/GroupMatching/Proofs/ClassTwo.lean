/-
Normal forms of products in groups of class two, and the formula of Theorem 1.3(a).
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Gadgets
public import GroupMatching.Defs.Groups
public import GroupMatching.Proofs.Gauss
public import GroupMatching.Proofs.Classes
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-! ### Products with a central cocycle -/

section Cocycle

variable {Q : Type} [Group Q] {W V : Type} [AddCommGroup W] [AddCommGroup V]

lemma cocycle_prod (ζ : Multiplicative W →* Q) (central : ∀ w x, ζ w * x = x * ζ w)
    (σ : V → Q) (zero : σ 0 = 1) (B : V →+ V →+ W)
    (mul : ∀ a b, σ a * σ b = ζ (Multiplicative.ofAdd (B a b)) * σ (a + b))
    (t : ℕ) (w : Fin t → W) (v : Fin t → V) :
    ((List.finRange t).map fun s => ζ (Multiplicative.ofAdd (w s)) * σ (v s)).prod
      = ζ (Multiplicative.ofAdd (∑ s, w s + ∑ s1, ∑ s2, if s1 < s2 then B (v s1) (v s2) else 0))
        * σ (∑ s, v s) := by
  induction t with
  | zero => simp [zero]
  | succ t ih =>
    have tail : (((List.finRange t).map Fin.succ).map fun s =>
        ζ (Multiplicative.ofAdd (w s)) * σ (v s)).prod
        = ζ (Multiplicative.ofAdd (∑ s : Fin t, w s.succ
            + ∑ s1 : Fin t, ∑ s2 : Fin t, if s1 < s2 then B (v s1.succ) (v s2.succ) else 0))
          * σ (∑ s : Fin t, v s.succ) := by
      rw [List.map_map]
      exact ih (fun s => w s.succ) (fun s => v s.succ)
    have sums : ∑ s1 : Fin (t + 1), (∑ s2 : Fin (t + 1), if s1 < s2 then B (v s1) (v s2) else 0)
        = B (v 0) (∑ s : Fin t, v s.succ)
          + ∑ s1 : Fin t, ∑ s2 : Fin t, if s1 < s2 then B (v s1.succ) (v s2.succ) else 0 := by
      rw [Fin.sum_univ_succ, map_sum]
      congr 1
      · rw [Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
        exact Finset.sum_congr rfl fun j _ => ite_eq_left (Fin.succ_pos j)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ, ite_eq_right (Fin.not_lt_zero _), zero_add]
        exact Finset.sum_congr rfl fun j _ => by simp only [Fin.succ_lt_succ_iff]
    rw [List.finRange_succ, List.map_cons, List.prod_cons, tail, sums, Fin.sum_univ_succ w,
      Fin.sum_univ_succ v]
    set a := w 0
    set b := ∑ s : Fin t, w s.succ
    set c := ∑ s1 : Fin t, ∑ s2 : Fin t, if s1 < s2 then B (v s1.succ) (v s2.succ) else 0
    set rest := ∑ s : Fin t, v s.succ
    have move : ζ (Multiplicative.ofAdd a) * σ (v 0) * (ζ (Multiplicative.ofAdd (b + c)) * σ rest)
        = ζ (Multiplicative.ofAdd a) * ζ (Multiplicative.ofAdd (b + c)) * (σ (v 0) * σ rest) := by
      simp only [mul_assoc]
      rw [← mul_assoc (σ (v 0)), ← central, mul_assoc]
    rw [move, mul, ← mul_assoc, ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add]
    congr 3
    abel

end Cocycle

/-! ### Ordered monomials in generators that commute up to central elements -/

section Monomial

variable {Q : Type} [Group Q] {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The ordered monomial `g_1^(e_1) ... g_r^(e_r)`. -/
def monomialOf {r : ℕ} (g : Fin r → Q) (e : Fin r → ZMod 2) : Q :=
  ((List.finRange r).map fun α => g α ^ (e α).val).prod

lemma monomialOf_succ {r : ℕ} (g : Fin (r + 1) → Q) (e : Fin (r + 1) → ZMod 2) :
    monomialOf g e = g 0 ^ (e 0).val * monomialOf (fun α => g α.succ) (fun α => e α.succ) := by
  unfold monomialOf
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- The exponent of the central element in a product of two monomials. -/
def cocycleOf {r : ℕ} (κ : Fin r → W) (μ : Fin r → Fin r → W) (a b : Fin r → ZMod 2) : W :=
  (∑ α, ∑ β, if α < β then (a β * b α) • μ β α else 0) + ∑ α, (a α * b α) • κ α

lemma cocycleOf_succ {r : ℕ} (κ : Fin (r + 1) → W) (μ : Fin (r + 1) → Fin (r + 1) → W)
    (a b : Fin (r + 1) → ZMod 2) :
    cocycleOf κ μ a b = (∑ β : Fin r, (a β.succ * b 0) • μ β.succ 0) + (a 0 * b 0) • κ 0
      + cocycleOf (fun α => κ α.succ) (fun β α => μ β.succ α.succ) (fun α => a α.succ)
          (fun α => b α.succ) := by
  unfold cocycleOf
  have first : ∑ β : Fin (r + 1), (if (0 : Fin (r + 1)) < β then (a β * b 0) • μ β 0 else 0)
      = ∑ β : Fin r, (a β.succ * b 0) • μ β.succ 0 := by
    rw [Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left (Fin.succ_pos j)
  have rest : ∀ α : Fin r,
      ∑ β : Fin (r + 1), (if α.succ < β then (a β * b α.succ) • μ β α.succ else 0)
        = ∑ β : Fin r, if α < β then (a β.succ * b α.succ) • μ β.succ α.succ else 0 := by
    intro α
    rw [Fin.sum_univ_succ, ite_eq_right (Fin.not_lt_zero _), zero_add]
    exact Finset.sum_congr rfl fun j _ => by simp only [Fin.succ_lt_succ_iff]
  rw [Fin.sum_univ_succ (fun α => ∑ β, if α < β then (a β * b α) • μ β α else 0), first,
    Finset.sum_congr rfl fun α _ => rest α, Fin.sum_univ_succ (fun α => (a α * b α) • κ α)]
  abel

variable (ζ : Multiplicative W →* Q) (central : ∀ w x, ζ w * x = x * ζ w)

include central

omit [Module (ZMod 2) W] in
lemma prod_slide (x : Q) (L : List (Q × W))
    (h : ∀ c ∈ L, c.1 * x = ζ (Multiplicative.ofAdd c.2) * (x * c.1)) :
    (L.map Prod.fst).prod * x
      = ζ (Multiplicative.ofAdd (L.map Prod.snd).sum) * (x * (L.map Prod.fst).prod) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have head := h c List.mem_cons_self
    have tail := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ofAdd_add, map_mul]
    set y := (L.map Prod.fst).prod
    set s := (L.map Prod.snd).sum
    calc c.1 * y * x = c.1 * (y * x) := mul_assoc _ _ _
      _ = c.1 * (ζ (Multiplicative.ofAdd s) * (x * y)) := by rw [tail]
      _ = ζ (Multiplicative.ofAdd s) * (c.1 * x * y) := by
        rw [← mul_assoc, ← central, mul_assoc, mul_assoc c.1]
      _ = ζ (Multiplicative.ofAdd s) * (ζ (Multiplicative.ofAdd c.2) * (x * c.1) * y) := by
        rw [head]
      _ = ζ (Multiplicative.ofAdd c.2) * ζ (Multiplicative.ofAdd s) * (x * (c.1 * y)) := by
        rw [central (Multiplicative.ofAdd c.2) (ζ (Multiplicative.ofAdd s))]
        simp only [mul_assoc]

lemma monomial_mul {r : ℕ} (g : Fin r → Q) (κ : Fin r → W) (μ : Fin r → Fin r → W)
    (hsq : ∀ α, g α ^ 2 = ζ (Multiplicative.ofAdd (κ α)))
    (hcomm : ∀ α β, α < β → g β * g α = ζ (Multiplicative.ofAdd (μ β α)) * (g α * g β))
    (a b : Fin r → ZMod 2) :
    monomialOf g a * monomialOf g b
      = ζ (Multiplicative.ofAdd (cocycleOf κ μ a b)) * monomialOf g (a + b) := by
  induction r with
  | zero => simp [monomialOf, cocycleOf]
  | succ r ih =>
    have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have one_val : (1 : ZMod 2).val = 1 := rfl
    have two_val : ((1 : ZMod 2) + 1).val = 0 := rfl
    set g' : Fin r → Q := fun α => g α.succ with hg'
    set a' : Fin r → ZMod 2 := fun α => a α.succ with ha'
    set b' : Fin r → ZMod 2 := fun α => b α.succ with hb'
    have slide : monomialOf g' a' * g 0 ^ (b 0).val
        = ζ (Multiplicative.ofAdd (∑ β : Fin r, (a β.succ * b 0) • μ β.succ 0))
          * (g 0 ^ (b 0).val * monomialOf g' a') := by
      have h := prod_slide ζ central (g 0 ^ (b 0).val)
        ((List.finRange r).map fun β => (g' β ^ (a' β).val, (a β.succ * b 0) • μ β.succ 0)) (by
          intro c hc
          obtain ⟨β, -, rfl⟩ := List.mem_map.mp hc
          change g β.succ ^ (a β.succ).val * g 0 ^ (b 0).val
            = ζ (Multiplicative.ofAdd ((a β.succ * b 0) • μ β.succ 0))
              * (g 0 ^ (b 0).val * g β.succ ^ (a β.succ).val)
          rcases bits (a β.succ) with h1 | h1 <;> rcases bits (b 0) with h2 | h2 <;>
            simp only [h1, h2, mul_zero, mul_one, zero_smul, one_smul, ZMod.val_zero,
              one_val, pow_zero, pow_one, ofAdd_zero, map_one, one_mul]
          exact hcomm 0 β.succ (Fin.succ_pos β))
      rw [List.map_map, List.map_map] at h
      rw [Fin.sum_univ_def]
      exact h
    have square : g 0 ^ (a 0).val * g 0 ^ (b 0).val
        = ζ (Multiplicative.ofAdd ((a 0 * b 0) • κ 0)) * g 0 ^ (a 0 + b 0).val := by
      rcases bits (a 0) with h1 | h1 <;> rcases bits (b 0) with h2 | h2 <;>
        simp only [h1, h2, mul_zero, mul_one, zero_smul, one_smul, ZMod.val_zero,
          one_val, two_val, pow_zero, pow_one, ofAdd_zero, map_one, one_mul, add_zero, zero_add]
      rw [← pow_two, hsq]
    have inductive_step := ih g' (fun α => κ α.succ) (fun β α => μ β.succ α.succ)
      (fun α => hsq α.succ) (fun α β h => hcomm α.succ β.succ (Fin.succ_lt_succ_iff.mpr h)) a' b'
    rw [monomialOf_succ g a, monomialOf_succ g b, monomialOf_succ g (a + b), cocycleOf_succ]
    change g 0 ^ (a 0).val * monomialOf g' a' * (g 0 ^ (b 0).val * monomialOf g' b')
      = _ * (g 0 ^ (a 0 + b 0).val * monomialOf g' (a' + b'))
    set C := ∑ β : Fin r, (a β.succ * b 0) • μ β.succ 0 with hC
    set D := (a 0 * b 0) • κ 0 with hD
    set E := cocycleOf (fun α => κ α.succ) (fun β α => μ β.succ α.succ) a' b' with hE
    set x := g 0 ^ (a 0).val
    set y := g 0 ^ (b 0).val
    set A := monomialOf g' a'
    set B := monomialOf g' b'
    calc x * A * (y * B) = x * (A * y) * B := by simp only [mul_assoc]
      _ = x * (ζ (Multiplicative.ofAdd C) * (y * A)) * B := by rw [slide]
      _ = ζ (Multiplicative.ofAdd C) * ((x * y) * (A * B)) := by
        rw [← mul_assoc x, ← central (Multiplicative.ofAdd C) x]
        simp only [mul_assoc]
      _ = ζ (Multiplicative.ofAdd C) * ((ζ (Multiplicative.ofAdd D) * g 0 ^ (a 0 + b 0).val)
            * (ζ (Multiplicative.ofAdd E) * monomialOf g' (a' + b'))) := by
        rw [square, inductive_step]
      _ = ζ (Multiplicative.ofAdd (C + D + E))
            * (g 0 ^ (a 0 + b 0).val * monomialOf g' (a' + b')) := by
        rw [ofAdd_add, ofAdd_add, map_mul, map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (g 0 ^ (a 0 + b 0).val),
          ← central (Multiplicative.ofAdd E) (g 0 ^ (a 0 + b 0).val), mul_assoc]

omit central

/-- The cocycle as a biadditive map. -/
def cocycleHom {r : ℕ} (κ : Fin r → W) (μ : Fin r → Fin r → W) :
    (Fin r → ZMod 2) →+ (Fin r → ZMod 2) →+ W :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => cocycleOf κ μ a b) fun b c => by
      unfold cocycleOf
      have e1 : ∀ α β : Fin r, (if α < β then (a β * (b + c) α) • μ β α else 0)
          = (if α < β then (a β * b α) • μ β α else 0)
            + (if α < β then (a β * c α) • μ β α else 0) := by
        intro α β
        split_ifs <;> simp [mul_add, add_smul]
      have e2 : ∀ α : Fin r, (a α * (b + c) α) • κ α = (a α * b α) • κ α + (a α * c α) • κ α := by
        intro α
        simp [mul_add, add_smul]
      simp only [e1, e2, Finset.sum_add_distrib]
      abel)
    fun a a' => by
      refine AddMonoidHom.ext fun b => ?_
      change cocycleOf κ μ (a + a') b = cocycleOf κ μ a b + cocycleOf κ μ a' b
      unfold cocycleOf
      have e1 : ∀ α β : Fin r, (if α < β then ((a + a') β * b α) • μ β α else 0)
          = (if α < β then (a β * b α) • μ β α else 0)
            + (if α < β then (a' β * b α) • μ β α else 0) := by
        intro α β
        split_ifs <;> simp [add_mul, add_smul]
      have e2 : ∀ α : Fin r, ((a + a') α * b α) • κ α = (a α * b α) • κ α + (a' α * b α) • κ α := by
        intro α
        simp [add_mul, add_smul]
      simp only [e1, e2, Finset.sum_add_distrib]
      abel

end Monomial

/-! ### Section 4: the normal form -/

theorem sec_4_normal_form_proved {Q : Type} [Group Q] {r t : ℕ} (z : Q) (hz : z ^ 2 = 1)
    (hcentral : ∀ x : Q, x * z = z * x) (g : Fin r → Q) (kappa : Fin r → ZMod 2)
    (mu : Fin r → Fin r → ZMod 2) (hsq : ∀ α, g α ^ 2 = z ^ (kappa α).val)
    (hcomm : ∀ α β, α < β → g β * g α = z ^ (mu β α).val * (g α * g β))
    (w : Fin t → ZMod 2) (a : Fin t → Fin r → ZMod 2) :
    let monomial : (Fin r → ZMod 2) → Q := fun e =>
      ((List.finRange r).map fun α => g α ^ (e α).val).prod
    ((List.finRange t).map fun s => z ^ (w s).val * monomial (a s)).prod =
      z ^ ((∑ s, w s) +
          (∑ s1, ∑ s2, if s1 < s2 then
              ∑ α, ∑ β, if α < β then mu β α * a s1 β * a s2 α else 0 else 0) +
          ∑ α, kappa α * ∑ s1, ∑ s2, if s1 < s2 then a s1 α * a s2 α else 0).val *
        monomial (fun α => ∑ s, a s α) := by
  intro monomial
  have add : ∀ x y : ZMod 2, z ^ (x + y).val = z ^ x.val * z ^ y.val := by
    intro x y
    rw [← pow_add, ZMod.val_add]
    exact (pow_eq_pow_mod _ hz).symm
  let ζ : Multiplicative (ZMod 2) →* Q :=
    { toFun := fun x => z ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => add _ _ }
  have central : ∀ (c : Multiplicative (ZMod 2)) (x : Q), ζ c * x = x * ζ c := by
    intro c x
    exact (Commute.pow_left (hcentral x).symm _ : Commute (z ^ c.toAdd.val) x)
  have mul : ∀ b c : Fin r → ZMod 2, monomialOf g b * monomialOf g c
      = ζ (Multiplicative.ofAdd (cocycleHom kappa mu b c)) * monomialOf g (b + c) :=
    fun b c => monomial_mul ζ central g kappa mu hsq hcomm b c
  have zero : monomialOf g 0 = 1 := by
    unfold monomialOf
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    rw [Pi.zero_apply, ZMod.val_zero, pow_zero]
  have h := cocycle_prod ζ central (monomialOf g) zero (cocycleHom kappa mu) mul t w a
  have total : (∑ s, a s) = fun α => ∑ s, a s α := by
    funext α
    rw [Finset.sum_apply]
  have exponent : (∑ s, w s) + (∑ s1, ∑ s2, if s1 < s2 then cocycleHom kappa mu (a s1) (a s2) else 0)
      = (∑ s, w s) +
          (∑ s1, ∑ s2, if s1 < s2 then
              ∑ α, ∑ β, if α < β then mu β α * a s1 β * a s2 α else 0 else 0) +
          ∑ α, kappa α * ∑ s1, ∑ s2, if s1 < s2 then a s1 α * a s2 α else 0 := by
    have split : ∀ s1 s2 : Fin t, (if s1 < s2 then cocycleHom kappa mu (a s1) (a s2) else 0)
        = (if s1 < s2 then ∑ α, ∑ β, if α < β then mu β α * a s1 β * a s2 α else 0 else 0)
          + ∑ α, kappa α * (if s1 < s2 then a s1 α * a s2 α else 0) := by
      intro s1 s2
      split_ifs with hs
      · change cocycleOf kappa mu (a s1) (a s2) = _
        unfold cocycleOf
        congr 1
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          split_ifs
          · rw [smul_eq_mul]
            ring
          · rfl
        · exact Finset.sum_congr rfl fun α _ => by rw [smul_eq_mul, mul_comm]
      · simp
    have swap : ∑ s1 : Fin t, ∑ s2 : Fin t, ∑ α, kappa α * (if s1 < s2 then a s1 α * a s2 α else 0)
        = ∑ α, kappa α * ∑ s1, ∑ s2, if s1 < s2 then a s1 α * a s2 α else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun s1 _ => Finset.sum_comm, Finset.sum_comm]
    simp only [split, Finset.sum_add_distrib]
    rw [swap]
    ring
  rw [exponent, total] at h
  exact h

/-! ### Quadratic functions on `F_2^k` -/

section Quadratic

variable {k : ℕ}

def IsAffine2 (f : (Fin k → ZMod 2) → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (l : Fin k → ZMod 2), ∀ y, f y = c + ∑ i, l i * y i

def IsQuad2 (f : (Fin k → ZMod 2) → ZMod 2) : Prop := ∃ q : Quad2 k, ∀ y, f y = q.eval y

lemma isAffine2_bit (c : ZMod 2) (i : Fin k) : IsAffine2 fun y => c + y i := by
  refine ⟨c, Pi.single i 1, fun y => ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]

lemma isQuad2_const (c : ZMod 2) : IsQuad2 (k := k) fun _ => c :=
  ⟨⟨c, 0, 0⟩, fun y => by simp [Quad2.eval]⟩

lemma IsAffine2.isQuad2 {f : (Fin k → ZMod 2) → ZMod 2} (hf : IsAffine2 f) : IsQuad2 f := by
  obtain ⟨c, l, h⟩ := hf
  exact ⟨⟨c, l, 0⟩, fun y => by simp [Quad2.eval, h]⟩

lemma IsQuad2.add {f g : (Fin k → ZMod 2) → ZMod 2} (hf : IsQuad2 f) (hg : IsQuad2 g) :
    IsQuad2 fun y => f y + g y := by
  obtain ⟨q, h⟩ := hf
  obtain ⟨q', h'⟩ := hg
  refine ⟨⟨q.const + q'.const, q.lin + q'.lin, q.quad + q'.quad⟩, fun y => ?_⟩
  simp only [h, h', Quad2.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma IsQuad2.const_mul {f : (Fin k → ZMod 2) → ZMod 2} (c : ZMod 2) (hf : IsQuad2 f) :
    IsQuad2 fun y => c * f y := by
  obtain ⟨q, h⟩ := hf
  refine ⟨⟨c * q.const, fun i => c * q.lin i, fun i j => c * q.quad i j⟩, fun y => ?_⟩
  simp only [h, Quad2.eval, mul_add, Finset.mul_sum, mul_assoc]

lemma IsAffine2.mul {f g : (Fin k → ZMod 2) → ZMod 2} (hf : IsAffine2 f) (hg : IsAffine2 g) :
    IsQuad2 fun y => f y * g y := by
  obtain ⟨c, l, h⟩ := hf
  obtain ⟨c', l', h'⟩ := hg
  refine ⟨⟨c * c', fun i => c * l' i + c' * l i, fun i j => l i * l' j⟩, fun y => ?_⟩
  have cross : ∑ i, ∑ j, l i * l' j * y i * y j = (∑ i, l i * y i) * ∑ j, l' j * y j := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have linear : ∑ i, (c * l' i + c' * l i) * y i
      = c * (∑ i, l' i * y i) + c' * ∑ i, l i * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h, h', Quad2.eval]
  rw [cross, linear]
  ring

lemma isQuad2_sum {α : Type} (s : Finset α) (f : α → (Fin k → ZMod 2) → ZMod 2)
    (h : ∀ a ∈ s, IsQuad2 (f a)) : IsQuad2 fun y => ∑ a ∈ s, f a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuad2_const (k := k) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The sign of an `F_2`-quadratic form is a Gaussian integer times `i` to a `Z/4` form. -/
lemma quad_to_z4 (q : Quad2 k) :
    ∃ (c : GaussianInt) (M : Fin k → Fin k → ZMod 2) (a : Fin k → ZMod 4),
      (∀ i j, M i j = M j i) ∧ (∀ i, M i i = 0) ∧
      ∀ y : Fin k → Bool, (-1 : ℂ) ^ (q.eval fun i => if y i then 1 else 0).val
        = GaussianInt.toComplex c * Complex.I ^ z4Exponent M a y := by
  let M : Fin k → Fin k → ZMod 2 := fun i j => if i = j then 0 else q.quad i j + q.quad j i
  let a : Fin k → ZMod 4 := fun i => dbl (q.lin i + q.quad i i)
  refine ⟨(-1) ^ q.const.val, M, a, fun i j => ?_, fun i => by simp [M], fun y => ?_⟩
  · simp only [M, eq_comm (a := i), add_comm]
  have sign4 : ∀ x : ZMod 2, (-1 : ℂ) ^ x.val = chi4 (dbl x) := by
    intro x
    have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases two x with h | h
    · rw [h, show dbl 0 = 0 from rfl, chi4_zero, ZMod.val_zero, pow_zero]
    · rw [h, show dbl 1 = 2 from rfl, chi4_two, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  have cast : ((z4Exponent M a y : ℕ) : ZMod 4)
      = (∑ u, ∑ v, lift4 (M u v) * bit4 (y u) * bit4 (y v)) + ∑ u, a u * bit4 (y u) := by
    have hb : ∀ b : Bool, ((b.toNat : ℕ) : ZMod 4) = bit4 b := by
      intro b
      cases b <;> rfl
    unfold z4Exponent lift4
    push_cast [hb, ZMod.natCast_zmod_val]
    rfl
  have bit : ∀ b : Bool, lift4 (if b then 1 else 0) = bit4 b := by
    intro b
    cases b <;> rfl
  have dbl_sum : ∀ f : Fin k → ZMod 2, dbl (∑ i, f i) = ∑ i, dbl (f i) := by
    intro f
    exact map_sum (⟨⟨dbl, rfl⟩, dbl_add⟩ : ZMod 2 →+ ZMod 4) f Finset.univ
  have key : dbl (q.eval fun i => if y i then 1 else 0)
      = dbl q.const + ((z4Exponent M a y : ℕ) : ZMod 4) := by
    have quadratic : ∀ i j : Fin k,
        dbl (q.quad i j * (if y i then 1 else 0) * (if y j then 1 else 0))
          = 2 * lift4 (q.quad i j) * bit4 (y i) * bit4 (y j) := by
      intro i j
      rw [dbl_mul, lift4_mul, bit, bit]
      ring
    have linear : ∀ i : Fin k, dbl (q.lin i * (if y i then 1 else 0))
        = dbl (q.lin i) * bit4 (y i) := by
      intro i
      rw [dbl_mul, bit, dbl_eq]
    have offdiag : ∑ u, ∑ v, lift4 (M u v) * bit4 (y u) * bit4 (y v)
        = ∑ u, ∑ v, (2 * lift4 (q.quad u v) * bit4 (y u) * bit4 (y v)
            - if u = v then 2 * lift4 (q.quad u u) * bit4 (y u) else 0) := by
      have zero1 := sum_sum_two_mul_symm
        (fun u v => if u = v then 0 else
          lift4 (q.quad u v) * lift4 (q.quad v u) * bit4 (y u) * bit4 (y v))
        (fun u v => by
          by_cases h : u = v
          · rw [h]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
            ring)
        (fun u => ite_eq_left rfl)
      have zero2 : ∑ u, ∑ v, (if u = v then 0 else
          (lift4 (q.quad v u) - lift4 (q.quad u v)) * bit4 (y u) * bit4 (y v)) = 0 := by
        have anti : ∑ u, ∑ v, (if u = v then 0 else
              lift4 (q.quad v u) * bit4 (y u) * bit4 (y v))
            = ∑ u, ∑ v, (if u = v then 0 else
              lift4 (q.quad u v) * bit4 (y u) * bit4 (y v)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : u = v
          · rw [h]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
            ring
        have split : ∀ u v : Fin k, (if u = v then 0 else
              (lift4 (q.quad v u) - lift4 (q.quad u v)) * bit4 (y u) * bit4 (y v))
            = (if u = v then 0 else lift4 (q.quad v u) * bit4 (y u) * bit4 (y v))
              - (if u = v then 0 else lift4 (q.quad u v) * bit4 (y u) * bit4 (y v)) := by
          intro u v
          split_ifs <;> ring
        simp only [split, Finset.sum_sub_distrib]
        rw [anti, sub_self]
      have term : ∀ u v : Fin k, lift4 (M u v) * bit4 (y u) * bit4 (y v)
          = (2 * lift4 (q.quad u v) * bit4 (y u) * bit4 (y v)
              - if u = v then 2 * lift4 (q.quad u u) * bit4 (y u) else 0)
            + (if u = v then 0 else
                (lift4 (q.quad v u) - lift4 (q.quad u v)) * bit4 (y u) * bit4 (y v))
            - 2 * (if u = v then 0 else
                lift4 (q.quad u v) * lift4 (q.quad v u) * bit4 (y u) * bit4 (y v)) := by
        intro u v
        by_cases h : u = v
        · subst h
          simp only [M, ite_true, lift4_zero]
          linear_combination (-(2 * lift4 (q.quad u u))) * bit4_idem (y u)
        · simp only [M, ite_eq_right h, lift4_add]
          ring
      simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [zero1, zero2, sub_zero, add_zero]
    have diag : ∀ u : Fin k, a u * bit4 (y u)
        = dbl (q.lin u) * bit4 (y u) + 2 * lift4 (q.quad u u) * bit4 (y u) := by
      intro u
      simp only [a, dbl_add]
      rw [dbl_eq (q.quad u u)]
      ring
    unfold Quad2.eval
    rw [dbl_add, dbl_add, dbl_sum, dbl_sum, cast, offdiag]
    simp only [dbl_sum, quadratic, linear, diag, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [sign4, key, chi4_add, chi4_natCast, ← sign4, map_pow, map_neg, map_one]

end Quadratic

/-! ### Theorem 1.3(a): the formula -/

lemma f2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma f2_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := (f2_cases x).resolve_left h

lemma f2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

lemma sum_sign_dual {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype (Module.Dual (ZMod 2) W)] [DecidableEq W] (w : W) :
    ∑ f : Module.Dual (ZMod 2) W, (-1 : ℂ) ^ (f w).val
      = if w = 0 then (Fintype.card (Module.Dual (ZMod 2) W) : ℂ) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  split_ifs with h
  · simp [h]
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual (ZMod 2) W, g w = 1 := by
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) h
    exact ⟨g, f2_eq_one hg⟩
  have flip : ∀ x : ZMod 2, (-1 : ℂ) ^ (x + 1).val = -(-1) ^ x.val := by
    intro x
    rcases f2_cases x with rfl | rfl
    · rw [zero_add, ZMod.val_zero, pow_zero, show (1 : ZMod 2).val = 1 from rfl, pow_one]
    · rw [show ((1 : ZMod 2) + 1).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl, pow_one,
        pow_zero, neg_neg]
  have neg : ∑ f : Module.Dual (ZMod 2) W, (-1 : ℂ) ^ (f w).val
      = -∑ f : Module.Dual (ZMod 2) W, (-1 : ℂ) ^ (f w).val := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight g)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Equiv.coe_addRight, LinearMap.add_apply, hg, flip]
  exact CharZero.eq_neg_self_iff.mp neg

lemma ordProd_eq_prod_fin {Γ : Type*} {E : Type} [Monoid Γ] [Fintype E] [LinearOrder E]
    (w : E → Γ) (M : Finset E) {t : ℕ} (h : Fintype.card E = t) :
    ordProd w M = ((List.finRange t).map fun s =>
      if (Finset.univ.orderEmbOfFin (h ▸ Finset.card_univ) s) ∈ M then
        w (Finset.univ.orderEmbOfFin (h ▸ Finset.card_univ) s) else 1).prod := by
  classical
  have card : (Finset.univ : Finset E).card = t := h ▸ Finset.card_univ
  have all : (List.finRange t).map (fun s => Finset.univ.orderEmbOfFin card s)
      = (Finset.univ : Finset E).sort (· ≤ ·) := by
    rw [← Finset.listMap_orderEmbOfFin_finRange _ card]
  have filtered : M.sort (· ≤ ·)
      = ((Finset.univ : Finset E).sort (· ≤ ·)).filter (fun e => e ∈ M) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort _ _).filter _) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).filter _)).mpr fun e => ?_
    simp
  have drop : ∀ L : List E, ((L.filter fun e => e ∈ M).map w).prod
      = (L.map fun e => if e ∈ M then w e else 1).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      by_cases hx : x ∈ M
      · simp [hx, ih]
      · simp [hx, ih]
  unfold ordProd
  rw [filtered, drop, ← all, List.map_map]
  rfl

open Classical in
theorem thm_1_3_a_formula_proved (Γ : Type) [Group Γ] [Finite Γ] (hΓ : InQ4 Γ) :
    ∃ D C : ℕ, 0 < D ∧
      ∀ (k : ℕ) (len : Fin k → ℕ) [LinearOrder (Cycles.Index len)] (w : Cycles.Index len → Γ)
        (g : Γ),
        ∃ (T : Type) (_ : Fintype T) (c : T → GaussianInt) (M : T → Fin k → Fin k → ZMod 2)
          (a : T → Fin k → ZMod 4),
          Fintype.card T ≤ C ∧ (∀ τ i j, M τ i j = M τ j i) ∧ (∀ τ i, M τ i i = 0) ∧
          ∀ y : Fin k → Bool,
            (D : ℂ) * (if ordProd w (Cycles.matching len y) = g then 1 else 0) =
              ∑ τ, (GaussianInt.toComplex (c τ)) * Complex.I ^ z4Exponent (M τ) (a τ) y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcomm : commutator Γ ≤ Subgroup.center Γ := hΓ.2.1
  have exp4 : ∀ x : Γ, x ^ 4 = 1 := hΓ.2.2
  have square_central : ∀ x : Γ, x ^ 2 ∈ Subgroup.center Γ := by
    intro x
    refine Subgroup.mem_center_iff.mpr fun y => ?_
    have cz : ⁅y, x⁆ ∈ Subgroup.center Γ :=
      hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
    have c2 : ⁅y, x⁆ ^ 2 = 1 := q4_commutator_sq Γ hΓ y x
    have conj : y * x * y⁻¹ = ⁅y, x⁆ * x := by
      rw [commutatorElement_def]
      group
    have commute : Commute ⁅y, x⁆ x := (Subgroup.mem_center_iff.mp cz x).symm
    have h : y * x ^ 2 * y⁻¹ = x ^ 2 := by
      rw [← conj_pow, conj, commute.mul_pow, c2, one_mul]
    calc y * x ^ 2 = y * x ^ 2 * y⁻¹ * y := by group
      _ = x ^ 2 * y := by rw [h]
  set Φ : Subgroup Γ := Subgroup.closure (Set.range fun x : Γ => x ^ 2) with hΦ
  have Φc : Φ ≤ Subgroup.center Γ := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, rfl⟩
    exact square_central x
  have Φ2 : ∀ x ∈ Φ, x ^ 2 = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x h =>
      obtain ⟨y, rfl⟩ := h
      rw [← pow_mul]
      exact exp4 y
    | one => exact one_pow 2
    | mul x y hx _ ihx ihy =>
      have commute : Commute x y := (Subgroup.mem_center_iff.mp (Φc hx) y).symm
      rw [commute.mul_pow, ihx, ihy, one_mul]
    | inv x _ ih => rw [inv_pow, ih, inv_one]
  have squares : ∀ x : Γ, x ^ 2 ∈ Φ := fun x => Subgroup.subset_closure ⟨x, rfl⟩
  have commutators : ∀ x y : Γ, ⁅x, y⁆ ∈ Φ := by
    intro x y
    have e : ⁅x, y⁆ = x ^ 2 * (x⁻¹ * y) ^ 2 * (y⁻¹) ^ 2 := by
      rw [commutatorElement_def, pow_two, pow_two, pow_two]
      group
    rw [e]
    exact mul_mem (mul_mem (squares _) (squares _)) (squares _)
  have : Φ.Normal := ⟨fun x hx y => by
    rw [Subgroup.mem_center_iff.mp (Φc hx) y, mul_inv_cancel_right]
    exact hx⟩
  let : CommGroup Φ :=
    { (inferInstance : Group Φ) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (Φc y.2) x.1) }
  have quot_comm : ∀ x y : Γ ⧸ Φ, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        rw [← commutatorElement_eq_one_iff_mul_comm]
        change QuotientGroup.mk' Φ ⁅x, y⁆ = 1
        exact (QuotientGroup.eq_one_iff _).mpr (commutators x y)
  let : CommGroup (Γ ⧸ Φ) := { (inferInstance : Group (Γ ⧸ Φ)) with mul_comm := quot_comm }
  have expW : ∀ x : Additive Φ, 2 • x = 0 := fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by
      rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
      exact Φ2 _ x.toMul.2)
  have expV : ∀ x : Additive (Γ ⧸ Φ), 2 • x = 0 := fun x => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Φ x.toMul
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero, ← hy, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (squares y)
  let : Module (ZMod 2) (Additive Φ) := AddCommGroup.zmodModule expW
  let : Module (ZMod 2) (Additive (Γ ⧸ Φ)) := AddCommGroup.zmodModule expV
  let basis := Module.finBasis (ZMod 2) (Additive (Γ ⧸ Φ))
  set r := Module.finrank (ZMod 2) (Additive (Γ ⧸ Φ)) with hr
  have lift : ∀ α : Fin r, ∃ x : Γ, (x : Γ ⧸ Φ) = (basis α).toMul := fun α =>
    QuotientGroup.mk'_surjective Φ _
  choose gen hgen using lift
  let κ : Fin r → Additive Φ := fun α => Additive.ofMul ⟨gen α ^ 2, squares _⟩
  let μ : Fin r → Fin r → Additive Φ := fun β α =>
    Additive.ofMul ⟨⁅gen β, gen α⁆, commutators _ _⟩
  let ζ : Multiplicative (Additive Φ) →* Γ :=
    { toFun := fun x => (x.toAdd.toMul : Φ).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have central : ∀ (c : Multiplicative (Additive Φ)) (x : Γ), ζ c * x = x * ζ c := fun c x =>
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
  -- the class of a monomial
  have class_mono : ∀ a : Fin r → ZMod 2,
      Additive.ofMul ((monomialOf gen a : Γ) : Γ ⧸ Φ) = ∑ α, a α • basis α := by
    intro a
    have smul_val : ∀ (c : ZMod 2) (x : Additive (Γ ⧸ Φ)), c • x = c.val • x := by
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
  have decompose : ∀ x : Γ, ∃ (φ : Additive Φ) (a : Fin r → ZMod 2),
      x = ζ (Multiplicative.ofAdd φ) * monomialOf gen a := by
    intro x
    let a : Fin r → ZMod 2 := fun α => basis.repr (Additive.ofMul (x : Γ ⧸ Φ)) α
    have same : ((monomialOf gen a : Γ) : Γ ⧸ Φ) = (x : Γ ⧸ Φ) := by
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
      have classes : ((monomialOf gen a : Γ) : Γ ⧸ Φ) = ((monomialOf gen a' : Γ) : Γ ⧸ Φ) := by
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
  -- the terms
  have : Finite (Module.Dual (ZMod 2) (Additive Φ)) :=
    Finite.of_injective (fun f => (f : Additive Φ → ZMod 2)) DFunLike.coe_injective
  let : Fintype (Module.Dual (ZMod 2) (Additive Φ)) := Fintype.ofFinite _
  let T := Module.Dual (ZMod 2) (Additive Φ) × (Fin r → ZMod 2)
  refine ⟨Fintype.card T, Fintype.card T, Fintype.card_pos, fun k len _ w g => ?_⟩
  choose φw aw hw using fun e => decompose (w e)
  obtain ⟨φg, ag, hg⟩ := decompose g
  set t := Fintype.card (Cycles.Index len) with ht
  let edge : Fin t → Cycles.Index len := fun s =>
    Finset.univ.orderEmbOfFin (ht ▸ Finset.card_univ) s
  let bit : Fin t → (Fin k → ZMod 2) → ZMod 2 := fun s Y =>
    (if (edge s).2.val % 2 = 0 then 1 else 0) + Y (edge s).1
  have bit_affine : ∀ s, IsAffine2 (bit s) := fun s => isAffine2_bit _ _
  let linearPart : T → Fin t → ZMod 2 := fun τ s =>
    τ.1 (φw (edge s)) + ∑ α, τ.2 α * aw (edge s) α
  let crossPart : T → Fin t → Fin t → ZMod 2 := fun τ s1 s2 =>
    if s1 < s2 then τ.1 (cocycleHom κ μ (aw (edge s1)) (aw (edge s2))) else 0
  let exponent : T → (Fin k → ZMod 2) → ZMod 2 := fun τ Y =>
    (τ.1 φg + ∑ α, τ.2 α * ag α) + ((∑ s, linearPart τ s * bit s Y)
      + ∑ s1, ∑ s2, crossPart τ s1 s2 * (bit s1 Y * bit s2 Y))
  have quad : ∀ τ, IsQuad2 (exponent τ) := by
    intro τ
    refine (isQuad2_const _).add (IsQuad2.add ?_ ?_)
    · exact isQuad2_sum _ _ fun s _ => (bit_affine s).isQuad2.const_mul _
    · exact isQuad2_sum _ _ fun s1 _ => isQuad2_sum _ _ fun s2 _ =>
        ((bit_affine s1).mul (bit_affine s2)).const_mul _
  choose q hq using quad
  choose c M a hsymm hdiag hval using fun τ => quad_to_z4 (q τ)
  refine ⟨T, inferInstance, c, M, a, le_rfl, hsymm, hdiag, fun y => ?_⟩
  set Y : Fin k → ZMod 2 := fun i => if y i then 1 else 0 with hY
  set τs : Fin t → ZMod 2 := fun s => bit s Y with hτs
  have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := f2_cases
  have member : ∀ s, edge s ∈ Cycles.matching len y ↔ τs s = 1 := by
    intro s
    simp only [Cycles.matching, Finset.mem_filter, Finset.mem_univ, true_and, hτs, bit, hY]
    rcases Nat.mod_two_eq_zero_or_one (edge s).2.val with h | h <;>
      cases y (edge s).1 <;> simp [h]
  have factor : ∀ s, (if edge s ∈ Cycles.matching len y then w (edge s) else 1)
      = ζ (Multiplicative.ofAdd (τs s • φw (edge s))) * monomialOf gen (τs s • aw (edge s)) := by
    intro s
    rcases bits (τs s) with h | h
    · have out : edge s ∉ Cycles.matching len y := by
        rw [member, h]
        exact zero_ne_one
      rw [ite_eq_right out, h, zero_smul, zero_smul, zero, mul_one, ofAdd_zero, map_one]
    · rw [ite_eq_left ((member s).mpr h), h, one_smul, one_smul]
      exact hw _
  set Z : Additive Φ := ∑ s, τs s • φw (edge s)
    + ∑ s1, ∑ s2, if s1 < s2 then
        cocycleHom κ μ (τs s1 • aw (edge s1)) (τs s2 • aw (edge s2)) else 0 with hZ
  set A : Fin r → ZMod 2 := ∑ s, τs s • aw (edge s) with hA
  have product : ordProd w (Cycles.matching len y)
      = ζ (Multiplicative.ofAdd Z) * monomialOf gen A := by
    rw [ordProd_eq_prod_fin w _ ht.symm]
    have h := cocycle_prod ζ central (monomialOf gen) zero (cocycleHom κ μ) mul t
      (fun s => τs s • φw (edge s)) (fun s => τs s • aw (edge s))
    rw [← h]
    exact congrArg List.prod (List.map_congr_left fun s _ => by convert factor s)
  have indicator : ordProd w (Cycles.matching len y) = g ↔ Z + φg = 0 ∧ A + ag = 0 := by
    rw [product, hg, unique]
    have two : ∀ x z : Additive Φ, x + z = 0 ↔ x = z := by
      intro x z
      have self : z + z = 0 := by
        rw [← two_smul ℕ z]
        exact expW z
      constructor
      · intro h
        exact add_right_cancel (h.trans self.symm)
      · rintro rfl
        exact self
    have twoA : A + ag = 0 ↔ A = ag := by
      have self : ag + ag = 0 := by
        funext α
        exact f2_add_self _
      constructor
      · intro h
        exact add_right_cancel (h.trans self.symm)
      · intro h
        rw [h, self]
    rw [two, twoA]
  have exponent_value : ∀ τ : T, exponent τ Y
      = τ.1 (Z + φg) + ∑ α, τ.2 α * (A + ag) α := by
    intro τ
    have hZf : τ.1 Z = (∑ s, τs s * τ.1 (φw (edge s)))
        + ∑ s1, ∑ s2, crossPart τ s1 s2 * (τs s1 * τs s2) := by
      rw [hZ, map_add, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      simp only [crossPart]
      split_ifs with h
      · have e : cocycleHom κ μ (τs s1 • aw (edge s1)) (τs s2 • aw (edge s2))
            = (τs s1 * τs s2) • cocycleHom κ μ (aw (edge s1)) (aw (edge s2)) := by
          rcases bits (τs s1) with h1 | h1 <;> rcases bits (τs s2) with h2 | h2 <;>
            simp [h1, h2]
        rw [e, map_smul, smul_eq_mul, mul_comm]
      · rw [map_zero, zero_mul]
    have hAf : ∑ α, τ.2 α * A α = ∑ s, τs s * ∑ α, τ.2 α * aw (edge s) α := by
      simp only [hA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun α _ => by ring
    have linear : ∑ s, linearPart τ s * τs s = (∑ s, τs s * τ.1 (φw (edge s)))
        + ∑ s, τs s * ∑ α, τ.2 α * aw (edge s) α := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by simp only [linearPart]; ring
    have split : ∑ α, τ.2 α * (A + ag) α = ∑ α, τ.2 α * A α + ∑ α, τ.2 α * ag α := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by rw [Pi.add_apply, mul_add]
    change (τ.1 φg + ∑ α, τ.2 α * ag α) + ((∑ s, linearPart τ s * τs s)
      + ∑ s1, ∑ s2, crossPart τ s1 s2 * (τs s1 * τs s2)) = _
    rw [map_add, hZf, split, hAf, linear]
    ring
  have signs : ∀ x z : ZMod 2, (-1 : ℂ) ^ (x + z).val = (-1) ^ x.val * (-1) ^ z.val := by
    intro x z
    rw [ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]
  have sum_signs : ∀ (v : Fin r → ZMod 2),
      ∑ h : Fin r → ZMod 2, (-1 : ℂ) ^ (∑ α, h α * v α).val
        = if v = 0 then (Fintype.card (Fin r → ZMod 2) : ℂ) else 0 := by
    intro v
    have prod : ∀ h : Fin r → ZMod 2, (-1 : ℂ) ^ (∑ α, h α * v α).val
        = ∏ α, (-1 : ℂ) ^ (h α * v α).val := by
      intro h
      have gen_prod : ∀ s : Finset (Fin r), (-1 : ℂ) ^ (∑ α ∈ s, h α * v α).val
          = ∏ α ∈ s, (-1 : ℂ) ^ (h α * v α).val := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert α s hα ih => rw [Finset.sum_insert hα, Finset.prod_insert hα, signs, ih]
      exact gen_prod _
    have one : ∀ z : ZMod 2, ∑ x : ZMod 2, (-1 : ℂ) ^ (x * z).val = if z = 0 then 2 else 0 := by
      intro z
      have expand : ∀ f : ZMod 2 → ℂ, ∑ x, f x = f 0 + f 1 := fun f => Fin.sum_univ_two f
      rw [expand, zero_mul, one_mul, ZMod.val_zero, pow_zero]
      rcases bits z with rfl | rfl
      · rw [ite_eq_left rfl, ZMod.val_zero, pow_zero, one_add_one_eq_two]
      · rw [ite_eq_right one_ne_zero, show (1 : ZMod 2).val = 1 from rfl, pow_one, add_neg_cancel]
    simp only [prod]
    rw [← Fintype.prod_sum (fun (α : Fin r) (x : ZMod 2) => (-1 : ℂ) ^ (x * v α).val)]
    simp only [one]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨α, hα⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ α) (ite_eq_right hα)
  have total : ∑ τ : T, (-1 : ℂ) ^ (exponent τ Y).val
      = (Fintype.card T : ℂ) * if Z + φg = 0 ∧ A + ag = 0 then 1 else 0 := by
    simp only [exponent_value, signs]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_sign_dual, sum_signs, Fintype.card_prod]
    push_cast
    by_cases h1 : Z + φg = 0 <;> by_cases h2 : A + ag = 0 <;> simp [h1, h2]
  have terms : ∀ τ : T, GaussianInt.toComplex (c τ) * Complex.I ^ z4Exponent (M τ) (a τ) y
      = (-1 : ℂ) ^ (exponent τ Y).val := by
    intro τ
    rw [hq]
    exact (hval τ y).symm
  simp only [terms]
  rw [total]
  congr 1
  exact if_congr indicator rfl rfl

end GroupMatching
