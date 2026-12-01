/-
Counting by classes of values for the words of the hardness reductions: the identities of
Subcase II-A.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Reductions
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-! ### Values of words -/

section Values

variable {ι : Type} {n : ι → ℕ} {Γ : Type} [Group Γ]

lemma wordEval_nil (y : ∀ j, Fin (n j)) : wordEval ([] : List (Letter ι n Γ)) y = 1 := rfl

lemma wordEval_cons (letter : Letter ι n Γ) (W : List (Letter ι n Γ)) (y : ∀ j, Fin (n j)) :
    wordEval (letter :: W) y = letter.eval y * wordEval W y := by
  simp [wordEval]

lemma wordEval_append (V W : List (Letter ι n Γ)) (y : ∀ j, Fin (n j)) :
    wordEval (V ++ W) y = wordEval V y * wordEval W y := by
  simp [wordEval]

lemma wordEval_flatMap {κ : Type} (L : List κ) (f : κ → List (Letter ι n Γ)) (y : ∀ j, Fin (n j)) :
    wordEval (L.flatMap f) y = (L.map fun k => wordEval (f k) y).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, wordEval_append, ih, List.map_cons, List.prod_cons]

lemma wordCount_eq_natCard [Fintype ι] (W : List (Letter ι n Γ)) (g : Γ) :
    wordCount W g = Nat.card {y : ∀ j, Fin (n j) // wordEval W y = g} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold wordCount
  congr

lemma classCount_eq_natCard [Fintype ι] [Finite Γ] (W : List (Letter ι n Γ)) (P : Subgroup Γ) {p : ℕ}
    (psi : P →* Multiplicative (ZMod p)) (r : ZMod p) (val : (∀ j, Fin (n j)) → P)
    (hval : ∀ y, wordEval W y = val y) :
    classCount W P psi r = Nat.card {y : ∀ j, Fin (n j) // (psi (val y)).toAdd = r} := by
  classical
  let : Fintype P := Fintype.ofFinite P
  have fibre : ∀ g : P, wordCount W (g : Γ) = (Finset.univ.filter fun y => val y = g).card := by
    intro g
    rw [wordCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp [hval]
  have unfolded : classCount W P psi r
      = ∑ g : P, if (psi g).toAdd = r then wordCount W (g : Γ) else 0 := by
    unfold classCount
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> rfl
  rw [unfolded, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := val)
      (t := Finset.univ.filter fun g : P => (psi g).toAdd = r) (fun y hy => by simpa using hy),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with h
  · rw [fibre]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => ⟨e ▸ h, e⟩, fun e => e.2⟩
  · rfl

lemma flatMap_blocks {m : ℕ} (P : Subgroup Γ) (blk : Fin m → List (Letter ι n Γ)) (g : Fin m → P)
    (y : ∀ j, Fin (n j)) (h : ∀ j, wordEval (blk j) y = g j) :
    wordEval ((List.finRange m).flatMap blk) y = (((List.finRange m).map g).prod : P) := by
  rw [wordEval_flatMap, SubmonoidClass.coe_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => h j)

lemma toAdd_prod_blocks {m p : ℕ} {P : Subgroup Γ} (psi : P →* Multiplicative (ZMod p))
    (g : Fin m → P) :
    (psi ((List.finRange m).map g).prod).toAdd = ∑ j, (psi (g j)).toAdd := by
  rw [map_list_prod, toAdd_list_sum, List.map_map, List.map_map, Fin.sum_univ_def]
  rfl

end Values

/-! ### Linear forms -/

/-- The fibres of a linear form on `(ℤ/p)^m`. -/
lemma card_linear_fibre {p m : ℕ} [Fact p.Prime] (c : Fin m → ZMod p) (r : ZMod p) :
    Nat.card {y : Fin m → ZMod p // ∑ j, y j * c j = r} =
      if ∀ j, c j = 0 then (if r = 0 then p ^ m else 0) else p ^ (m - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have card_all : Nat.card (Fin m → ZMod p) = p ^ m := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  split_ifs with h hr
  · rw [← card_all]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun y => by simp [h, hr])
  · have : IsEmpty {y : Fin m → ZMod p // ∑ j, y j * c j = r} :=
      ⟨fun y => hr (by rw [← y.2]; simp [h])⟩
    exact Nat.card_of_isEmpty
  · push Not at h
    obtain ⟨j0, hj0⟩ := h
    let single : ZMod p → (Fin m → ZMod p) := fun s => Pi.single j0 (s * (c j0)⁻¹)
    have value : ∀ s, ∑ j, single s j * c j = s := by
      intro s
      rw [Finset.sum_eq_single j0]
      · simp [single, hj0]
      · intro j _ hj
        simp [single, hj]
      · simp
    have additive : ∀ y z : Fin m → ZMod p,
        ∑ j, (y + z) j * c j = ∑ j, y j * c j + ∑ j, z j * c j := by
      intro y z
      simp [add_mul, Finset.sum_add_distrib]
    have shift : ∀ s, Nat.card {y : Fin m → ZMod p // ∑ j, y j * c j = s}
        = Nat.card {y : Fin m → ZMod p // ∑ j, y j * c j = r} := by
      intro s
      refine Nat.card_congr ((Equiv.addRight (single (r - s))).subtypeEquiv fun y => ?_)
      rw [Equiv.coe_addRight, additive, value]
      constructor
      · intro e
        rw [e]
        ring
      · intro e
        linear_combination e
    have total : ∑ s : ZMod p, Nat.card {y : Fin m → ZMod p // ∑ j, y j * c j = s} = p ^ m := by
      rw [← card_all, ← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv fun y : Fin m → ZMod p => ∑ j, y j * c j)
    rw [Finset.sum_congr rfl fun s _ => shift s, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul] at total
    have hm : m ≠ 0 := fun e => by
      subst e
      exact j0.elim0
    have : p ^ m = p * p ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this] at total
    exact Nat.eq_of_mul_eq_mul_left hp.pos total

section Linear

variable {n m p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [Finite Γ]

/-- Class counts of a word whose `ψ`-value is linear in the variables of the second kind. -/
lemma classCount_linear (W : List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) p) Γ))
    (P : Subgroup Γ) (psi : P →* Multiplicative (ZMod p)) (c : (Fin n → Fin 2) → Fin m → ZMod p)
    (val : (∀ j, Fin (twoThen (Fin n) (Fin m) p j)) → P) (hval : ∀ z, wordEval W z = val z)
    (hpsi : ∀ z, (psi (val z)).toAdd
      = ∑ j, (((z (.inr j)).val : ℕ) : ZMod p) * c (fun i => z (.inl i)) j)
    (r : ZMod p) :
    classCount W P psi r = ∑ x : Fin n → Fin 2,
      if ∀ j, c x j = 0 then (if r = 0 then p ^ m else 0) else p ^ (m - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have cast : ∀ v : Fin p, ZMod.finEquiv p v = ((v.val : ℕ) : ZMod p) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    intro v
    exact (ZMod.natCast_zmod_val (show ZMod (k + 1) from v)).symm
  let e : (∀ j, Fin (twoThen (Fin n) (Fin m) p j)) ≃ (Fin n → Fin 2) × (Fin m → ZMod p) :=
    (Equiv.sumPiEquivProdPi fun j => Fin (twoThen (Fin n) (Fin m) p j)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv))
  have step : Nat.card {z // (psi (val z)).toAdd = r}
      = Nat.card {w : (Fin n → Fin 2) × (Fin m → ZMod p) // ∑ j, w.2 j * c w.1 j = r} := by
    refine Nat.card_congr (e.subtypeEquiv fun z => ?_)
    have ex : (e z).1 = fun i => z (.inl i) := rfl
    have ey : ∀ j, (e z).2 j = (((z (.inr j)).val : ℕ) : ZMod p) := fun j => cast _
    rw [hpsi, ex]
    simp only [ey]
  rw [classCount_eq_natCard W P psi r val hval, step,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun (x : Fin n → Fin 2) (y : Fin m → ZMod p) => ∑ j, y j * c x j = r), Nat.card_sigma]
  exact Finset.sum_congr rfl fun x _ => card_linear_fibre (c x) r

lemma classCount_linear_diff (W : List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) p) Γ))
    (P : Subgroup Γ) (psi : P →* Multiplicative (ZMod p)) (c : (Fin n → Fin 2) → Fin m → ZMod p)
    (val : (∀ j, Fin (twoThen (Fin n) (Fin m) p j)) → P) (hval : ∀ z, wordEval W z = val z)
    (hpsi : ∀ z, (psi (val z)).toAdd
      = ∑ j, (((z (.inr j)).val : ℕ) : ZMod p) * c (fun i => z (.inl i)) j) :
    (classCount W P psi 0 : ℤ) - classCount W P psi 1
        = (p : ℤ) ^ m * (Finset.univ.filter fun x : Fin n → Fin 2 => ∀ j, c x j = 0).card ∧
      ∀ r s : ZMod p, r ≠ 0 → s ≠ 0 → classCount W P psi r = classCount W P psi s := by
  classical
  have count := classCount_linear W P psi c val hval hpsi
  constructor
  · rw [count 0, count 1, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : ∀ j, c x j = 0
    · simp only [ite_eq_left h, ite_true, ite_eq_right (one_ne_zero (α := ZMod p))]
      simp
    · simp only [ite_eq_right h]
      simp
  · intro r s hr hs
    rw [count r, count s]
    simp only [ite_eq_right hr, ite_eq_right hs]

end Linear

/-! ### Subcase II-A -/

section Blocks

variable {Γ : Type} [Group Γ]

lemma conj_block_value (a u : Γ) (xa xb xc y : ℕ) :
    a ^ xa * (a ^ xb * (a ^ xc * (a⁻¹ * (u ^ y * (a * (a⁻¹ ^ xc * (a⁻¹ ^ xb * a⁻¹ ^ xa)))))))
      = (a ^ ((xa + xb + xc : ℤ) - 1) * u * (a ^ ((xa + xb + xc : ℤ) - 1))⁻¹) ^ y := by
  have h1 : a ^ ((xa + xb + xc : ℤ) - 1) = a ^ xa * a ^ xb * a ^ xc * a⁻¹ := by
    rw [zpow_sub_one, ← Nat.cast_add, ← Nat.cast_add, zpow_natCast, pow_add, pow_add]
  have h2 : (a ^ ((xa + xb + xc : ℤ) - 1))⁻¹ = a * a⁻¹ ^ xc * a⁻¹ ^ xb * a⁻¹ ^ xa := by
    rw [h1]
    simp only [mul_inv_rev, inv_inv, inv_pow, mul_assoc]
  rw [conj_pow, h2, h1]
  simp only [mul_assoc]

lemma edge_block_value (a u : Γ) (xa xb y : ℕ) :
    a ^ xa * (a ^ xb * (a⁻¹ ^ 2 * (u ^ y * (a ^ 2 * (a⁻¹ ^ xb * a⁻¹ ^ xa)))))
      = (a ^ ((xa + xb : ℤ) - 2) * u * (a ^ ((xa + xb : ℤ) - 2))⁻¹) ^ y := by
  have h1 : a ^ ((xa + xb : ℤ) - 2) = a ^ xa * a ^ xb * a⁻¹ ^ 2 := by
    rw [zpow_sub, ← Nat.cast_add, zpow_natCast, zpow_ofNat, pow_add, inv_pow]
  have h2 : (a ^ ((xa + xb : ℤ) - 2))⁻¹ = a ^ 2 * a⁻¹ ^ xb * a⁻¹ ^ xa := by
    rw [h1]
    simp only [mul_inv_rev, inv_inv, inv_pow, mul_assoc]
  rw [conj_pow, h2, h1]
  simp only [mul_assoc]

end Blocks

lemma card_true_clause (b : Fin 3 → Fin 2) :
    (Finset.univ.filter fun s => finTwoEquiv (b s) = true).card
      = (b 0).val + (b 1).val + (b 2).val := by
  revert b
  decide

lemma card_satisfying {n m : ℕ} (F : OneInThree n m) (good : (Fin n → Fin 2) → Prop)
    [DecidablePred good]
    (h : ∀ x, good x ↔ ∀ j, (x (F.clause j 0)).val + (x (F.clause j 1)).val
      + (x (F.clause j 2)).val = 1) :
    (Finset.univ.filter good).card = F.satCount := by
  unfold OneInThree.satCount
  refine Finset.card_equiv (Equiv.piCongrRight fun _ => finTwoEquiv) fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  refine forall_congr' fun j => ?_
  rw [← card_true_clause fun s => x (F.clause j s)]
  rfl

theorem subcase_II_A_conjugates_proved {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (P : Subgroup Γ) [P.Normal] (psi : P →* Multiplicative (ZMod p)) (a : Γ) (u : P)
    (h0 : conjValue P psi a u 0 = 0) (h1 : conjValue P psi a u 1 ≠ 0)
    (hm1 : conjValue P psi a u (-1) ≠ 0) (h2 : conjValue P psi a u 2 ≠ 0)
    {n m : ℕ} (F : OneInThree n m) :
    (classCount (conjWord F p a u) P psi 0 : ℤ) - classCount (conjWord F p a u) P psi 1 =
        (p : ℤ) ^ m * F.satCount ∧
      ∀ r s : ZMod p, r ≠ 0 → s ≠ 0 →
        classCount (conjWord F p a u) P psi r = classCount (conjWord F p a u) P psi s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let k : (Fin n → Fin 2) → Fin m → ℤ := fun x j =>
    (((x (F.clause j 0)).val : ℤ) + (x (F.clause j 1)).val + (x (F.clause j 2)).val) - 1
  let w : ℤ → P := fun t =>
    ⟨a ^ t * (u : Γ) * (a ^ t)⁻¹, (inferInstance : P.Normal).conj_mem _ u.2 _⟩
  have hw : ∀ t, (psi (w t)).toAdd = conjValue P psi a u t := fun t => rfl
  let g : (∀ j, Fin (twoThen (Fin n) (Fin m) p j)) → Fin m → P := fun z j =>
    w (k (fun i => z (.inl i)) j) ^ (z (.inr j)).val
  have hval : ∀ z, wordEval (conjWord F p a u) z = (((List.finRange m).map (g z)).prod : P) := by
    intro z
    refine flatMap_blocks P _ (g z) z fun j => ?_
    simp only [wordEval_cons, wordEval_nil, powLetter, Letter.eval, mul_one, g, w,
      SubmonoidClass.coe_pow]
    exact conj_block_value a u _ _ _ _
  have hpsi : ∀ z, (psi ((List.finRange m).map (g z)).prod).toAdd
      = ∑ j, (((z (.inr j)).val : ℕ) : ZMod p)
          * conjValue P psi a u (k (fun i => z (.inl i)) j) := by
    intro z
    rw [toAdd_prod_blocks]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, map_pow, toAdd_pow, hw, nsmul_eq_mul]
  have main := classCount_linear_diff (conjWord F p a u) P psi
    (fun x j => conjValue P psi a u (k x j)) _ hval hpsi
  refine ⟨?_, main.2⟩
  rw [main.1]
  congr 2
  refine card_satisfying F _ fun x => forall_congr' fun j => ?_
  have zero : ∀ s : ℕ, s ≤ 3 → (conjValue P psi a u ((s : ℤ) - 1) = 0 ↔ s = 1) := by
    intro s hs
    interval_cases s <;> norm_num [h0, h1, hm1, h2]
  have b0 := (x (F.clause j 0)).isLt
  have b1 := (x (F.clause j 1)).isLt
  have b2 := (x (F.clause j 2)).isLt
  have := zero ((x (F.clause j 0)).val + (x (F.clause j 1)).val + (x (F.clause j 2)).val)
    (by omega)
  push_cast at this
  exact this

theorem subcase_II_A_two_independent_proved {Γ : Type} [Group Γ] [Finite Γ] (P : Subgroup Γ)
    [P.Normal] (psi : P →* Multiplicative (ZMod 2)) (a : Γ) (u : P)
    (h0 : conjValue P psi a u 0 = 1)
    (hm1 : conjValue P psi a u (-1) = 0) (hm2 : conjValue P psi a u (-2) = 0)
    {n m : ℕ} (H : EdgeList n m) :
    (classCount (edgeConjWord H a u) P psi 0 : ℤ) - classCount (edgeConjWord H a u) P psi 1 =
      2 ^ m * indepCount H := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : (Fin n → Fin 2) → Fin m → ℤ := fun x j =>
    (((x (H j).1).val : ℤ) + (x (H j).2).val) - 2
  let w : ℤ → P := fun t =>
    ⟨a ^ t * (u : Γ) * (a ^ t)⁻¹, (inferInstance : P.Normal).conj_mem _ u.2 _⟩
  have hw : ∀ t, (psi (w t)).toAdd = conjValue P psi a u t := fun t => rfl
  let g : (∀ j, Fin (twoThen (Fin n) (Fin m) 2 j)) → Fin m → P := fun z j =>
    w (k (fun i => z (.inl i)) j) ^ (z (.inr j)).val
  have hval : ∀ z, wordEval (edgeConjWord H a u) z = (((List.finRange m).map (g z)).prod : P) := by
    intro z
    refine flatMap_blocks P _ (g z) z fun j => ?_
    simp only [wordEval_cons, wordEval_nil, powLetter, Letter.eval, mul_one, g, w,
      SubmonoidClass.coe_pow]
    exact edge_block_value a u _ _ _
  have hpsi : ∀ z, (psi ((List.finRange m).map (g z)).prod).toAdd
      = ∑ j, (((z (.inr j)).val : ℕ) : ZMod 2)
          * conjValue P psi a u (k (fun i => z (.inl i)) j) := by
    intro z
    rw [toAdd_prod_blocks]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, map_pow, toAdd_pow, hw, nsmul_eq_mul]
  have main := classCount_linear_diff (edgeConjWord H a u) P psi
    (fun x j => conjValue P psi a u (k x j)) _ hval hpsi
  rw [main.1]
  push_cast
  congr 2
  unfold indepCount
  refine Finset.card_equiv (Equiv.piCongrRight fun _ => finTwoEquiv) fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun j => ?_
  have pair : ∀ s t : Fin 2, conjValue P psi a u (((s.val : ℤ) + t.val) - 2) = 0
      ↔ ¬(finTwoEquiv s = true ∧ finTwoEquiv t = true) := by
    intro s t
    fin_cases s <;> fin_cases t <;> norm_num [h0, hm1, hm2, finTwoEquiv]
  exact pair _ _

theorem subcase_II_A_commutators_proved {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p)
    (P : Subgroup Γ) [P.Normal] (psi : P →* Multiplicative (ZMod p)) (a : Γ) (u : P)
    (heig : ∀ t : ℕ, ∃ hmem : ⁅a, (u : Γ) ^ t⁆ ∈ P, (psi ⟨⁅a, (u : Γ) ^ t⁆, hmem⟩).toAdd = t)
    {n m : ℕ} (F : OneInThree n m) :
    (classCount (commutatorWord F p a u) P psi 0 : ℤ) -
          classCount (commutatorWord F p a u) P psi 1 = (p : ℤ) ^ m * F.satCount ∧
      ∀ r s : ZMod p, r ≠ 0 → s ≠ 0 →
        classCount (commutatorWord F p a u) P psi r =
          classCount (commutatorWord F p a u) P psi s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  let cm : Γ → P → P := fun g h =>
    ⟨⁅g, (h : Γ)⁆, by
      rw [commutatorElement_def]
      exact mul_mem ((inferInstance : P.Normal).conj_mem _ h.2 g) (inv_mem h.2)⟩
  have eig : ∀ t : ℕ, (psi (cm a (u ^ t))).toAdd = t := by
    intro t
    obtain ⟨hmem, h⟩ := heig t
    exact h
  have dvd : p ∣ orderOf (u : Γ) := by
    have h := eig (orderOf (u : Γ))
    have one : cm a (u ^ orderOf (u : Γ)) = 1 := by
      apply Subtype.ext
      change ⁅a, (u : Γ) ^ orderOf (u : Γ)⁆ = 1
      rw [pow_orderOf_eq_one, commutatorElement_one_right]
    rw [one, map_one, toAdd_one] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h.symm
  have zero_case : ∀ y : P, (psi (cm 1 y)).toAdd = 0 := by
    intro y
    have one : cm 1 y = 1 := by
      apply Subtype.ext
      change ⁅(1 : Γ), (y : Γ)⁆ = 1
      rw [commutatorElement_one_left]
    rw [one, map_one, toAdd_one]
  have bit : ∀ (x : Fin 2) (t : ℕ), (psi (cm (a ^ x.val) (u ^ t))).toAdd = (x.val : ZMod p) * t := by
    intro x t
    fin_cases x
    · simp [zero_case]
    · simp [eig]
  have neg : ∀ y : ℕ, y < p → (psi (cm a (u ^ y)⁻¹)).toAdd = -(y : ZMod p) := by
    intro y hy
    have le : y ≤ orderOf (u : Γ) :=
      hy.le.trans (Nat.le_of_dvd (orderOf_pos _) dvd)
    have inv : (u ^ y)⁻¹ = u ^ (orderOf (u : Γ) - y) := by
      refine inv_eq_of_mul_eq_one_left ?_
      apply Subtype.ext
      push_cast
      rw [← pow_add, Nat.sub_add_cancel le, pow_orderOf_eq_one]
    rw [inv, eig, Nat.cast_sub le, (ZMod.natCast_eq_zero_iff _ _).mpr dvd, zero_sub]
  let g : (∀ j, Fin (twoThen (Fin n) (Fin m) p j)) → Fin m → P := fun z j =>
    (([0, 1, 2] : List (Fin 3)).map fun s =>
        cm (a ^ (show Fin 2 from z (.inl (F.clause j s))).val) (u ^ (z (.inr j)).val)).prod
      * cm a (u ^ (z (.inr j)).val)⁻¹
  have hval : ∀ z, wordEval (commutatorWord F p a u) z
      = (((List.finRange m).map (g z)).prod : P) := by
    intro z
    refine flatMap_blocks P _ (g z) z fun j => ?_
    have three : List.finRange 3 = [0, 1, 2] := rfl
    simp only [three, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, wordEval_cons, wordEval_nil, powLetter, Letter.eval, mul_one, g, cm,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow, InvMemClass.coe_inv, commutatorElement_def, inv_pow, mul_assoc,
      inv_inv]
  have hpsi : ∀ z, (psi ((List.finRange m).map (g z)).prod).toAdd
      = ∑ j, (((z (.inr j)).val : ℕ) : ZMod p)
          * (((((show Fin 2 from z (.inl (F.clause j 0))).val
              + (show Fin 2 from z (.inl (F.clause j 1))).val
              + (show Fin 2 from z (.inl (F.clause j 2))).val : ℕ)) : ZMod p) - 1) := by
    intro z
    rw [toAdd_prod_blocks]
    refine Finset.sum_congr rfl fun j _ => ?_
    have lt : (z (.inr j)).val < p := (z (.inr j)).isLt
    simp only [g, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
      toAdd_mul, bit, neg _ lt]
    push_cast
    ring
  have main := classCount_linear_diff (commutatorWord F p a u) P psi
    (fun x j => ((((x (F.clause j 0)).val + (x (F.clause j 1)).val
      + (x (F.clause j 2)).val : ℕ)) : ZMod p) - 1) _ hval hpsi
  refine ⟨?_, main.2⟩
  rw [main.1]
  congr 2
  refine card_satisfying F _ fun x => forall_congr' fun j => ?_
  have zero : ∀ s : ℕ, s ≤ 3 → ((s : ZMod p) - 1 = 0 ↔ s = 1) := by
    intro s hs
    rw [sub_eq_zero]
    constructor
    · intro h
      have h' : (s : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h, Nat.cast_one]
      rw [ZMod.natCast_eq_natCast_iff] at h'
      have two : ¬p ∣ 2 := fun d => by
        have := Nat.le_of_dvd two_pos d
        omega
      have one : ¬p ∣ 1 := fun d => by
        have := Nat.le_of_dvd one_pos d
        omega
      interval_cases s
      · exact absurd ((Nat.modEq_iff_dvd' (by omega)).mp h') one
      · rfl
      · exact absurd ((Nat.modEq_iff_dvd' (by omega)).mp h'.symm) one
      · exact absurd ((Nat.modEq_iff_dvd' (by omega)).mp h'.symm) two
    · rintro rfl
      exact Nat.cast_one
  have b0 := (x (F.clause j 0)).isLt
  have b1 := (x (F.clause j 1)).isLt
  have b2 := (x (F.clause j 2)).isLt
  exact zero _ (by omega)

end GroupMatching
