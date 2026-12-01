/-
Quadratic Gauss sums: Dickson's evaluation over F_2 and the three elimination steps for the
Z_4-quadratic sums.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Algebra
public import Mathlib

@[expose] public section

namespace GroupMatching

open Quad2

/-! ### Dickson -/

/-- The additive character of `F_2` with values `±1`. -/
def sign (x : ZMod 2) : ℤ := (-1) ^ x.val

lemma sign_add (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
  revert x y; decide

lemma sign_zero : sign 0 = 1 := rfl

lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) : sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add, ih]

lemma two_zmod : (2 : ZMod 2) = 0 := rfl

section

variable {k : ℕ} (q : Quad2 k)

lemma polar_formula (u v : Fin k → ZMod 2) :
    q.polar u v = ∑ i, ∑ j, q.quad i j * (u i * v j + v i * u j) := by
  have expand : ∑ i, ∑ j, q.quad i j * (u i + v i) * (u j + v j)
      = (∑ i, ∑ j, q.quad i j * u i * u j) + (∑ i, ∑ j, q.quad i j * v i * v j)
        + ∑ i, ∑ j, q.quad i j * (u i * v j + v i * u j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have linear : ∑ i, q.lin i * (u i + v i) = (∑ i, q.lin i * u i) + ∑ i, q.lin i * v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold Quad2.polar Quad2.eval
  simp only [Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [expand, linear]
  linear_combination (2 * q.const + (∑ i, q.lin i * u i) + (∑ i, q.lin i * v i)
    + (∑ i, ∑ j, q.quad i j * u i * u j) + ∑ i, ∑ j, q.quad i j * v i * v j) * two_zmod

lemma polar_comm (u v : Fin k → ZMod 2) : q.polar u v = q.polar v u := by
  rw [polar_formula, polar_formula]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma polar_self (u : Fin k → ZMod 2) : q.polar u u = 0 := by
  rw [polar_formula]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  linear_combination (q.quad i j * u i * u j) * two_zmod

lemma polar_add_left (u v w : Fin k → ZMod 2) : q.polar (u + v) w = q.polar u w + q.polar v w := by
  simp only [polar_formula, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma polar_smul_left (c : ZMod 2) (u w : Fin k → ZMod 2) : q.polar (c • u) w = c * q.polar u w := by
  simp only [polar_formula, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The polar form as a bilinear map. -/
def polarForm : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) q.polar (polar_add_left q) (polar_smul_left q)
    (fun u v w => by rw [polar_comm, polar_add_left, polar_comm q v, polar_comm q w])
    (fun c u w => by rw [polar_comm, polar_smul_left, polar_comm, smul_eq_mul])

lemma polarForm_apply (u v : Fin k → ZMod 2) : polarForm q u v = q.polar u v := rfl

/-- The value relative to `q 0`. -/
def rel (u : Fin k → ZMod 2) : ZMod 2 := q.eval u + q.eval 0

lemma rel_add (u v : Fin k → ZMod 2) : rel q (u + v) = rel q u + rel q v + q.polar u v := by
  unfold rel Quad2.polar
  linear_combination (-(q.eval u + q.eval v + q.eval 0)) * two_zmod

lemma rel_zero : rel q 0 = 0 := by
  unfold rel; linear_combination (q.eval 0) * two_zmod

lemma rel_smul (c : ZMod 2) (u : Fin k → ZMod 2) : rel q (c • u) = c * rel q u := by
  have : c = 0 ∨ c = 1 := by revert c; decide
  rcases this with rfl | rfl
  · rw [zero_smul, rel_zero, zero_mul]
  · rw [one_smul, one_mul]

lemma eval_eq_rel (u : Fin k → ZMod 2) : q.eval u = q.eval 0 + rel q u := by
  unfold rel; linear_combination (-(q.eval 0)) * two_zmod

/-- Values of `rel` add over pairwise orthogonal vectors. -/
lemma rel_sum {r : ℕ} (w : Fin r → (Fin k → ZMod 2)) (h : ∀ i j, i ≠ j → q.polar (w i) (w j) = 0)
    (s : Finset (Fin r)) : rel q (∑ j ∈ s, w j) = ∑ j ∈ s, rel q (w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel_zero]
  | insert a s ha ih =>
    have orth : q.polar (w a) (∑ j ∈ s, w j) = 0 := by
      rw [← polarForm_apply, map_sum]
      exact Finset.sum_eq_zero fun j hj => h a j fun e => ha (e ▸ hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rel_add, ih, orth, add_zero]

/-- A subspace on which the polar form is non-degenerate has a symplectic basis. -/
lemma exists_symplectic_basis (W : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hW : ∀ w ∈ W, (∀ x ∈ W, q.polar w x = 0) → w = 0) :
    ∃ (r : ℕ) (e f : Fin r → (Fin k → ZMod 2)),
      (∀ i, e i ∈ W) ∧ (∀ i, f i ∈ W) ∧
      (∀ i j, q.polar (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, q.polar (e i) (e j) = 0) ∧ (∀ i j, q.polar (f i) (f j) = 0) ∧
      W ≤ Submodule.span (ZMod 2) (Set.range e ∪ Set.range f) ∧
      Module.finrank (ZMod 2) W = 2 * r := by
  induction hn : Module.finrank (ZMod 2) W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hbot : W = ⊥
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, by rw [hbot]; exact bot_le, ?_⟩
      rw [← hn, hbot, finrank_bot]
    obtain ⟨a, haW, ha0⟩ := (Submodule.ne_bot_iff W).mp hbot
    obtain ⟨b, hbW, hab⟩ : ∃ b ∈ W, q.polar a b = 1 := by
      by_contra hall
      push Not at hall
      refine ha0 (hW a haW fun x hx => ?_)
      have : ∀ c : ZMod 2, c ≠ 1 → c = 0 := by decide
      exact this _ (hall x hx)
    have hba : q.polar b a = 1 := by rw [polar_comm, hab]
    set W' : Submodule (ZMod 2) (Fin k → ZMod 2) :=
      W ⊓ LinearMap.ker (polarForm q a) ⊓ LinearMap.ker (polarForm q b) with hW'
    have memW' : ∀ w, w ∈ W' ↔ w ∈ W ∧ q.polar a w = 0 ∧ q.polar b w = 0 := by
      intro w
      simp [hW', Submodule.mem_inf, LinearMap.mem_ker, polarForm_apply, and_assoc]
    -- projection onto `W'`
    have proj : ∀ w ∈ W, w + q.polar b w • a + q.polar a w • b ∈ W' := by
      intro w hw
      rw [memW']
      refine ⟨add_mem (add_mem hw (W.smul_mem _ haW)) (W.smul_mem _ hbW), ?_, ?_⟩
      · rw [← polarForm_apply, map_add, map_add, map_smul, map_smul]
        simp only [polarForm_apply, polar_self, hab, smul_eq_mul, mul_zero, add_zero, mul_one]
        linear_combination (q.polar a w) * two_zmod
      · rw [← polarForm_apply, map_add, map_add, map_smul, map_smul]
        simp only [polarForm_apply, polar_self, hba, smul_eq_mul, mul_zero, add_zero, mul_one]
        linear_combination (q.polar b w) * two_zmod
    have split : ∀ w : Fin k → ZMod 2,
        w = (w + q.polar b w • a + q.polar a w • b) + q.polar b w • a + q.polar a w • b := by
      intro w
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(q.polar b w * a i + q.polar a w * b i)) * two_zmod
    have hW'nd : ∀ w ∈ W', (∀ x ∈ W', q.polar w x = 0) → w = 0 := by
      intro w hw horth
      obtain ⟨hwW, hwa, hwb⟩ := (memW' w).mp hw
      refine hW w hwW fun x hx => ?_
      rw [split x, ← polarForm_apply, map_add, map_add, map_smul, map_smul]
      simp only [polarForm_apply, horth _ (proj x hx), polar_comm q w a, polar_comm q w b, hwa, hwb,
        smul_zero, add_zero]
    have hsup : W = W' ⊔ Submodule.span (ZMod 2) {a, b} := by
      refine le_antisymm (fun w hw => ?_) (sup_le (fun w hw => ((memW' w).mp hw).1) ?_)
      · rw [split w]
        refine add_mem (add_mem (Submodule.mem_sup_left (proj w hw)) ?_) ?_
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [Submodule.span_le]
        rintro w (rfl | rfl)
        · exact haW
        · exact hbW
    have hind : LinearIndependent (ZMod 2) ![a, b] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have h1 := congrArg (polarForm q a) hc
      have h2 := congrArg (polarForm q b) hc
      simp only [map_add, map_smul, polarForm_apply, polar_self, hab, hba, smul_eq_mul, mul_zero,
        add_zero, zero_add, mul_one, map_zero] at h1 h2
      intro i
      fin_cases i
      · exact h2
      · exact h1
    have hrank2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (Fin k → ZMod 2))) = 2 := by
      have h := finrank_span_eq_card hind
      rw [Fintype.card_fin] at h
      have hr : Set.range ![a, b] = {a, b} := by
        simp [Matrix.range_cons, Set.pair_comm]
      rwa [hr] at h
    have hdisj : W' ⊓ Submodule.span (ZMod 2) {a, b} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro w ⟨hw, hspan⟩
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hspan
      obtain ⟨-, h1, h2⟩ := (memW' _).mp hw
      rw [← polarForm_apply, map_add, map_smul, map_smul] at h1 h2
      simp only [polarForm_apply, polar_self, hab, hba, smul_eq_mul, mul_zero, add_zero, zero_add,
        mul_one] at h1 h2
      rw [h1, h2, zero_smul, zero_smul, add_zero]
    have hdim : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W' + 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W' (Submodule.span (ZMod 2) {a, b})
      rw [hdisj, finrank_bot, add_zero, ← hsup, hrank2] at h
      exact h
    obtain ⟨r, e, f, heW, hfW, hef, hee, hff, hspan, hrank⟩ :=
      ih (Module.finrank (ZMod 2) W') (by omega) W' hW'nd rfl
    refine ⟨r + 1, Fin.cons a e, Fin.cons b f, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · intro i
      refine Fin.cases haW (fun j => ?_) i
      rw [Fin.cons_succ]; exact ((memW' _).mp (heW j)).1
    · intro i
      refine Fin.cases hbW (fun j => ?_) i
      rw [Fin.cons_succ]; exact ((memW' _).mp (hfW j)).1
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hab
      · simp [((memW' _).mp (hfW j)).2.1, (Fin.succ_ne_zero j).symm]
      · rw [Fin.cons_succ, Fin.cons_zero, polar_comm, ((memW' _).mp (heW i)).2.2,
          ite_eq_right (Fin.succ_ne_zero i)]
      · simp [hef, Fin.succ_inj]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using polar_self q a
      · simpa using ((memW' _).mp (heW j)).2.1
      · rw [Fin.cons_succ, Fin.cons_zero, polar_comm]; exact ((memW' _).mp (heW i)).2.1
      · simpa using hee i j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using polar_self q b
      · simpa using ((memW' _).mp (hfW j)).2.2
      · rw [Fin.cons_succ, Fin.cons_zero, polar_comm]; exact ((memW' _).mp (hfW i)).2.2
      · simpa using hff i j
    · refine hsup.le.trans (sup_le (hspan.trans (Submodule.span_mono ?_)) ?_)
      · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact Or.inl ⟨i.succ, by simp⟩
        · exact Or.inr ⟨i.succ, by simp⟩
      · refine Submodule.span_mono ?_
        rintro x (rfl | rfl)
        · exact Or.inl ⟨0, by simp⟩
        · exact Or.inr ⟨0, by simp⟩

end

theorem sec_4_dickson_proved {k : ℕ} (q : Quad2 k) (R : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hR : ∀ u, u ∈ R ↔ ∀ v, q.polar u v = 0) :
    ((∃ v ∈ R, q.eval v ≠ q.eval 0) → q.gaussSum = 0) ∧
      ((∀ v ∈ R, q.eval v = q.eval 0) →
        (∃ (r : ℕ) (e f : Fin r → (Fin k → ZMod 2)), q.IsSymplecticComplement R r e f) ∧
          ∀ (r : ℕ) (e f : Fin r → (Fin k → ZMod 2)), q.IsSymplecticComplement R r e f →
            q.gaussSum = (-1) ^ (q.eval 0 +
              ∑ j, (q.eval (e j) + q.eval 0) * (q.eval (f j) + q.eval 0)).val * 2 ^ (k - r)) := by
  classical
  have gauss : q.gaussSum = ∑ y, sign (q.eval y) := rfl
  constructor
  · rintro ⟨v, hv, hne⟩
    have shift : ∀ y, q.eval (y + v) = q.eval y + 1 := by
      intro y
      have h1 : rel q v = 1 := by
        have : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
        exact this _ _ hne
      have h2 : q.polar y v = 0 := by rw [polar_comm]; exact (hR v).mp hv y
      rw [eval_eq_rel q (y + v), rel_add, h1, h2, add_zero, eval_eq_rel q y, add_assoc]
    have neg : q.gaussSum = -q.gaussSum := by
      conv_lhs => rw [gauss, ← Equiv.sum_comp (Equiv.addRight v)]
      rw [gauss, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Equiv.coe_addRight, shift, sign_add]
      have : sign 1 = -1 := rfl
      rw [this, mul_neg_one]
    omega
  · intro hconst
    constructor
    · obtain ⟨W, hW⟩ := Submodule.exists_isCompl R
      have hnd : ∀ w ∈ W, (∀ x ∈ W, q.polar w x = 0) → w = 0 := by
        intro w hw horth
        have hwR : w ∈ R := by
          refine (hR w).mpr fun x => ?_
          have : x ∈ R ⊔ W := by rw [hW.sup_eq_top]; trivial
          obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp this
          rw [polar_comm, polar_add_left, (hR s).mp hs w, zero_add, polar_comm]
          exact horth t ht
        exact Submodule.disjoint_def.mp hW.disjoint w hwR hw
      obtain ⟨r, e, f, -, -, hef, hee, hff, hspan, hrank⟩ := exists_symplectic_basis q W hnd
      refine ⟨r, e, f, hef, hee, hff, ?_, ?_⟩
      · refine top_le_iff.mp ?_
        rw [← hW.sup_eq_top]
        exact sup_le_sup_left hspan R
      · have h := Submodule.finrank_add_eq_of_isCompl hW
        rw [Module.finrank_fin_fun] at h
        omega
    · rintro r e f ⟨hef, hee, hff, hsup, hdim⟩
      set w : (Fin r → ZMod 2) × (Fin r → ZMod 2) → (Fin r → (Fin k → ZMod 2)) :=
        fun c j => c.1 j • e j + c.2 j • f j with hw
      set Φ : R × ((Fin r → ZMod 2) × (Fin r → ZMod 2)) → (Fin k → ZMod 2) :=
        fun c => c.1.1 + ∑ j, w c.2 j with hΦ
      have hsurj : Function.Surjective Φ := by
        intro y
        have : y ∈ R ⊔ Submodule.span (ZMod 2) (Set.range e ∪ Set.range f) := by
          rw [hsup]; trivial
        obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp this
        rw [Submodule.span_union] at ht
        obtain ⟨t1, ht1, t2, ht2, rfl⟩ := Submodule.mem_sup.mp ht
        obtain ⟨c1, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp ht1
        obtain ⟨c2, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp ht2
        exact ⟨(⟨s, hs⟩, (c1, c2)), by simp [hΦ, hw, Finset.sum_add_distrib]⟩
      have hcardR : Fintype.card R = 2 ^ Module.finrank (ZMod 2) R := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      have hbij : Function.Bijective Φ := by
        refine (Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hsurj, ?_⟩
        rw [Fintype.card_prod, Fintype.card_prod, hcardR, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, ← pow_add,
          ← two_mul, ← hdim]
      have orth : ∀ (c : (Fin r → ZMod 2) × (Fin r → ZMod 2)) (i j : Fin r), i ≠ j →
          q.polar (w c i) (w c j) = 0 := by
        intro c i j hij
        have hfe : q.polar (f i) (e j) = 0 := by rw [polar_comm, hef, ite_eq_right hij.symm]
        rw [← polarForm_apply]
        simp only [hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, polarForm_apply,
          hee, hff, hef, ite_eq_right hij, hfe, smul_zero, add_zero]
      have value : ∀ c, q.eval (Φ c) = q.eval 0 + ∑ j, (c.2.1 j * rel q (e j)
          + c.2.2 j * rel q (f j) + c.2.1 j * c.2.2 j) := by
        intro c
        have h1 : rel q c.1.1 = 0 := by
          unfold rel
          rw [hconst _ c.1.2]
          linear_combination (q.eval 0) * two_zmod
        have h2 : q.polar c.1.1 (∑ j, w c.2 j) = 0 := (hR _).mp c.1.2 _
        have h3 : ∀ j, rel q (w c.2 j) = c.2.1 j * rel q (e j) + c.2.2 j * rel q (f j)
            + c.2.1 j * c.2.2 j := by
          intro j
          have hp : q.polar (c.2.1 j • e j) (c.2.2 j • f j) = c.2.1 j * c.2.2 j := by
            rw [← polarForm_apply]
            simp only [map_smul, LinearMap.smul_apply, polarForm_apply, hef, ite_true, smul_eq_mul,
              mul_one]
            ring
          simp only [hw]
          rw [rel_add, rel_smul, rel_smul, hp]
        rw [eval_eq_rel q (Φ c)]
        simp only [hΦ]
        rw [rel_add, h1, h2, zero_add, add_zero, rel_sum q (w c.2) (orth c.2)]
        simp only [h3]
      have pair : ∀ a b : ZMod 2, ∑ x : ZMod 2, ∑ z : ZMod 2, sign (x * a + z * b + x * z)
          = 2 * sign (a * b) := by decide
      have total : q.gaussSum = (Fintype.card R : ℤ) * (sign (q.eval 0)
          * ∏ j : Fin r, (2 * sign (rel q (e j) * rel q (f j)))) := by
        rw [gauss, ← Equiv.sum_comp (Equiv.ofBijective Φ hbij), Fintype.sum_prod_type]
        simp only [Equiv.ofBijective_apply, value, sign_add (q.eval 0), sign_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        congr 2
        have e1 : ∀ j : Fin r, 2 * sign (rel q (e j) * rel q (f j))
            = ∑ c : ZMod 2 × ZMod 2, sign (c.1 * rel q (e j) + c.2 * rel q (f j) + c.1 * c.2) := by
          intro j
          rw [Fintype.sum_prod_type, pair]
        simp only [e1]
        rw [Fintype.prod_sum]
        exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => ZMod 2)
          (fun _ => ZMod 2)) _ _ fun c => rfl).symm
      have hk : k - r = Module.finrank (ZMod 2) R + r := by omega
      rw [total, hcardR, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← sign_sum, hk, pow_add]
      change _ = sign (q.eval 0 + ∑ j, rel q (e j) * rel q (f j)) * _
      rw [sign_add]
      push_cast
      ring

/-! ### Z_4-quadratic sums -/

/-- The character `k ↦ i^k` of `ℤ/4`. -/
noncomputable def chi4 (x : ZMod 4) : ℂ := Complex.I ^ x.val

lemma I_pow_mod (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma chi4_natCast (n : ℕ) : chi4 (n : ZMod 4) = Complex.I ^ n := by
  rw [chi4, ZMod.val_natCast, ← I_pow_mod]

lemma chi4_add (x y : ZMod 4) : chi4 (x + y) = chi4 x * chi4 y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add, chi4_natCast,
    chi4_natCast, chi4_natCast, pow_add]

lemma chi4_zero : chi4 0 = 1 := by simp [chi4]

lemma chi4_one : chi4 1 = Complex.I := by
  have : (1 : ZMod 4).val = 1 := rfl
  rw [chi4, this, pow_one]

lemma chi4_two : chi4 2 = -1 := by
  have : (2 : ZMod 4).val = 2 := rfl
  rw [chi4, this, Complex.I_sq]

lemma chi4_three : chi4 3 = -Complex.I := by
  have : (3 : ZMod 4).val = 3 := rfl
  rw [chi4, this, pow_succ, Complex.I_sq, neg_one_mul]

lemma chi4_table (x : ZMod 4) :
    chi4 x = if x = 0 then 1 else if x = 1 then Complex.I else if x = 2 then -1 else -Complex.I := by
  have all : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases all x with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl, chi4_zero]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, chi4_one]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, chi4_two]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), chi4_three]

/-- `2 x` as an element of `ℤ/4`, for a bit `x`. -/
def dbl (x : ZMod 2) : ZMod 4 := 2 * (x.val : ZMod 4)

/-- A bit as an element of `ℤ/4`. -/
def lift4 (x : ZMod 2) : ZMod 4 := (x.val : ZMod 4)

/-- A Boolean as an element of `ℤ/4`. -/
def bit4 (b : Bool) : ZMod 4 := if b then 1 else 0

lemma dbl_add (x y : ZMod 2) : dbl (x + y) = dbl x + dbl y := by revert x y; decide
lemma dbl_mul (x y : ZMod 2) : dbl (x * y) = 2 * lift4 x * lift4 y := by revert x y; decide
lemma dbl_eq (x : ZMod 2) : dbl x = 2 * lift4 x := rfl
lemma lift4_add (x y : ZMod 2) : lift4 (x + y) = lift4 x + lift4 y - 2 * lift4 x * lift4 y := by
  revert x y; decide
lemma lift4_mul (x y : ZMod 2) : lift4 (x * y) = lift4 x * lift4 y := by revert x y; decide
lemma lift4_idem (x : ZMod 2) : lift4 x * lift4 x = lift4 x := by revert x; decide
lemma bit4_idem (b : Bool) : bit4 b * bit4 b = bit4 b := by cases b <;> decide
lemma lift4_zero : lift4 0 = 0 := rfl

section

variable {V : Type} [Fintype V]

/-- The exponent in `ℤ/4`. -/
def phase (M : V → V → ZMod 2) (a : V → ZMod 4) (y : V → Bool) : ZMod 4 :=
  (∑ u, ∑ v, lift4 (M u v) * bit4 (y u) * bit4 (y v)) + ∑ u, a u * bit4 (y u)

lemma z4Sum_eq [DecidableEq V] (M : V → V → ZMod 2) (a : V → ZMod 4) :
    z4Sum M a = ∑ y : V → Bool, chi4 (phase M a y) := by
  unfold z4Sum
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← chi4_natCast]
  congr 1
  have hb : ∀ b : Bool, ((b.toNat : ℕ) : ZMod 4) = bit4 b := by intro b; cases b <;> rfl
  unfold z4Exponent phase lift4
  push_cast [hb, ZMod.natCast_zmod_val]
  rfl

/-- Ordered pairs of a symmetric function with zero diagonal come in twos. -/
lemma sum_sum_two_mul_symm (F : V → V → ZMod 4) (hsymm : ∀ u v, F u v = F v u)
    (hdiag : ∀ u, F u u = 0) : ∑ u, ∑ v, 2 * F u v = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun c _ => c.swap) (fun c _ => ?_) (fun c _ hne h => ?_)
    (fun c _ => Finset.mem_univ _) (fun c _ => Prod.swap_swap c)
  · change 2 * F c.1 c.2 + 2 * F c.2 c.1 = 0
    rw [hsymm c.2 c.1]
    have four : (4 : ZMod 4) = 0 := rfl
    linear_combination (F c.1 c.2) * four
  · have hc : c.2 = c.1 := congrArg Prod.fst h
    exact hne (by rw [hc, hdiag, mul_zero])

end

theorem lem_5_2_case_linear_proved {V : Type} [Fintype V] [DecidableEq V] (a : V → ZMod 4)
    (heven : ∀ v, a v = 0 ∨ a v = 2) :
    z4Sum (fun _ _ => 0) a = if ∃ v, a v = 2 then 0 else 2 ^ Fintype.card V := by
  have factor : z4Sum (fun _ _ => (0 : ZMod 2)) a = ∏ v, (1 + chi4 (a v)) := by
    rw [z4Sum_eq]
    have e1 : ∀ v, 1 + chi4 (a v) = ∑ b : Bool, chi4 (a v * bit4 b) := by
      intro v
      rw [Fintype.sum_bool]
      simp [bit4, chi4_zero, add_comm]
    simp only [e1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp : phase (fun _ _ => 0) a y = ∑ v, a v * bit4 (y v) := by
      simp [phase, lift4_zero]
    have prod : ∀ s : Finset V, chi4 (∑ v ∈ s, a v * bit4 (y v)) = ∏ v ∈ s, chi4 (a v * bit4 (y v)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [chi4_zero]
      | insert w s hw ih => rw [Finset.sum_insert hw, Finset.prod_insert hw, chi4_add, ih]
    rw [hp, prod]
  rw [factor]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hv, chi4_two, add_neg_cancel])
  · push Not at h
    have : ∀ v, 1 + chi4 (a v) = 2 := by
      intro v
      rw [(heven v).resolve_right (h v), chi4_zero, one_add_one_eq_two]
    simp only [this, Finset.prod_const, Finset.card_univ]

theorem lem_5_2_case_odd_proved {V : Type} [Fintype V] [DecidableEq V] (M : V → V → ZMod 2)
    (a : V → ZMod 4) (hsymm : ∀ u v, M u v = M v u) (hdiag : ∀ u, M u u = 0) (u : V)
    (hu : a u = 1 ∨ a u = 3) :
    z4Sum M a = (1 + Complex.I ^ (a u).val) *
      z4Sum (V := {v : V // v ≠ u})
        (fun v w => M v.1 w.1 + if v ≠ w then M u v.1 * M u w.1 else 0)
        (fun v => a v.1 + if M u v.1 = 1 then a u + 2 else 0) := by
  have hI : Complex.I ^ (a u).val = chi4 (a u) := rfl
  rw [hI, z4Sum_eq, z4Sum_eq, ← Equiv.sum_comp (Equiv.funSplitAt u Bool).symm,
    Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  set full : Bool → V → Bool := fun b => (Equiv.funSplitAt u Bool).symm (b, y) with hfull
  have at_u : ∀ b, full b u = b := by intro b; simp [hfull, Equiv.funSplitAt_symm_apply]
  have off : ∀ b (v : {v : V // v ≠ u}), full b v.1 = y v := by
    intro b v; simp [hfull, Equiv.funSplitAt_symm_apply, v.2]
  change ∑ b : Bool, chi4 (phase M a (full b)) = _
  set N : {v : V // v ≠ u} → {v : V // v ≠ u} → ZMod 2 := fun v w => M v.1 w.1 with hN
  set P : {v : V // v ≠ u} → {v : V // v ≠ u} → ZMod 2 :=
    fun v w => if v ≠ w then M u v.1 * M u w.1 else 0 with hP
  set t : {v : V // v ≠ u} → ZMod 4 := fun v => lift4 (M u v.1) * bit4 (y v) with ht
  set n : ZMod 4 := ∑ v, t v with hn
  set rest : ZMod 4 := phase N (fun v => a v.1) y with hrest
  have tidem : ∀ v, t v * t v = t v := by
    intro v
    simp only [ht]
    rw [mul_mul_mul_comm, lift4_idem, bit4_idem]
  -- splitting the exponent at `u`
  have split : ∀ b, phase M a (full b) = rest + bit4 b * (a u + 2 * n) := by
    intro b
    have lin : ∑ v, a v * bit4 (full b v)
        = a u * bit4 b + ∑ v : {v : V // v ≠ u}, a v.1 * bit4 (y v) := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ u, at_u]
      simp only [off]
    have inner : ∀ w, ∑ v, lift4 (M w v) * bit4 (full b w) * bit4 (full b v)
        = lift4 (M w u) * bit4 (full b w) * bit4 b
          + ∑ v : {v : V // v ≠ u}, lift4 (M w v.1) * bit4 (full b w) * bit4 (y v) := by
      intro w
      rw [Fintype.sum_eq_add_sum_subtype_ne _ u, at_u]
      simp only [off]
    have quad : ∑ w, ∑ v, lift4 (M w v) * bit4 (full b w) * bit4 (full b v)
        = (∑ v : {v : V // v ≠ u}, ∑ w : {v : V // v ≠ u},
            lift4 (N v w) * bit4 (y v) * bit4 (y w)) + bit4 b * (2 * n) := by
      simp only [inner]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ u, at_u]
      simp only [off, hdiag, lift4_zero, zero_mul, zero_add, Finset.sum_add_distrib]
      have e1 : ∑ v : {v : V // v ≠ u}, lift4 (M u v.1) * bit4 b * bit4 (y v) = bit4 b * n := by
        rw [hn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by simp only [ht]; ring
      have e2 : ∑ v : {v : V // v ≠ u}, lift4 (M v.1 u) * bit4 (y v) * bit4 b = bit4 b * n := by
        rw [hn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by simp only [ht]; rw [hsymm v.1 u]; ring
      rw [e1, e2, hN]
      ring
    unfold phase at hrest ⊢
    rw [quad, lin, hrest]
    ring
  -- the exponent on the remaining variables
  have new : phase (fun v w => N v w + P v w) (fun v => a v.1 + if M u v.1 = 1 then a u + 2 else 0) y
      = rest + (n * n + n * (a u + 1)) := by
    have symmN : ∀ v w, N v w = N w v := fun v w => hsymm _ _
    have symmP : ∀ v w, P v w = P w v := by
      intro v w
      simp only [hP, ne_comm, mul_comm]
    have diagP : ∀ v, P v v = 0 := by intro v; simp [hP]
    have quad : ∑ v, ∑ w, lift4 (N v w + P v w) * bit4 (y v) * bit4 (y w)
        = (∑ v, ∑ w, lift4 (N v w) * bit4 (y v) * bit4 (y w))
          + ∑ v, ∑ w, lift4 (P v w) * bit4 (y v) * bit4 (y w) := by
      have zero := sum_sum_two_mul_symm
        (fun v w => lift4 (N v w) * lift4 (P v w) * bit4 (y v) * bit4 (y w))
        (fun v w => by rw [symmN v w, symmP v w]; ring)
        (fun v => by rw [diagP, lift4_zero]; ring)
      have e : ∀ v w, lift4 (N v w + P v w) * bit4 (y v) * bit4 (y w)
          = lift4 (N v w) * bit4 (y v) * bit4 (y w) + lift4 (P v w) * bit4 (y v) * bit4 (y w)
            - 2 * (lift4 (N v w) * lift4 (P v w) * bit4 (y v) * bit4 (y w)) := by
        intro v w
        rw [lift4_add]; ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [zero, sub_zero]
    have cross : ∑ v, ∑ w, lift4 (P v w) * bit4 (y v) * bit4 (y w) = n * n - n := by
      have e : ∀ v w, lift4 (P v w) * bit4 (y v) * bit4 (y w)
          = t v * t w - if v = w then t v else 0 := by
        intro v w
        by_cases h : v = w
        · subst h
          rw [diagP, lift4_zero, ite_eq_left rfl, tidem]; ring
        · rw [ite_eq_right h, sub_zero]
          simp only [hP, ite_eq_left (show v ≠ w from h), lift4_mul, ht]
          ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul_sum]
    have lin : ∑ v : {v : V // v ≠ u}, (a v.1 + if M u v.1 = 1 then a u + 2 else 0) * bit4 (y v)
        = (∑ v : {v : V // v ≠ u}, a v.1 * bit4 (y v)) + n * (a u + 2) := by
      have e : ∀ v : {v : V // v ≠ u}, (if M u v.1 = 1 then a u + 2 else 0) * bit4 (y v)
          = t v * (a u + 2) := by
        intro v
        have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases two (M u v.1) with h | h
        · rw [ite_eq_right (by rw [h]; decide)]
          simp only [ht, h, lift4_zero]; ring
        · rw [ite_eq_left h]
          have l1 : lift4 1 = 1 := rfl
          simp only [ht, h, l1]; ring
      simp only [add_mul, Finset.sum_add_distrib, e]
      rw [hn, Finset.sum_mul]
    unfold phase at hrest ⊢
    rw [quad, cross, lin, hrest]
    ring
  have key : ∀ c m : ZMod 4, c = 1 ∨ c = 3 →
      1 + chi4 (c + 2 * m) = (1 + chi4 c) * chi4 (m * m + m * (c + 1)) := by
    intro c m hc
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
    rcases hc with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;>
      simp +decide only [chi4_table, ite_true, ite_false] <;> norm_num [Complex.ext_iff]
  rw [new]
  rw [Fintype.sum_bool]
  simp only [split]
  have b1 : bit4 true = 1 := rfl
  have b0 : bit4 false = 0 := rfl
  rw [b1, b0, one_mul, zero_mul, add_zero, add_comm, chi4_add rest, chi4_add rest]
  have := key (a u) n hu
  linear_combination (chi4 rest) * this

theorem lem_5_2_case_edge_proved {V : Type} [Fintype V] [DecidableEq V] (M : V → V → ZMod 2)
    (b : V → ZMod 2) (hsymm : ∀ u v, M u v = M v u) (hdiag : ∀ u, M u u = 0) (u v : V)
    (huv : M u v = 1) :
    z4Sum M (fun w => 2 * ((b w).val : ZMod 4)) = 2 * (-1) ^ (b u * b v).val *
      z4Sum (V := {w : V // w ≠ u ∧ w ≠ v})
        (fun w x => M w.1 x.1 +
          if w ≠ x then M u w.1 * M v x.1 + M u x.1 * M v w.1 else 0)
        (fun w => 2 * ((b w.1 + b u * M v w.1 + b v * M u w.1 + M u w.1 * M v w.1).val :
          ZMod 4)) := by
  have hne : u ≠ v := by
    rintro rfl
    rw [hdiag] at huv
    exact zero_ne_one huv
  -- split off the two variables
  have sum3 : ∀ g : V → ZMod 4, ∑ w, g w = g u + g v + ∑ w : {w : V // w ≠ u ∧ w ≠ v}, g w.1 := by
    intro g
    have h1 : ∑ w : {w : V // w ≠ u ∧ w ≠ v}, g w.1 = ∑ w ∈ (Finset.univ.erase u).erase v, g w := by
      refine (Finset.sum_subtype _ (fun w => ?_) g).symm
      simp [and_comm]
    have h2 : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [h1, add_assoc, Finset.add_sum_erase _ g h2, Finset.add_sum_erase _ g (Finset.mem_univ u)]
  let split3 : (V → Bool) ≃ (Bool × Bool) × ({w : V // w ≠ u ∧ w ≠ v} → Bool) :=
    { toFun := fun y => ((y u, y v), fun w => y w.1)
      invFun := fun c w => if h1 : w = u then c.1.1 else if h2 : w = v then c.1.2
        else c.2 ⟨w, h1, h2⟩
      left_inv := fun y => by
        funext w
        by_cases h1 : w = u
        · simp [h1]
        by_cases h2 : w = v
        · simp [h2, hne.symm]
        simp [h1, h2]
      right_inv := fun c => by
        obtain ⟨⟨α, β⟩, y⟩ := c
        refine Prod.ext (Prod.ext (by simp) (by simp [hne.symm])) (funext fun w => ?_)
        simp [w.2.1, w.2.2] }
  have hsgn : ((-1 : ℂ)) ^ (b u * b v).val = chi4 (dbl (b u * b v)) := by
    have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases two (b u * b v) with h | h
    · rw [h]
      have : dbl 0 = 0 := rfl
      rw [this, chi4_zero, ZMod.val_zero, pow_zero]
    · rw [h]
      have : dbl 1 = 2 := rfl
      have v1 : (1 : ZMod 2).val = 1 := rfl
      rw [this, chi4_two, v1, pow_one]
  change z4Sum M (fun w => dbl (b w)) = 2 * (-1) ^ (b u * b v).val *
    z4Sum (fun w x : {w : V // w ≠ u ∧ w ≠ v} => M w.1 x.1 +
      if w ≠ x then M u w.1 * M v x.1 + M u x.1 * M v w.1 else 0)
      (fun w => dbl (b w.1 + b u * M v w.1 + b v * M u w.1 + M u w.1 * M v w.1))
  rw [hsgn, z4Sum_eq, z4Sum_eq, ← Equiv.sum_comp split3.symm, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  set full : Bool × Bool → V → Bool := fun c => split3.symm (c, y) with hfull
  have at_u : ∀ c, full c u = c.1 := fun c => by simp [hfull, split3]
  have at_v : ∀ c, full c v = c.2 := fun c => by simp [hfull, split3, hne.symm]
  have off : ∀ c (w : {w : V // w ≠ u ∧ w ≠ v}), full c w.1 = y w := fun c w => by
    simp [hfull, split3, w.2.1, w.2.2]
  change ∑ c : Bool × Bool, chi4 (phase M (fun w => dbl (b w)) (full c)) = _
  set N : {w : V // w ≠ u ∧ w ≠ v} → {w : V // w ≠ u ∧ w ≠ v} → ZMod 2 :=
    fun w x => M w.1 x.1 with hN
  set T : {w : V // w ≠ u ∧ w ≠ v} → {w : V // w ≠ u ∧ w ≠ v} → ZMod 2 :=
    fun w x => if w ≠ x then M u w.1 * M v x.1 + M u x.1 * M v w.1 else 0 with hT
  set α : {w : V // w ≠ u ∧ w ≠ v} → ZMod 4 := fun w => lift4 (M u w.1) * bit4 (y w) with hα
  set β : {w : V // w ≠ u ∧ w ≠ v} → ZMod 4 := fun w => lift4 (M v w.1) * bit4 (y w) with hβ
  set rest : ZMod 4 := phase N (fun w => dbl (b w.1)) y with hrest
  set X : ZMod 4 := lift4 (b u) + ∑ w, α w with hX
  set Y : ZMod 4 := lift4 (b v) + ∑ w, β w with hY
  have split : ∀ c : Bool × Bool, phase M (fun w => dbl (b w)) (full c)
      = rest + 2 * (bit4 c.1 * bit4 c.2 + bit4 c.1 * X + bit4 c.2 * Y) := by
    intro c
    have lin : ∑ w, dbl (b w) * bit4 (full c w) = dbl (b u) * bit4 c.1 + dbl (b v) * bit4 c.2
        + ∑ w : {w : V // w ≠ u ∧ w ≠ v}, dbl (b w.1) * bit4 (y w) := by
      rw [sum3, at_u, at_v]
      simp only [off]
    have inner : ∀ s, ∑ w, lift4 (M s w) * bit4 (full c s) * bit4 (full c w)
        = lift4 (M s u) * bit4 (full c s) * bit4 c.1 + lift4 (M s v) * bit4 (full c s) * bit4 c.2
          + ∑ w : {w : V // w ≠ u ∧ w ≠ v}, lift4 (M s w.1) * bit4 (full c s) * bit4 (y w) := by
      intro s
      rw [sum3, at_u, at_v]
      simp only [off]
    have l1 : lift4 1 = 1 := rfl
    have hvu : M v u = 1 := by rw [hsymm]; exact huv
    have quad : ∑ s, ∑ w, lift4 (M s w) * bit4 (full c s) * bit4 (full c w)
        = (∑ s : {w : V // w ≠ u ∧ w ≠ v}, ∑ w : {w : V // w ≠ u ∧ w ≠ v},
            lift4 (N s w) * bit4 (y s) * bit4 (y w))
          + 2 * (bit4 c.1 * bit4 c.2) + bit4 c.1 * (2 * ∑ w, α w) + bit4 c.2 * (2 * ∑ w, β w) := by
      simp only [inner]
      rw [sum3, at_u, at_v]
      simp only [off, hdiag, huv, hvu, lift4_zero, l1, zero_mul, zero_add, add_zero,
        Finset.sum_add_distrib, one_mul]
      have e1 : ∑ w : {w : V // w ≠ u ∧ w ≠ v}, lift4 (M u w.1) * bit4 c.1 * bit4 (y w)
          = bit4 c.1 * ∑ w, α w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by simp only [hα]; ring
      have e2 : ∑ w : {w : V // w ≠ u ∧ w ≠ v}, lift4 (M v w.1) * bit4 c.2 * bit4 (y w)
          = bit4 c.2 * ∑ w, β w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by simp only [hβ]; ring
      have e3 : ∑ w : {w : V // w ≠ u ∧ w ≠ v}, lift4 (M w.1 u) * bit4 (y w) * bit4 c.1
          = bit4 c.1 * ∑ w, α w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by simp only [hα]; rw [hsymm w.1 u]; ring
      have e4 : ∑ w : {w : V // w ≠ u ∧ w ≠ v}, lift4 (M w.1 v) * bit4 (y w) * bit4 c.2
          = bit4 c.2 * ∑ w, β w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by simp only [hβ]; rw [hsymm w.1 v]; ring
      rw [e1, e2, e3, e4, hN]
      ring
    unfold phase at hrest ⊢
    rw [quad, lin, hrest, hX, hY]
    simp only [dbl_eq]
    ring
  have new : phase (fun w x => N w x + T w x)
      (fun w => dbl (b w.1 + b u * M v w.1 + b v * M u w.1 + M u w.1 * M v w.1)) y
      + dbl (b u * b v) = rest + 2 * X * Y := by
    have symmN : ∀ w x, N w x = N x w := fun w x => hsymm _ _
    have symmT : ∀ w x, T w x = T x w := by
      intro w x
      by_cases h : w = x
      · rw [h]
      · simp only [hT, ite_eq_left (show w ≠ x from h), ite_eq_left (show x ≠ w from Ne.symm h)]
        ring
    have diagT : ∀ w, T w w = 0 := by intro w; simp [hT]
    have quad : ∑ w, ∑ x, lift4 (N w x + T w x) * bit4 (y w) * bit4 (y x)
        = (∑ w, ∑ x, lift4 (N w x) * bit4 (y w) * bit4 (y x))
          + ∑ w, ∑ x, lift4 (T w x) * bit4 (y w) * bit4 (y x) := by
      have zero := sum_sum_two_mul_symm
        (fun w x => lift4 (N w x) * lift4 (T w x) * bit4 (y w) * bit4 (y x))
        (fun w x => by rw [symmN w x, symmT w x]; ring)
        (fun w => by rw [diagT, lift4_zero]; ring)
      have e : ∀ w x, lift4 (N w x + T w x) * bit4 (y w) * bit4 (y x)
          = lift4 (N w x) * bit4 (y w) * bit4 (y x) + lift4 (T w x) * bit4 (y w) * bit4 (y x)
            - 2 * (lift4 (N w x) * lift4 (T w x) * bit4 (y w) * bit4 (y x)) := by
        intro w x
        rw [lift4_add]; ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [zero, sub_zero]
    -- the new quadratic part is twice the off-diagonal part of the product
    set offd : {w : V // w ≠ u ∧ w ≠ v} → {w : V // w ≠ u ∧ w ≠ v} → ZMod 4 :=
      fun w x => if w = x then 0 else α w * β x with hoffd
    have cross : ∑ w, ∑ x, lift4 (T w x) * bit4 (y w) * bit4 (y x) = 2 * ∑ w, ∑ x, offd w x := by
      have zero := sum_sum_two_mul_symm
        (fun w x => if w = x then 0 else α w * β x * (α x * β w))
        (fun w x => by
          by_cases h : w = x
          · rw [h]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring)
        (fun w => ite_eq_left rfl)
      have e : ∀ w x, lift4 (T w x) * bit4 (y w) * bit4 (y x)
          = offd w x + offd x w - 2 * (if w = x then 0 else α w * β x * (α x * β w)) := by
        intro w x
        by_cases h : w = x
        · subst h
          rw [diagT, lift4_zero]
          simp [hoffd]
        · simp only [hoffd, ite_eq_right h, ite_eq_right (Ne.symm h), hT, ite_eq_left (show w ≠ x from h),
            lift4_add, lift4_mul, hα, hβ]
          have iw := bit4_idem (y w)
          have ix := bit4_idem (y x)
          linear_combination
            (2 * lift4 (M u w.1) * lift4 (M v x.1) * lift4 (M u x.1) * lift4 (M v w.1)
              * bit4 (y x) * bit4 (y x)) * iw
            + (2 * lift4 (M u w.1) * lift4 (M v x.1) * lift4 (M u x.1) * lift4 (M v w.1)
              * bit4 (y w)) * ix
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [zero, sub_zero, Finset.sum_comm (f := fun w x => offd x w), two_mul]
    have product : (∑ w, α w) * (∑ x, β x) = (∑ w, α w * β w) + ∑ w, ∑ x, offd w x := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have e : ∀ x, α w * β x = (if w = x then α w * β x else 0) + offd w x := by
        intro x
        by_cases h : w = x <;> simp [hoffd, h]
      conv_lhs => arg 2; ext x; rw [e x]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ w)]
    have lin : ∑ w, dbl (b w.1 + b u * M v w.1 + b v * M u w.1 + M u w.1 * M v w.1) * bit4 (y w)
        = (∑ w : {w : V // w ≠ u ∧ w ≠ v}, dbl (b w.1) * bit4 (y w))
          + 2 * lift4 (b u) * (∑ w, β w) + 2 * lift4 (b v) * (∑ w, α w)
          + 2 * ∑ w, α w * β w := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have ab : α w * β w = lift4 (M u w.1) * lift4 (M v w.1) * bit4 (y w) := by
        simp only [hα, hβ]
        rw [mul_mul_mul_comm, bit4_idem]
      rw [ab]
      simp only [dbl_add, dbl_mul]
      simp only [dbl_eq, hα, hβ]
      ring
    unfold phase at hrest ⊢
    rw [quad, cross, lin, hrest, dbl_mul, hX, hY]
    linear_combination (-2 : ZMod 4) * product
  have key : ∀ X Y : ZMod 4, ∑ c : Bool × Bool,
      chi4 (2 * (bit4 c.1 * bit4 c.2 + bit4 c.1 * X + bit4 c.2 * Y)) = 2 * chi4 (2 * X * Y) := by
    intro X Y
    have all : ∀ Z : ZMod 4, Z = 0 ∨ Z = 1 ∨ Z = 2 ∨ Z = 3 := by decide
    have b1 : bit4 true = 1 := rfl
    have b0 : bit4 false = 0 := rfl
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, b1, b0]
    rcases all X with rfl | rfl | rfl | rfl <;> rcases all Y with rfl | rfl | rfl | rfl <;>
      simp +decide only [chi4_table, ite_true, ite_false] <;> norm_num [Complex.ext_iff]
  simp only [split, chi4_add rest]
  rw [← Finset.mul_sum, key]
  have := congrArg chi4 new
  rw [chi4_add, chi4_add] at this
  linear_combination (-2 : ℂ) * this

end GroupMatching
