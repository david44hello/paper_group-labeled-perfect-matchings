/-
Section 2: nilpotency of the augmentation ideal, the factorized indicator of the ordered product,
the weighted matching sum identity and the lift used on surfaces.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups
public import GroupMatching.Defs.Algebra
public import GroupMatching.Proofs.GaloisRing
public import GroupMatching.Proofs.PrimePower
public import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-- A product of `n` elements of an ideal lies in its `n`-th power. -/
lemma list_prod_mem_pow {S : Type} [Ring S] (I : Ideal S) [I.IsTwoSided] :
    ∀ l : List S, (∀ x ∈ l, x ∈ I) → l ≠ [] → l.prod ∈ I ^ l.length := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ h; exact absurd rfl h
  | append_singleton l a ih =>
    intro hmem _
    have ha : a ∈ I := hmem a (by simp)
    rcases eq_or_ne l [] with rfl | hl
    · simpa [Submodule.pow_one] using ha
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton,
      Submodule.pow_succ]
    exact Submodule.mul_mem_mul (ih (fun x hx => hmem x (by simp [hx])) hl) ha

/-- If all products of `n` elements of an ideal vanish, so does its `n`-th power. -/
lemma pow_eq_bot_of_prod {S : Type} [Ring S] (I : Ideal S) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ l : List S, (∀ x ∈ l, x ∈ I) → l.length = n → l.prod = 0) : I ^ n = ⊥ := by
  have key : ∀ n, n ≠ 0 → ∀ x ∈ I ^ n, x ∈ AddSubmonoid.closure
      {y | ∃ l : List S, l.length = n ∧ (∀ z ∈ l, z ∈ I) ∧ y = l.prod} := by
    intro n
    induction n with
    | zero => intro h; exact absurd rfl h
    | succ n ih =>
      intro _ x hx
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rw [Submodule.pow_one] at hx
        exact AddSubmonoid.subset_closure ⟨[x], rfl, by simpa using hx, by simp⟩
      · rw [Submodule.pow_succ] at hx
        refine Submodule.mul_induction_on hx (fun m hm i hi => ?_) (fun a b => add_mem)
        refine AddSubmonoid.closure_induction (fun y hy => ?_) ?_ (fun a b _ _ ha hb => ?_)
          (ih h0.ne' m hm)
        · obtain ⟨l, hl, hmem, rfl⟩ := hy
          refine AddSubmonoid.subset_closure ⟨l ++ [i], by simp [hl], fun z hz => ?_, by simp⟩
          rcases List.mem_append.mp hz with h | h
          · exact hmem z h
          · rw [List.mem_singleton] at h; exact h ▸ hi
        · rw [zero_mul]; exact zero_mem _
        · rw [add_mul]; exact add_mem ha hb
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  refine AddSubmonoid.closure_induction (fun y hy => ?_) rfl
    (fun a b _ _ ha hb => by rw [ha, hb, add_zero]) (key _ hn x hx)
  obtain ⟨l, hl, hmem, rfl⟩ := hy
  exact h l hmem hl

lemma augIdeal_twoSided (R P : Type) [CommRing R] [Group P] : (augIdeal R P).IsTwoSided := by
  unfold augIdeal; infer_instance

/-- Over a ring in which `p ^ e = 0`, if products of `n + 1` augmentation-zero elements vanish over
`F_p`, then products of `e * (n + 1)` of them vanish. -/
lemma prod_eq_zero_of_index {p e n : ℕ} (hp : p.Prime) {R P : Type} [CommRing R] [Group P]
    [Finite P] (hR : (p : R) ^ e = 0) (hn : augIdeal (ZMod p) P ^ (n + 1) = ⊥)
    (l : List (MonoidAlgebra R P)) (hl : ∀ y ∈ l, aug R P y = 0) (hlen : e * (n + 1) ≤ l.length) :
    l.prod = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have := augIdeal_twoSided (ZMod p) P
  have : Fintype P := Fintype.ofFinite P
  -- the generators `g - 1` over `ℤ`
  have gen : ∀ gs : List P, gs.length = n + 1 →
      (p : MonoidAlgebra ℤ P) ∣ (gs.map fun g => MonoidAlgebra.of ℤ P g - 1).prod := by
    intro gs hgs
    set red : MonoidAlgebra ℤ P →+* MonoidAlgebra (ZMod p) P :=
      MonoidAlgebra.mapRingHom P (Int.castRingHom (ZMod p)) with hred
    set z := (gs.map fun g => MonoidAlgebra.of ℤ P g - 1).prod with hz
    have hz0 : red z = 0 := by
      have e1 : red z = (gs.map fun g => MonoidAlgebra.of (ZMod p) P g - 1).prod := by
        rw [hz, map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
        simp [hred, MonoidAlgebra.of_apply]
      have hmem : (gs.map fun g => MonoidAlgebra.of (ZMod p) P g - 1).prod
          ∈ augIdeal (ZMod p) P ^ (n + 1) := by
        have h := list_prod_mem_pow (augIdeal (ZMod p) P)
          (gs.map fun g => MonoidAlgebra.of (ZMod p) P g - 1) (fun x hx => by
            obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
            change aug (ZMod p) P _ = 0
            rw [map_sub, MonoidAlgebra.of_apply, aug_single, map_one, sub_self])
          (by
            intro h
            have := congrArg List.length h
            simp [hgs] at this)
        rwa [List.length_map, hgs] at h
      rw [hn, Submodule.mem_bot] at hmem
      rw [e1, hmem]
    have hdvd : ∀ g : P, (p : ℤ) ∣ z.coeff g := by
      intro g
      have := congrArg (fun w : MonoidAlgebra (ZMod p) P => w.coeff g) hz0
      simp only [hred, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    refine ⟨∑ g : P, MonoidAlgebra.single g (z.coeff g / p), ?_⟩
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single z]
    rw [Finsupp.sum_fintype _ _ (fun _ => MonoidAlgebra.single_zero _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul,
      Int.mul_ediv_cancel' (hdvd g)]
  -- over `R`, a product of `n + 1` augmentation-zero elements is divisible by `p`
  have block : ∀ l : List (MonoidAlgebra R P), (∀ y ∈ l, aug R P y = 0) → l.length = n + 1 →
      (p : MonoidAlgebra R P) ∣ l.prod := by
    intro l hl hlen
    set cast : MonoidAlgebra ℤ P →+* MonoidAlgebra R P :=
      MonoidAlgebra.mapRingHom P (Int.castRingHom R) with hcast
    have expand : ∀ y : MonoidAlgebra R P, aug R P y = 0 →
        y = ∑ g : P, y.coeff g • (MonoidAlgebra.of R P g - 1) := by
      intro y hy
      have total : ∑ g : P, y.coeff g = 0 := by
        have h : aug R P y = ∑ g : P, y.coeff g := by
          conv_lhs => rw [← MonoidAlgebra.sum_coeff_single y]
          rw [Finsupp.sum_fintype _ _ (fun _ => MonoidAlgebra.single_zero _), map_sum]
          exact Finset.sum_congr rfl fun g _ => aug_single P g _
        rw [← h]; exact hy
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, total, zero_smul, sub_zero]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single y]
      rw [Finsupp.sum_fintype _ _ (fun _ => MonoidAlgebra.single_zero _)]
      exact Finset.sum_congr rfl fun g _ => by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have fn : l = List.ofFn fun i : Fin l.length => ∑ g : P, (l.get i).coeff g
        • (MonoidAlgebra.of R P g - 1) := by
      conv_lhs => rw [← List.ofFn_get l]
      exact congrArg List.ofFn (funext fun i => expand _ (hl _ (List.get_mem l i)))
    rw [fn, prod_ofFn_sum]
    refine Finset.dvd_sum fun τ _ => ?_
    rw [prod_ofFn_smul]
    have image : (List.ofFn fun i => MonoidAlgebra.of R P (τ i) - 1).prod
        = cast ((List.ofFn τ).map fun g => MonoidAlgebra.of ℤ P g - 1).prod := by
      rw [map_list_prod, List.map_map, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp [hcast, MonoidAlgebra.of_apply]
    obtain ⟨w, hw⟩ := gen (List.ofFn τ) (by rw [List.length_ofFn, hlen])
    rw [image, hw, map_mul, map_natCast, Algebra.smul_def]
    exact natCast_dvd_mul_left (dvd_mul_right _ _) _
  have many : ∀ (k : ℕ) (l' : List (MonoidAlgebra R P)), (∀ y ∈ l', aug R P y = 0) →
      k * (n + 1) ≤ l'.length → (p : MonoidAlgebra R P) ^ k ∣ l'.prod := by
    intro k
    induction k with
    | zero => intro l' _ _; simp
    | succ k ih =>
      intro l' hl' hlen'
      rw [Nat.succ_mul] at hlen'
      obtain ⟨a, ha⟩ := block (l'.take (n + 1)) (fun x hx => hl' x (List.mem_of_mem_take hx))
        (by rw [List.length_take]; omega)
      obtain ⟨b, hb⟩ := ih (l'.drop (n + 1)) (fun x hx => hl' x (List.mem_of_mem_drop hx))
        (by rw [List.length_drop]; omega)
      refine ⟨a * b, ?_⟩
      rw [← List.prod_take_mul_prod_drop l' (n + 1), ha, hb, pow_succ', mul_assoc, mul_assoc,
        ← mul_assoc a, ← ((Nat.cast_commute p a).pow_left k).eq, mul_assoc]
  have h0 : (p : MonoidAlgebra R P) ^ e = 0 := by
    have : (p : MonoidAlgebra R P) = algebraMap R (MonoidAlgebra R P) (p : R) := by
      rw [map_natCast]
    rw [this, ← map_pow, hR, map_zero]
  have h := many e l hl hlen
  rw [h0] at h
  exact zero_dvd_iff.mp h

theorem sec_2_augmentation_index_proved (p e n : ℕ) (hp : p.Prime) (R P : Type) [CommRing R]
    [Group P] [Finite P] (hR : (p : R) ^ e = 0) (hn : augIdeal (ZMod p) P ^ (n + 1) = ⊥) :
    augIdeal R P ^ (e * (n + 1)) = ⊥ := by
  by_cases hzero : e = 0
  · -- then `1 = 0` in `R`, so the group algebra is trivial
    rw [hzero, pow_zero] at hR
    have h1 : (1 : MonoidAlgebra R P) = 0 := by
      rw [MonoidAlgebra.one_def, hR, MonoidAlgebra.single_zero]
    refine (Submodule.eq_bot_iff _).mpr fun x _ => ?_
    rw [← one_mul x, h1, zero_mul]
  refine pow_eq_bot_of_prod _ (Nat.mul_ne_zero hzero (Nat.succ_ne_zero n)) fun l hl hlen => ?_
  exact prod_eq_zero_of_index hp hR hn l (fun y hy => hl y hy) hlen.ge

theorem sec_2_augmentation_nilpotent_proved (p e : ℕ) (hp : p.Prime) (R P : Type) [CommRing R]
    [Group P] [Finite P] (hP : IsPGroup p P) (hR : (p : R) ^ e = 0) :
    augIdeal R P ^ (e * Nat.card P) = ⊥ := by
  by_cases hzero : e = 0
  · rw [hzero, pow_zero] at hR
    have h1 : (1 : MonoidAlgebra R P) = 0 := by
      rw [MonoidAlgebra.one_def, hR, MonoidAlgebra.single_zero]
    refine (Submodule.eq_bot_iff _).mpr fun x _ => ?_
    rw [← one_mul x, h1, zero_mul]
  refine pow_eq_bot_of_prod _ (Nat.mul_ne_zero hzero Nat.card_pos.ne') fun l hl hlen => ?_
  exact prod_eq_zero_of_aug hp hR P hP l (fun y hy => hl y hy) hlen.ge

open Classical in
theorem thm_1_1_IIa_hafnian_proved {V E R : Type} [Fintype E] [CommRing R] (G : OEGraph V E)
    (forced : Finset E) (v : E → Bool → R) (hv : ∀ r, v r false = if r ∈ forced then 0 else 1) :
    ∑ M ∈ G.perfectMatchings, ∏ r, v r (decide (r ∈ M)) =
      if IsMatchingSet G forced then haf G (forcedWeight G forced fun r => v r true) else 0 := by
  have term : ∀ M : Finset E, ∏ r, v r (decide (r ∈ M))
      = ∏ e, (if e ∈ M then v e true else if e ∈ forced then 0 else 1) := by
    intro M
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases h : r ∈ M
    · rw [ite_eq_left h, decide_eq_true h]
    · rw [ite_eq_right h, decide_eq_false h, hv]
  simp only [term]
  convert sum_factors_eq_haf G forced (fun r => v r true)

theorem sec_2_genus_lift_proved (e g : ℕ) (a b : ℤ)
    (h : ((2 ^ g * a : ℤ) : ZMod (2 ^ (e + g))) = ((2 ^ g * b : ℤ) : ZMod (2 ^ (e + g)))) :
    (a : ZMod (2 ^ e)) = (b : ZMod (2 ^ e)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  push_cast at h ⊢
  rw [pow_add, mul_comm (2 ^ e : ℤ), ← mul_sub] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero g two_ne_zero)).mp h

open Classical in
theorem lem_2_1_proved (Γ : Type) [Group Γ] [Finite Γ] (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e)
    (hΓ : InCp Γ p) :
    ∃ (R : Type) (_ : CommRing R) (_ : Fintype R) (_ : IsLocalRing R) (s ν C : ℕ),
      CharP R (p ^ e) ∧ Fintype.card R = p ^ (e * s) ∧ 1 ≤ s ∧
      IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} ∧
      ν + 1 ≤ e * ordProj[p] (Nat.card Γ) ∧
      (∀ (P : Sylow p Γ) (n : ℕ), augIdeal (ZMod p) (P : Subgroup Γ) ^ (n + 1) = ⊥ →
        ν + 1 ≤ e * (n + 1)) ∧
      ∀ (E : Type) [Fintype E] [LinearOrder E] (w : E → Γ) (g : Γ),
        ∃ (T : Type) (_ : Fintype T) (c : T → R) (S : T → Finset E) (v : T → E → Bool → R),
          Fintype.card T ≤ C * (Fintype.card E + 1) ^ ν ∧ (∀ τ, (S τ).card ≤ ν) ∧
          (∀ τ r, v τ r false = if r ∈ S τ then 0 else 1) ∧ (∀ τ r, IsUnit (v τ r true)) ∧
          ∀ M : Finset E,
            (if ordProd w M = g then (1 : R) else 0) = ∑ τ, c τ * ∏ r, v τ r (decide (r ∈ M)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hPnormal, hcomm⟩ := hΓ
  have := hPnormal
  -- Schur-Zassenhaus: an abelian complement `K` of the Sylow subgroup
  have hcop : Nat.Coprime (Nat.card (P : Subgroup Γ)) (P : Subgroup Γ).index := P.card_coprime_index
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hKcomm : ∀ a b : K, a * b = b * a := by
    intro a b
    have h1 : ⁅(a : Γ), (b : Γ)⁆ ∈ (P : Subgroup Γ) :=
      hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have h2 : ⁅(a : Γ), (b : Γ)⁆ ∈ K := by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem a.2 b.2) (inv_mem a.2)) (inv_mem b.2)
    have h3 : ⁅(a : Γ), (b : Γ)⁆ = 1 := Subgroup.disjoint_def.mp hK.disjoint h1 h2
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp h3)
  let : CommGroup K := { (inferInstance : Group K) with mul_comm := hKcomm }
  let : Fintype K := Fintype.ofFinite K
  have hKcard : ¬ p ∣ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← hK.symm.index_eq_card]
    exact P.not_dvd_index
  obtain ⟨R, instR, hfin, s, hs, hlocal, hchar, hcard, hmax, instH, ⟨cs⟩⟩ :=
    exists_charSystem p e he K hKcard
  let : Fintype R := Fintype.ofFinite R
  classical
  set Pg : Subgroup Γ := (P : Subgroup Γ) with hPg
  set φ : K →* MulAut Pg := MulAut.conjNormal.comp K.subtype with hφ
  set f : Pg ⋊[φ] K →* Γ := SemidirectProduct.lift Pg.subtype K.subtype (fun k => by
    ext y; simp [hφ, MulAut.conjNormal_apply]) with hf
  have hfbij : Function.Bijective f := by
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨⟨a, b⟩, hab⟩ := hK.surjective x
      exact ⟨⟨a, b⟩, by simpa [hf, SemidirectProduct.lift] using hab⟩
    have : Finite (Pg ⋊[φ] K) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine (Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, ?_⟩
    rw [SemidirectProduct.card]
    exact hK.card_mul_card
  set iso : Pg ⋊[φ] K ≃* Γ := MulEquiv.ofBijective f hfbij with hiso
  have hPcard : Nat.card Pg = ordProj[p] (Nat.card Γ) := P.card_eq_multiplicity
  -- the nilpotency index of the augmentation ideal over `F_p`
  have vanishes : augIdeal (ZMod p) Pg ^ Nat.card Pg = ⊥ := by
    have h := sec_2_augmentation_nilpotent_proved p 1 hp (ZMod p) Pg P.isPGroup'
      (by rw [pow_one, ZMod.natCast_self])
    rwa [one_mul] at h
  have hex : ∃ k, augIdeal (ZMod p) Pg ^ k = ⊥ := ⟨_, vanishes⟩
  set m0 := Nat.find hex with hm0def
  have hm0 : augIdeal (ZMod p) Pg ^ m0 = ⊥ := Nat.find_spec hex
  have hm0pos : m0 ≠ 0 := by
    intro h0
    rw [h0, Submodule.pow_zero] at hm0
    have h1 : (1 : MonoidAlgebra (ZMod p) Pg) ∈ (⊥ : Ideal (MonoidAlgebra (ZMod p) Pg)) := by
      rw [← hm0]
      exact Submodule.one_le.mp le_rfl
    exact one_ne_zero ((Submodule.mem_bot _).mp h1)
  have hm0le : m0 ≤ Nat.card Pg := Nat.find_min' hex vanishes
  have hpos : 0 < e * m0 := Nat.mul_pos he (Nat.pos_of_ne_zero hm0pos)
  set ν := e * m0 - 1 with hν
  have hle : ν + 1 ≤ e * ordProj[p] (Nat.card Γ) := by
    have h := Nat.mul_le_mul_left e hm0le
    rw [← hPcard]; omega
  have hindex : ∀ (Q : Sylow p Γ) (n : ℕ), augIdeal (ZMod p) (Q : Subgroup Γ) ^ (n + 1) = ⊥ →
      ν + 1 ≤ e * (n + 1) := by
    intro Q n hQ
    -- Sylow subgroups are isomorphic, so the index is the same for each of them
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ Q P
    have iso' : (Q : Subgroup Γ) ≃* Pg := by
      have h1 : (g • Q : Sylow p Γ) = P := hg
      exact (Subgroup.equivSMul (MulAut.conj g) (Q : Subgroup Γ)).trans
        (MulEquiv.subgroupCongr (by rw [hPg, ← h1]; rfl))
    have hmn : m0 ≤ n + 1 := by
      refine Nat.find_min' hex ?_
      have := augIdeal_twoSided (ZMod p) (Q : Subgroup Γ)
      refine pow_eq_bot_of_prod _ (Nat.succ_ne_zero n) fun l hl hlen => ?_
      set back : MonoidAlgebra (ZMod p) Pg →+* MonoidAlgebra (ZMod p) (Q : Subgroup Γ) :=
        MonoidAlgebra.mapDomainRingHom (ZMod p) (iso'.symm : Pg →* (Q : Subgroup Γ)) with hback
      set forth : MonoidAlgebra (ZMod p) (Q : Subgroup Γ) →+* MonoidAlgebra (ZMod p) Pg :=
        MonoidAlgebra.mapDomainRingHom (ZMod p) (iso' : (Q : Subgroup Γ) →* Pg) with hforth
      have inv : ∀ x, forth (back x) = x := by
        intro x
        have hid : forth.comp back = RingHom.id _ := by
          rw [hforth, hback, ← MonoidAlgebra.mapDomainRingHom_comp]
          have : (iso' : (Q : Subgroup Γ) →* Pg).comp (iso'.symm : Pg →* (Q : Subgroup Γ))
              = MonoidHom.id Pg := MonoidHom.ext fun y => iso'.apply_symm_apply y
          rw [this, MonoidAlgebra.mapDomainRingHom_id]
        exact DFunLike.congr_fun hid x
      have hzero : (l.map back).prod = 0 := by
        rcases eq_or_ne (l.map back) [] with h0 | h0
        · have := congrArg List.length h0
          simp [hlen] at this
        have hmem := list_prod_mem_pow (augIdeal (ZMod p) (Q : Subgroup Γ)) (l.map back)
          (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            change aug (ZMod p) (Q : Subgroup Γ) (back y) = 0
            rw [hback, aug_mapDomain]
            exact hl y hy) h0
        rw [List.length_map, hlen, hQ, Submodule.mem_bot] at hmem
        exact hmem
      have := congrArg forth hzero
      rwa [map_zero, map_list_prod, List.map_map,
        show (forth ∘ back) = id from funext inv, List.map_id] at this
    have h := Nat.mul_le_mul_left e hmn
    omega
  have vanishR : ∀ l : List (MonoidAlgebra R Pg), (∀ y ∈ l, aug R Pg y = 0) → e * m0 ≤ l.length →
      l.prod = 0 := by
    intro l hl hlen
    have hpeR : (p : R) ^ e = 0 := by
      rw [← Nat.cast_pow]; exact CharP.cast_eq_zero R (p ^ e)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0pos
    exact prod_eq_zero_of_index (n := n) hp hpeR (by rw [← Nat.succ_eq_add_one, ← hn]; exact hm0)
      l hl (by rw [← Nat.succ_eq_add_one, ← hn]; exact hlen)
  refine ⟨R, instR, inferInstance, hlocal, s, ν, Fintype.card (K →* Rˣ) * (Fintype.card (K →* Rˣ) + 1) ^ ν,
    hchar, by rw [← Nat.card_eq_fintype_card]; exact hcard, hs, hmax, hle, hindex, ?_⟩
  intro E _ _ w g
  set m := Fintype.card E with hm
  set num : Fin m ≃o E := monoEquivOfFin E rfl with hnum
  set w' : E → Pg ⋊[φ] K := fun x => iso.symm (w x) with hw'
  set g' := iso.symm g with hg'
  let supp : (Fin m → Option (K →* Rˣ)) → Finset (Fin m) := fun τ =>
    Finset.univ.filter fun t => (τ t).isSome
  let T := (K →* Rˣ) × {τ : Fin m → Option (K →* Rˣ) // (supp τ).card ≤ ν}
  have hpe : (p : R) ^ e = 0 := by
    rw [← Nat.cast_pow]; exact CharP.cast_eq_zero R (p ^ e)
  refine ⟨T, inferInstance,
    fun τ => termCoeff φ cs (fun t => w' (num t)) g' τ.1 τ.2.1,
    fun τ => forcedEdges num τ.2.1,
    fun τ r b => termFactor φ (fun t => w' (num t)) τ.1 τ.2.1 (num.symm r) b,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the number of terms
    have hcount : Fintype.card {τ : Fin m → Option (K →* Rˣ) // (supp τ).card ≤ ν}
        ≤ (Fintype.card (K →* Rˣ) + 1) ^ ν * (m + 1) ^ ν := by
      let encode : {τ : Fin m → Option (K →* Rˣ) // (supp τ).card ≤ ν} → Fin ν → Option (Fin m × (K →* Rˣ)) :=
        fun τ i => ((supp τ.1).toList[i.val]?).bind fun t => (τ.1 t).map fun χ => (t, χ)
      have decode : ∀ τ (t : Fin m) (χ : (K →* Rˣ)), τ.1 t = some χ ↔ ∃ i, encode τ i = some (t, χ) := by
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
      have hinj : Function.Injective encode := by
        intro a b hab
        refine Subtype.ext (funext fun t => Option.ext fun χ => ?_)
        rw [decode, decode, hab]
      refine (Fintype.card_le_of_injective encode hinj).trans ?_
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, ← mul_pow]
      refine Nat.pow_le_pow_left ?_ ν
      rw [add_mul, mul_add, mul_add, mul_one, one_mul, one_mul, mul_comm m]
      omega
    rw [Fintype.card_prod, mul_assoc]
    exact Nat.mul_le_mul_left _ hcount
  · intro τ
    change ((supp τ.2.1).image num).card ≤ ν
    rw [Finset.card_image_of_injective _ num.injective]
    exact τ.2.2
  · intro τ r
    have : r ∈ forcedEdges num τ.2.1 ↔ (τ.2.1 (num.symm r)).isSome := by
      unfold forcedEdges
      rw [Finset.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [OrderIso.symm_apply_apply]
        exact (Finset.mem_filter.mp ht).2
      · intro h
        exact ⟨num.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, num.apply_symm_apply r⟩
    simp only [termFactor, Bool.false_eq_true, ite_false, this]
  · intro τ r
    exact isUnit_termFactor_true _ _ _ _ _
  · intro M
    have hword : (ordProd w M = g)
        = (wordProd (fun t => w' (num t)) (fun t => decide (num t ∈ M)) = g') := by
      have h1 : wordProd (fun t => w' (num t)) (fun t => decide (num t ∈ M))
          = iso.symm (ordProd w M) := by
        rw [ordProd_eq_wordProd num w M]
        unfold wordProd
        rw [map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun t => ?_))
        simp only [Function.comp_apply, hw']
        split <;> simp
      rw [h1, hg']
      exact propext iso.symm.injective.eq_iff.symm
    have hprod : ∀ (χ₀ : (K →* Rˣ)) (τ : Fin m → Option (K →* Rˣ)),
        ∏ r, termFactor φ (fun t => w' (num t)) χ₀ τ (num.symm r) (decide (r ∈ M))
          = ∏ t, termFactor φ (fun t => w' (num t)) χ₀ τ t (decide (num t ∈ M)) := by
      intro χ₀ τ
      refine (Fintype.prod_equiv num.toEquiv _ _ fun t => ?_).symm
      change _ = termFactor φ (fun t => w' (num t)) χ₀ τ (num.symm (num t)) (decide (num t ∈ M))
      rw [OrderIso.symm_apply_apply]
    rw [if_congr (Iff.of_eq hword) rfl rfl, indicator_eq_sum φ cs (fun t => w' (num t)) g',
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun χ₀ _ => ?_
    simp only [hprod]
    rw [← Finset.sum_subtype (p := fun τ : Fin m → Option (K →* Rˣ) => (supp τ).card ≤ ν)
      (Finset.univ.filter fun τ : Fin m → Option (K →* Rˣ) => (supp τ).card ≤ ν) (by simp)
      (fun τ => termCoeff φ cs (fun t => w' (num t)) g' χ₀ τ *
        ∏ t, termFactor φ (fun t => w' (num t)) χ₀ τ t (decide (num t ∈ M)))]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hτ => ?_).symm
    rw [Finset.mem_filter, not_and] at hτ
    have hlarge : e * m0 ≤ (supp τ).card := by
      have := hτ (Finset.mem_univ _)
      omega
    rw [termCoeff_eq_zero_of_vanish φ cs _ _ _ vanishR χ₀ τ hlarge, zero_mul]

end GroupMatching
