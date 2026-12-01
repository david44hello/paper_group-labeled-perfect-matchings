/-
The group classes: C_p as a semidirect product, uniqueness of the prime, the three classes,
two active primes, and the commutator facts used by the reductions.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups
public import GroupMatching.Proofs.Sections
public import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement

section

variable {Γ : Type} [Group Γ]

lemma commutator_le_of_normal_of_comm (P : Subgroup Γ) [P.Normal]
    (h : ∀ a b : Γ, (QuotientGroup.mk a : Γ ⧸ P) * QuotientGroup.mk b
      = QuotientGroup.mk b * QuotientGroup.mk a) : commutator Γ ≤ P := by
  rw [← Normal.quotient_commutative_iff_commutator_le]
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact h a b

lemma mul_comm_of_commutator_le (P : Subgroup Γ) [P.Normal] (h : commutator Γ ≤ P) (a b : Γ) :
    (QuotientGroup.mk a : Γ ⧸ P) * QuotientGroup.mk b = QuotientGroup.mk b * QuotientGroup.mk a := by
  rw [← commutatorElement_eq_one_iff_mul_comm]
  have : ((⁅a, b⁆ : Γ) : Γ ⧸ P) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (h (commutator_mem_commutator (mem_top a) (mem_top b)))
  simpa [commutatorElement_def] using this

/-- Subgroups of a group in `C_p` have a `p`-group as commutator subgroup. -/
lemma isPGroup_commutator_of_inCp {p : ℕ} (h : InCp Γ p) (H : Subgroup Γ) :
    IsPGroup p (⁅H, H⁆ : Subgroup Γ) := by
  obtain ⟨P, -, hP⟩ := h
  refine P.isPGroup'.to_le (le_trans ?_ hP)
  exact commutator_mono le_top le_top

variable [Finite Γ]

omit [Finite Γ] in
/-- In a non-abelian group the prime `p` of a class `C_p` is unique. -/
lemma prime_unique_of_noncomm {a b : Γ} (hab : a * b ≠ b * a) {H : Subgroup Γ} (ha : a ∈ H)
    (hb : b ∈ H) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hHp : IsPGroup p (⁅H, H⁆ : Subgroup Γ)) (hHq : IsPGroup q (⁅H, H⁆ : Subgroup Γ)) : p = q := by
  by_contra hne
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hc : ⁅a, b⁆ ∈ (⁅H, H⁆ : Subgroup Γ) := commutator_mem_commutator ha hb
  have hd := IsPGroup.disjoint_of_ne p q hne _ _ hHp hHq
  exact hab (commutatorElement_eq_one_iff_mul_comm.mp (disjoint_def.mp hd hc hc))

end

theorem sec_1_cp_semidirect_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) :
    InCp Γ p ↔ ∃ P A : Subgroup Γ, P.Normal ∧ IsPGroup p P ∧ IsAbelianGroup A ∧
      ¬ p ∣ Nat.card A ∧ Subgroup.IsComplement' P A := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨P, hPn, hcomm⟩
    have := hPn
    obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime P.card_coprime_index
    refine ⟨P, K, hPn, P.isPGroup', fun a b => ?_, ?_, hK⟩
    · have h1 : ⁅(a : Γ), (b : Γ)⁆ ∈ (P : Subgroup Γ) :=
        hcomm (commutator_mem_commutator (mem_top _) (mem_top _))
      have h2 : ⁅(a : Γ), (b : Γ)⁆ ∈ K := by
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem a.2 b.2) (inv_mem a.2)) (inv_mem b.2)
      exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp (disjoint_def.mp hK.disjoint h1 h2))
    · rw [← hK.symm.index_eq_card]
      exact P.not_dvd_index
  · rintro ⟨P, A, hPn, hP, hA, hcard, hcompl⟩
    have := hPn
    have hindex : ¬ p ∣ P.index := by
      rwa [hcompl.symm.index_eq_card]
    refine ⟨hP.toSylow hindex, hPn, ?_⟩
    change commutator Γ ≤ P
    refine commutator_le_of_normal_of_comm P fun x y => ?_
    have rep : ∀ g : Γ, ∃ a : A, (QuotientGroup.mk g : Γ ⧸ P) = QuotientGroup.mk (a : Γ) := by
      intro g
      obtain ⟨⟨u, a⟩, hua⟩ := hcompl.surjective g
      refine ⟨a, ?_⟩
      have : (QuotientGroup.mk (u : Γ) : Γ ⧸ P) = 1 := (QuotientGroup.eq_one_iff _).mpr u.2
      rw [← hua]
      change (QuotientGroup.mk (u : Γ) : Γ ⧸ P) * QuotientGroup.mk (a : Γ) = _
      rw [this, one_mul]
    obtain ⟨a, ha⟩ := rep x
    obtain ⟨b, hb⟩ := rep y
    rw [ha, hb, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg _ (congrArg Subtype.val (hA a b))

theorem sec_1_abelian_mem_cp_proved (Γ : Type) [Group Γ] [Finite Γ] (h : IsAbelianGroup Γ) (p : ℕ)
    (hp : p.Prime) : InCp Γ p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p Γ) := inferInstance
  have hn : (P : Subgroup Γ).Normal := ⟨fun x hx g => by rwa [h g x, mul_inv_cancel_right]⟩
  refine ⟨P, hn, ?_⟩
  refine commutator_le_of_normal_of_comm _ fun x y => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h x y]

theorem sec_1_pgroup_mem_cp_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (h : IsPGroup p Γ) : InCp Γ p := by
  have : Fact p.Prime := ⟨hp⟩
  have htop : IsPGroup p (⊤ : Subgroup Γ) := h.to_subgroup ⊤
  have hindex : ¬ p ∣ (⊤ : Subgroup Γ).index := by
    rw [index_top]; exact hp.not_dvd_one
  exact ⟨htop.toSylow hindex, (inferInstance : (⊤ : Subgroup Γ).Normal), le_top⟩

theorem sec_1_unique_prime_proved (Γ : Type) [Group Γ] [Finite Γ] (h : ¬ IsAbelianGroup Γ)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hGp : InCp Γ p) (hGq : InCp Γ q) : p = q := by
  unfold IsAbelianGroup at h
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  exact prime_unique_of_noncomm hab (mem_top a) (mem_top b) hp hq
    (isPGroup_commutator_of_inCp hGp ⊤) (isPGroup_commutator_of_inCp hGq ⊤)

lemma q4_commutator_sq (Γ : Type) [Group Γ] (h : InQ4 Γ) (x y : Γ) : ⁅x, y⁆ ^ 2 = 1 := by
  obtain ⟨-, hcl, hexp⟩ := h
  set c : Γ := ⁅y, x⁆ with hc
  have central : ∀ g : Γ, Commute c g := fun g =>
    (mem_center_iff.mp (hcl (commutator_mem_commutator (mem_top y) (mem_top x))) g).symm
  have swap : y * x = c * (x * y) := by rw [hc, commutatorElement_def]; group
  -- moving `x` through a power of `y`
  have move : ∀ n : ℕ, y ^ n * x = c ^ n * (x * y ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc y ^ (n + 1) * x = y ^ n * (y * x) := by rw [pow_succ, mul_assoc]
        _ = (y ^ n * c) * (x * y) := by rw [swap, mul_assoc]
        _ = c * (y ^ n * x) * y := by rw [← (central (y ^ n)).eq]; simp only [mul_assoc]
        _ = c ^ (n + 1) * (x * y ^ (n + 1)) := by
          rw [ih, pow_succ' c, pow_succ y]; simp only [mul_assoc]
  have c4 : c ^ 4 = 1 := by
    have h4 := move 4
    rw [hexp y, one_mul, mul_one] at h4
    exact (right_eq_mul.mp h4)
  have power : ∀ n : ℕ, (x * y) ^ n = c ^ (n.choose 2) * (x ^ n * y ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hch : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      have e : y ^ n * (x * y) = c ^ n * (x * y ^ (n + 1)) := by
        rw [← mul_assoc, move, pow_succ y]; simp only [mul_assoc]
      calc (x * y) ^ (n + 1) = c ^ (n.choose 2) * (x ^ n * (y ^ n * (x * y))) := by
            rw [pow_succ, ih]; simp only [mul_assoc]
        _ = c ^ (n.choose 2) * (x ^ n * c ^ n) * (x * y ^ (n + 1)) := by
            rw [e]; simp only [mul_assoc]
        _ = c ^ ((n + 1).choose 2) * (x ^ (n + 1) * y ^ (n + 1)) := by
            rw [← ((central (x ^ n)).pow_left n).eq, hch, pow_add c, pow_succ x]
            simp only [mul_assoc]
  have c6 : c ^ 6 = 1 := by
    have h4 := power 4
    rw [hexp, hexp, hexp, mul_one, mul_one] at h4
    exact h4.symm
  have c2 : c ^ 2 = 1 := by
    have : c ^ 6 = c ^ 4 * c ^ 2 := by rw [← pow_add]
    rw [this, c4, one_mul] at c6
    exact c6
  have : ⁅x, y⁆ = c⁻¹ := by rw [hc, commutatorElement_inv]
  rw [this, inv_pow, c2, inv_one]

theorem sec_1_q4_commutators_proved (Γ : Type) [Group Γ] [Finite Γ] (h : InQ4 Γ) :
    ∀ z ∈ commutator Γ, z ^ 2 = 1 := by
  have central : commutator Γ ≤ center Γ := h.2.1
  intro z hz
  rw [commutator_eq_closure] at hz central
  induction hz using closure_induction with
  | mem w hw =>
    obtain ⟨x, y, rfl⟩ := hw
    exact q4_commutator_sq Γ h x y
  | one => exact one_pow 2
  | mul a b ha _ iha ihb =>
    have c : Commute a b := (mem_center_iff.mp (central ha) b).symm
    rw [c.mul_pow, iha, ihb, one_mul]
  | inv a _ iha => rw [inv_pow, iha, inv_one]

theorem thm_1_1_three_classes_proved (Γ : Type) [Group Γ] [Finite Γ] :
    let one := IsAbelianGroup Γ
    let two := ¬ IsAbelianGroup Γ ∧ ∃ p : ℕ, p.Prime ∧ InCp Γ p
    let three := OutsideAllCp Γ
    (one ∨ two ∨ three) ∧ ¬ (one ∧ two) ∧ ¬ (one ∧ three) ∧ ¬ (two ∧ three) := by
  intro one two three
  refine ⟨?_, fun h => h.2.1 h.1, fun h => ?_, fun h => ?_⟩
  · by_cases h1 : IsAbelianGroup Γ
    · exact Or.inl h1
    by_cases h3 : OutsideAllCp Γ
    · exact Or.inr (Or.inr h3)
    refine Or.inr (Or.inl ⟨h1, ?_⟩)
    unfold OutsideAllCp at h3
    push Not at h3
    exact h3
  · exact h.2 2 Nat.prime_two (sec_1_abelian_mem_cp_proved Γ h.1 2 Nat.prime_two)
  · obtain ⟨⟨-, p, hp, hCp⟩, hout⟩ := h
    exact hout p hp hCp

/-- A normal `r`-subgroup with a `r'`-element normalizing but not centralizing it, if abelian,
makes the prime `r` active. -/
lemma isActivePrime_of_sylow {Γ : Type} [Group Γ] [Finite Γ] {r : ℕ} (hr : r.Prime)
    (hnot : ¬ IsActivePrime Γ r) :
    HasNormalPComplement r Γ ∧ ∀ R : Sylow r Γ, ∀ a b : Γ, a ∈ (R : Subgroup Γ) →
      b ∈ (R : Subgroup Γ) → a * b = b * a := by
  have : Fact r.Prime := ⟨hr⟩
  have inactive : ∀ H : Subgroup Γ, InCp H r → IsAbelianGroup H := by
    intro H hH
    by_contra hne
    exact hnot ⟨hr, H, hH, hne⟩
  have abel : ∀ R : Sylow r Γ, ∀ a b : Γ, a ∈ (R : Subgroup Γ) → b ∈ (R : Subgroup Γ) →
      a * b = b * a := by
    intro R a b ha hb
    have := inactive R (sec_1_pgroup_mem_cp_proved _ r hr R.isPGroup') ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this
  refine ⟨?_, abel⟩
  obtain ⟨R⟩ : Nonempty (Sylow r Γ) := inferInstance
  -- the normalizer of `R` centralizes it, so Burnside's transfer applies
  have hNC : normalizer ((R : Subgroup Γ) : Set Γ) ≤ centralizer ((R : Subgroup Γ) : Set Γ) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hxab, ⟨k, hk⟩, hbord⟩ := exists_pPart_mul hr x
    have haN : a ∈ normalizer ((R : Subgroup Γ) : Set Γ) := (zpowers_le.mpr hx) ha
    have hbN : b ∈ normalizer ((R : Subgroup Γ) : Set Γ) := (zpowers_le.mpr hx) hb
    have haR : a ∈ (R : Subgroup Γ) := by
      have hza : IsPGroup r (zpowers a) := IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
      have hsup : IsPGroup r (zpowers a ⊔ (R : Subgroup Γ) : Subgroup Γ) :=
        hza.to_sup_of_normal_right' R.isPGroup' (zpowers_le.mpr haN)
      rw [← R.is_maximal' hsup le_sup_right]
      exact mem_sup_left (mem_zpowers a)
    have hbc : ∀ y ∈ (R : Subgroup Γ), b * y = y * b := by
      set H : Subgroup Γ := (R : Subgroup Γ) ⊔ zpowers b with hH
      have hHN : H ≤ normalizer ((R : Subgroup Γ) : Set Γ) :=
        sup_le le_normalizer (zpowers_le.mpr hbN)
      set R' : Subgroup H := (R : Subgroup Γ).subgroupOf H with hR'
      have : R'.Normal := ⟨fun n hn g => (mem_normalizer_iff.mp (hHN g.2) (n : Γ)).mp hn⟩
      have hbH : b ∈ H := mem_sup_right (mem_zpowers b)
      have hRH : (R : Subgroup Γ) ≤ H := le_sup_left
      -- the quotient by `R` is generated by the image of `b`
      have cyc : ∀ h : H, ∃ i : ℤ, (QuotientGroup.mk h : H ⧸ R')
          = QuotientGroup.mk (⟨b, hbH⟩ : H) ^ i := by
        intro h
        have hmem : (h : Γ) ∈ zpowers b ⊔ (R : Subgroup Γ) := by rw [sup_comm]; exact h.2
        have this : (h : Γ) ∈ ((zpowers b ⊔ (R : Subgroup Γ) : Subgroup Γ) : Set Γ) := hmem
        rw [coe_mul_of_left_le_normalizer_right _ _ (zpowers_le.mpr hbN)] at this
        obtain ⟨u, ⟨i, rfl⟩, v, hv, huv⟩ := this
        refine ⟨i, ?_⟩
        have e : h = (⟨b, hbH⟩ : H) ^ i * ⟨v, hRH hv⟩ := Subtype.ext (by simpa using huv.symm)
        have e1 : (QuotientGroup.mk (⟨v, hRH hv⟩ : H) : H ⧸ R') = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hv
        rw [e, QuotientGroup.mk_mul, e1, mul_one, QuotientGroup.mk_zpow]
      have hindex : ¬ r ∣ R'.index := by
        intro hdvd
        have hgen : zpowers (QuotientGroup.mk (⟨b, hbH⟩ : H) : H ⧸ R') = ⊤ := by
          refine top_le_iff.mp fun q _ => ?_
          obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨i, hi⟩ := cyc h
          exact ⟨i, hi.symm⟩
        have hcard : R'.index = orderOf (QuotientGroup.mk (⟨b, hbH⟩ : H) : H ⧸ R') := by
          rw [index_eq_card, ← card_top, ← hgen, Nat.card_zpowers]
        have h2 : orderOf (QuotientGroup.mk (⟨b, hbH⟩ : H) : H ⧸ R') ∣ orderOf b := by
          have h3 := orderOf_map_dvd (QuotientGroup.mk' R') (⟨b, hbH⟩ : H)
          rwa [orderOf_mk] at h3
        exact hbord (hdvd.trans (hcard ▸ h2))
      have hR'p : IsPGroup r R' := R.isPGroup'.comap_subtype
      have hCp : InCp H r := by
        refine ⟨hR'p.toSylow hindex, (inferInstance : R'.Normal), ?_⟩
        change commutator H ≤ R'
        refine commutator_le_of_normal_of_comm R' fun u v => ?_
        obtain ⟨i, hi⟩ := cyc u
        obtain ⟨j, hj⟩ := cyc v
        rw [hi, hj, ← zpow_add, ← zpow_add, add_comm]
      intro y hy
      have := inactive H hCp ⟨b, hbH⟩ ⟨y, hRH hy⟩
      exact congrArg Subtype.val this
    rw [mem_centralizer_iff]
    intro y hy
    have h1 : y * a = a * y := abel R y a hy haR
    have h2 : b * y = y * b := hbc y hy
    rw [hxab, ← mul_assoc, h1, mul_assoc, ← h2, mul_assoc]
  have hcompl := MonoidHom.ker_transferSylow_isComplement' R hNC
  refine ⟨(MonoidHom.transferSylow R hNC).ker, inferInstance, ?_, ?_⟩
  · intro hdvd
    exact R.not_dvd_index (hcompl.index_eq_card ▸ hdvd)
  · obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp R.isPGroup')
    exact ⟨k, by rw [hcompl.symm.index_eq_card, hk]⟩

theorem lem_3_3_proved (Γ : Type) [Group Γ] [Finite Γ] (h : OutsideAllCp Γ) :
    ∃ p q : ℕ, p ≠ q ∧ IsActivePrime Γ p ∧ IsActivePrime Γ q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hother⟩ : ∃ p : ℕ, p.Prime ∧ ∀ r, r.Prime → r ≠ p → ¬ IsActivePrime Γ r := by
    by_cases hex : ∃ p, IsActivePrime Γ p
    · obtain ⟨p, hpa⟩ := hex
      exact ⟨p, hpa.1, fun r _ hne hra => hcon r p hne hra hpa⟩
    · exact ⟨2, Nat.prime_two, fun r _ _ hra => hex ⟨r, hra⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  apply h p hp
  set s := (Nat.card Γ).primeFactors.erase p with hs
  have hsprime : ∀ r ∈ s, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
  have data : ∀ r ∈ s, HasNormalPComplement r Γ ∧ ∀ R : Sylow r Γ, ∀ a b : Γ,
      a ∈ (R : Subgroup Γ) → b ∈ (R : Subgroup Γ) → a * b = b * a := fun r hr =>
    isActivePrime_of_sylow (hsprime r hr) (hother r (hsprime r hr) (Finset.ne_of_mem_erase hr))
  choose! N hNnormal hNcard k hk using fun r hr => (data r hr).1
  set M : Subgroup Γ := s.inf N with hM
  have : M.Normal := by
    refine ⟨fun m hm g => ?_⟩
    rw [hM, mem_finsetInf] at hm ⊢
    exact fun r hr => (hNnormal r hr).conj_mem m (hm r hr) g
  -- `M` is a `p`-group containing every Sylow `p`-subgroup
  have hMp : IsPGroup p M := by
    have : ∀ r : ℕ, r.Prime → r ∣ Nat.card M → r = p := by
      intro r hr hdvd
      by_contra hne
      have hrs : r ∈ s := Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
        ⟨hr, hdvd.trans (card_subgroup_dvd_card M), Nat.card_pos.ne'⟩⟩
      exact hNcard r hrs (hdvd.trans (card_dvd_of_le (Finset.inf_le hrs)))
    exact IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
      (fun {r} hr hdvd => this r hr hdvd))
  obtain ⟨P⟩ : Nonempty (Sylow p Γ) := inferInstance
  have hPM : (P : Subgroup Γ) ≤ M := by
    intro a ha
    rw [hM, mem_finsetInf]
    intro r hr
    have := hNnormal r hr
    refine (mem_iff_not_dvd_orderOf (hsprime r hr) (hNcard r hr) (hk r hr) a).mpr fun hdvd => ?_
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp P.isPGroup') ⟨a, ha⟩
    rw [orderOf_mk] at hj
    have : r ∣ p := (hsprime r hr).dvd_of_dvd_pow (hj ▸ hdvd)
    exact (Finset.ne_of_mem_erase hr) ((Nat.prime_dvd_prime_iff_eq (hsprime r hr) hp).mp this)
  have heq : M = P := P.is_maximal' hMp hPM
  refine ⟨P, heq ▸ (inferInstance : M.Normal), ?_⟩
  rw [← heq, hM]
  intro c hc
  rw [mem_finsetInf]
  intro r hr
  have : Fact r.Prime := ⟨hsprime r hr⟩
  have := hNnormal r hr
  -- `Γ ⧸ N r` is a quotient of an abelian Sylow subgroup
  obtain ⟨R⟩ : Nonempty (Sylow r Γ) := inferInstance
  have hquot : IsPGroup r (Γ ⧸ N r) := IsPGroup.of_card (n := k r) (by
    rw [← index_eq_card, hk r hr])
  have htop : (R.mapSurjective (QuotientGroup.mk'_surjective (N r)) : Subgroup (Γ ⧸ N r)) = ⊤ :=
    ((R.mapSurjective (QuotientGroup.mk'_surjective (N r))).is_maximal' (hquot.to_subgroup ⊤)
      le_top).symm
  have rep : ∀ g : Γ, ∃ a ∈ (R : Subgroup Γ), (QuotientGroup.mk' (N r)) a = QuotientGroup.mk g := by
    intro g
    have : (QuotientGroup.mk g : Γ ⧸ N r) ∈ (R : Subgroup Γ).map (QuotientGroup.mk' (N r)) := by
      have h1 : (QuotientGroup.mk g : Γ ⧸ N r) ∈
          (R.mapSurjective (QuotientGroup.mk'_surjective (N r)) : Subgroup (Γ ⧸ N r)) := by
        rw [htop]; trivial
      exact h1
    exact this
  refine (commutator_le_of_normal_of_comm (N r) fun x y => ?_) hc
  obtain ⟨a, ha, hax⟩ := rep x
  obtain ⟨b, hb, hby⟩ := rep y
  rw [← hax, ← hby, ← map_mul, ← map_mul, (data r hr).2 R a b ha hb]

set_option linter.unusedVariables false in
theorem thm_1_1_III_active_prime_proved (Γ : Type) [Group Γ] [Finite Γ] (h : OutsideAllCp Γ)
    (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ p : ℕ, p ≠ ℓ ∧ IsActivePrime Γ p := by
  obtain ⟨p, q, hne, hp, hq⟩ := lem_3_3_proved Γ h
  by_cases hpl : p = ℓ
  · exact ⟨q, fun hql => hne (hpl.trans hql.symm), hq⟩
  · exact ⟨p, hpl, hp⟩

theorem sec_3_2_nilpotent_case_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (h : InCp Γ p) (hna : ¬ IsAbelianGroup Γ) (hnil : Group.IsNilpotent Γ) :
    ∃ P A : Subgroup Γ, P.Normal ∧ A.Normal ∧ IsPGroup p P ∧ ¬ IsAbelianGroup P ∧
      IsAbelianGroup A ∧ ¬ p ∣ Nat.card A ∧ Subgroup.IsComplement' P A := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, A, hPn, hP, hA, hcard, hcompl⟩ := (sec_1_cp_semidirect_proved Γ p hp).mp h
  have := hPn
  -- in a nilpotent group `p'`-elements centralize the normal `p`-subgroup
  have normalSylow := ((Group.isNilpotent_of_finite_tfae (G := Γ)).out 1 4).mp hnil
  have commutes : ∀ u ∈ P, ∀ a ∈ A, Commute u a := by
    intro u hu a ha
    set C : Subgroup Γ := centralizer (P : Set Γ) with hC
    have : C.Normal := by rw [hC]; infer_instance
    -- every Sylow subgroup for another prime centralizes `P`
    have others : ∀ r : ℕ, r.Prime → r ≠ p → ¬ r ∣ C.index := by
      intro r hr hne hdvd
      have : Fact r.Prime := ⟨hr⟩
      obtain ⟨S⟩ : Nonempty (Sylow r Γ) := inferInstance
      have hSn : (S : Subgroup Γ).Normal := normalSylow r ⟨hr⟩ S
      have hdisj : Disjoint P (S : Subgroup Γ) :=
        IsPGroup.disjoint_of_ne p r (Ne.symm hne) _ _ hP S.isPGroup'
      have hle : (S : Subgroup Γ) ≤ C := by
        intro s hs
        rw [hC, mem_centralizer_iff]
        intro x hx
        exact (commute_of_normal_of_disjoint P (S : Subgroup Γ) hPn hSn hdisj x s hx hs).eq
      exact S.not_dvd_index (hdvd.trans (index_dvd_of_le hle))
    have hindex : C.index = p ^ C.index.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (index_ne_zero_of_finite)
        (fun {r} hr hdvd => by_contra fun hne => others r hr hne hdvd)
    have haC : a ∈ C := by
      have h1 : orderOf (QuotientGroup.mk' C a) ∣ p ^ C.index.primeFactorsList.length := by
        rw [← hindex]; exact orderOf_dvd_natCard _
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp h1
      have h2 : orderOf (QuotientGroup.mk' C a) ∣ Nat.card A :=
        (orderOf_map_dvd _ _).trans (by rw [← orderOf_mk a ha]; exact orderOf_dvd_natCard _)
      have hj0 : j = 0 := by
        by_contra h0
        exact hcard ((dvd_pow_self p h0).trans (hj ▸ h2))
      rw [hj0, pow_zero, orderOf_eq_one_iff] at hj
      exact (QuotientGroup.eq_one_iff a).mp hj
    exact (mem_centralizer_iff.mp haC u hu)
  have decomp : ∀ g : Γ, ∃ u ∈ P, ∃ a ∈ A, g = u * a := by
    intro g
    obtain ⟨⟨u, a⟩, hua⟩ := hcompl.surjective g
    exact ⟨u, u.2, a, a.2, hua.symm⟩
  have hAn : A.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨u, hu, a, ha, rfl⟩ := decomp g
    have h1 : a * x * a⁻¹ ∈ A := mul_mem (mul_mem ha hx) (inv_mem ha)
    have e : u * a * x * (u * a)⁻¹ = u * (a * x * a⁻¹) * u⁻¹ := by group
    rw [e, (commutes u hu _ h1).eq, mul_inv_cancel_right]
    exact h1
  refine ⟨P, A, hPn, hAn, hP, fun hPab => hna fun x y => ?_, hA, hcard, hcompl⟩
  obtain ⟨u, hu, a, ha, rfl⟩ := decomp x
  obtain ⟨v, hv, b, hb, rfl⟩ := decomp y
  have huv : Commute u v := congrArg Subtype.val (hPab ⟨u, hu⟩ ⟨v, hv⟩)
  have hab : Commute a b := congrArg Subtype.val (hA ⟨a, ha⟩ ⟨b, hb⟩)
  have h1 : Commute u (v * b) := huv.mul_right (commutes u hu b hb)
  have h2 : Commute a (v * b) := (commutes v hv a ha).symm.mul_right hab
  exact (h1.mul_left h2).eq

theorem subcase_II_B_commutator_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (h : IsPGroup p Γ) (hna : ¬ IsAbelianGroup Γ) :
    ∃ a b : Γ, ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : center Γ ≠ ⊤ := by
    intro htop
    refine hna fun x y => ?_
    exact (mem_center_iff.mp (htop ▸ mem_top x) y).symm
  have : Nontrivial (Γ ⧸ center Γ) := by
    obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
    exact ⟨⟨QuotientGroup.mk x, 1, fun h1 => hx ((QuotientGroup.eq_one_iff x).mp h1)⟩⟩
  have hq : IsPGroup p (Γ ⧸ center Γ) := h.to_quotient _
  have := hq.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : center (Γ ⧸ center Γ))
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (z : Γ ⧸ center Γ)
  have haZ : a ∉ center Γ := by
    intro hmem
    exact hz (Subtype.ext (ha ▸ (QuotientGroup.eq_one_iff a).mpr hmem))
  have central : ∀ g : Γ, ⁅a, g⁆ ∈ center Γ := by
    intro g
    refine (QuotientGroup.eq_one_iff _).mp ?_
    have hc := mem_center_iff.mp z.2 (QuotientGroup.mk g)
    rw [← ha] at hc
    have : (QuotientGroup.mk' (center Γ)) ⁅a, g⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr hc.symm
    exact this
  obtain ⟨b, hb⟩ : ∃ b : Γ, ⁅a, b⁆ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact haZ (mem_center_iff.mpr fun g =>
      (commutatorElement_eq_one_iff_mul_comm.mp (hall g)).symm)
  -- a power of `a` gives a commutator of order `p`
  have power : ∀ n : ℕ, ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hc := mem_center_iff.mp (central b)
      calc ⁅a ^ (n + 1), b⁆ = a * ⁅a ^ n, b⁆ * a⁻¹ * ⁅a, b⁆ := by
            simp only [commutatorElement_def, pow_succ']; group
        _ = ⁅a, b⁆ ^ (n + 1) := by
            have hpow : a * ⁅a, b⁆ ^ n = ⁅a, b⁆ ^ n * a :=
              (Commute.pow_right (hc a) n).eq
            rw [ih, hpow, mul_inv_cancel_right, pow_succ]
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp h) ⁅a, b⁆
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, orderOf_eq_one_iff] at hk
    exact hb hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨a ^ p ^ j, b, ?_, ?_⟩
  · rw [power]; exact pow_mem (central b) _
  · rw [power, orderOf_pow, hk, Nat.gcd_eq_right (pow_dvd_pow p (Nat.le_succ j)), pow_succ,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]

set_option linter.unusedVariables false in
theorem sec_4_squares_central_proved (Γ : Type) [Group Γ] [Finite Γ] (h2 : IsPGroup 2 Γ)
    (hcl : commutator Γ ≤ Subgroup.center Γ) (hz : Nat.card (Subgroup.center Γ) = 2) (x : Γ) :
    x ^ 2 ∈ Subgroup.center Γ := by
  refine mem_center_iff.mpr fun y => ?_
  set c : Γ := ⁅x, y⁆ with hc
  have hcmem : c ∈ center Γ := hcl (commutator_mem_commutator (mem_top x) (mem_top y))
  have hc2 : c ^ 2 = 1 := by
    have : (⟨c, hcmem⟩ : center Γ) ^ 2 = 1 := hz ▸ pow_card_eq_one'
    exact congrArg Subtype.val this
  have swap : x * y = c * (y * x) := by rw [hc, commutatorElement_def]; group
  have central : ∀ g : Γ, g * c = c * g := mem_center_iff.mp hcmem
  have : x ^ 2 * y = y * x ^ 2 := by
    calc x ^ 2 * y = x * (x * y) := by rw [pow_two, mul_assoc]
      _ = x * c * (y * x) := by rw [swap, mul_assoc]
      _ = c * (x * y) * x := by rw [central x]; simp only [mul_assoc]
      _ = c ^ 2 * (y * x ^ 2) := by rw [swap, pow_two, pow_two]; simp only [mul_assoc]
      _ = y * x ^ 2 := by rw [hc2, one_mul]
  exact this.symm

set_option linter.unusedVariables false in
theorem thm_1_2_class_III_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (P Q : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hQna : ¬ IsAbelianGroup Q) (hcompl : Subgroup.IsComplement' P Q)
    (h : ¬ IsAbelianGroup P ∨ ∃ q ∈ Q, ∃ x ∈ P, q * x * q⁻¹ ≠ x) : OutsideAllCp Γ := by
  intro r hr hCp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  unfold IsAbelianGroup at hQna
  push Not at hQna
  obtain ⟨a, b, hab⟩ := hQna
  have hab' : (a : Γ) * b ≠ b * a := fun e => hab (Subtype.ext e)
  have commQ : IsPGroup 2 (⁅Q, Q⁆ : Subgroup Γ) := hQ.to_le (by
    rw [commutator_le]
    intro u hu v hv
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv))
  have hr2 : r = 2 := prime_unique_of_noncomm hab' a.2 b.2 hr Nat.prime_two
    (isPGroup_commutator_of_inCp hCp Q) commQ
  subst hr2
  rcases h with hPna | ⟨q, hq, x, hx, hne⟩
  · unfold IsAbelianGroup at hPna
    push Not at hPna
    obtain ⟨u, v, huv⟩ := hPna
    have huv' : (u : Γ) * v ≠ v * u := fun e => huv (Subtype.ext e)
    have commP : IsPGroup p (⁅P, P⁆ : Subgroup Γ) := hP.to_le (by
      rw [commutator_le]
      intro s hs t ht
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hs ht) (inv_mem hs)) (inv_mem ht))
    exact hp2 (prime_unique_of_noncomm huv' u.2 v.2 hp Nat.prime_two commP
      (isPGroup_commutator_of_inCp hCp P))
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcP : ⁅q, x⁆ ∈ P := by
      rw [commutatorElement_def]
      exact mul_mem (Normal.conj_mem inferInstance x hx q) (inv_mem hx)
    obtain ⟨S, -, hS⟩ := hCp
    have hcS : ⁅q, x⁆ ∈ (S : Subgroup Γ) := hS (commutator_mem_commutator (mem_top q) (mem_top x))
    have hd := IsPGroup.disjoint_of_ne p 2 hp2 _ _ hP S.isPGroup'
    have := disjoint_def.mp hd hcP hcS
    rw [commutatorElement_eq_one_iff_mul_comm] at this
    exact hne (by rw [this, mul_inv_cancel_right])

end GroupMatching
