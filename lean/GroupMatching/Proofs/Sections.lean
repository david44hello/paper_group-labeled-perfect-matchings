/-
Fixed-point-free abelian sections of non-nilpotent and non-solvable finite groups, from
Frobenius's normal p-complement theorem.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Algebra
public import GroupMatching.Proofs.Frobenius

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement

/-- In a finite `p`-group `Q ≠ 1` there is a characteristic proper subgroup with elementary abelian
quotient: the preimage of the `p`-th powers of the abelianization. -/
lemma exists_elementary_quotient {Q : Type} [Group Q] [Finite Q] [Nontrivial Q] {p : ℕ}
    (hp : p.Prime) (hQ : IsPGroup p Q) :
    ∃ Φ : Subgroup Q, Φ ≠ ⊤ ∧ (∀ σ : MulAut Q, ∀ y ∈ Φ, σ y ∈ Φ) ∧
      (∀ a b : Q, ⁅a, b⁆ ∈ Φ) ∧ (∀ a : Q, a ^ p ∈ Φ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent Q := hQ.isNilpotent
  set T : Subgroup (Abelianization Q) := (powMonoidHom p : Abelianization Q →* Abelianization Q).range
    with hT
  refine ⟨T.comap Abelianization.of, ?_, ?_, ?_, ?_⟩
  · intro htop
    have hsurj : Function.Surjective (Abelianization.of : Q →* Abelianization Q) :=
      QuotientGroup.mk_surjective
    have hTtop : T = ⊤ := by
      refine top_le_iff.mp fun t _ => ?_
      obtain ⟨q, rfl⟩ := hsurj t
      have : q ∈ T.comap Abelianization.of := htop ▸ mem_top q
      exact this
    have hinj : Function.Injective (powMonoidHom p : Abelianization Q →* Abelianization Q) :=
      Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp (hT ▸ hTtop))
    have : Nontrivial (Abelianization Q) := by
      have h := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := Q)
      obtain ⟨q, -, hq⟩ := IsConcreteLE.exists_of_lt h
      refine ⟨⟨Abelianization.of q, 1, fun h1 => hq ?_⟩⟩
      rw [← Abelianization.ker_of]; exact h1
    have hA : IsPGroup p (Abelianization Q) := hQ.of_surjective Abelianization.of hsurj
    obtain ⟨k, hk, hkc⟩ := hA.nontrivial_iff_card.mp inferInstance
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := Abelianization Q) p
      (hkc ▸ dvd_pow_self p hk.ne')
    have : t = 1 := hinj (by
      rw [powMonoidHom_apply, powMonoidHom_apply, one_pow, ← ht, pow_orderOf_eq_one])
    rw [this, orderOf_one] at ht
    exact hp.one_lt.ne ht
  · intro σ y hy
    obtain ⟨s, hs⟩ := hy
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective s
    refine ⟨Abelianization.of (σ q), ?_⟩
    have h := congrArg (Abelianization.map (σ.toMonoidHom : Q →* Q)) hs
    change Abelianization.map (σ.toMonoidHom : Q →* Q) (Abelianization.of q ^ p)
      = Abelianization.map (σ.toMonoidHom : Q →* Q) (Abelianization.of y) at h
    rw [map_pow, Abelianization.map_of, Abelianization.map_of] at h
    exact h
  · intro a b
    rw [mem_comap, map_commutatorElement, (commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _))]
    exact one_mem _
  · intro a
    exact ⟨Abelianization.of a, by rw [powMonoidHom_apply, map_pow]⟩

/-- A `p'`-element normalizing but not centralizing a `p`-subgroup yields a fixed-point-free
elementary abelian `p`-section. -/
theorem hasFixedPointFreeSection_of_not_frobenius {Γ : Type} [Group Γ] [Finite Γ] {p : ℕ}
    (hp : p.Prime) (h : ¬ FrobeniusCondition p Γ) : HasFixedPointFreeSection Γ p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  unfold FrobeniusCondition at h
  push Not at h
  obtain ⟨Q, hQ, x, hxQ, hxord, y, hyQ, hxy⟩ := h
  -- a smallest `x`-invariant subgroup of `Q` on which `x` acts non-trivially
  let Bad : Subgroup Γ → Prop := fun R =>
    R ≤ Q ∧ (∀ r, r ∈ R ↔ x * r * x⁻¹ ∈ R) ∧ ∃ r ∈ R, x * r * x⁻¹ ≠ r
  have hQbad : Bad Q := ⟨le_rfl, mem_normalizer_iff.mp hxQ, y, hyQ, hxy⟩
  obtain ⟨R, hRbad, hmin⟩ : ∃ R, Bad R ∧ ∀ R', Bad R' → Nat.card R ≤ Nat.card R' := by
    have hex : ∃ n, ∃ R, Bad R ∧ Nat.card R = n := ⟨_, Q, hQbad, rfl⟩
    obtain ⟨R, hR, hn⟩ := Nat.find_spec hex
    exact ⟨R, hR, fun R' hR' => hn ▸ Nat.find_min' hex ⟨R', hR', rfl⟩⟩
  obtain ⟨hRQ, hRx, r0, hr0, hr0x⟩ := hRbad
  have hRp : IsPGroup p R := hQ.to_le hRQ
  have : Nontrivial R := by
    refine ⟨⟨⟨r0, hr0⟩, 1, fun h1 => hr0x ?_⟩⟩
    have : r0 = 1 := congrArg Subtype.val h1
    rw [this, mul_one, mul_inv_cancel]
  obtain ⟨Φ, hΦtop, hΦchar, hΦcomm, hΦpow⟩ := exists_elementary_quotient hp hRp
  have hxR : x ∈ normalizer (R : Set Γ) := mem_normalizer_iff.mpr hRx
  -- conjugation by `x` as an automorphism of `R`
  set σ : MulAut R := R.normalizerMonoidHom ⟨x, hxR⟩ with hσ
  have hσv : ∀ r : R, (σ r : Γ) = x * r * x⁻¹ := fun r => rfl
  set F : Subgroup Γ := Φ.map R.subtype with hF
  have hFR : F ≤ R := map_subtype_le Φ
  have mem_F : ∀ r : R, (r : Γ) ∈ F ↔ r ∈ Φ := fun r =>
    mem_map_iff_mem R.subtype_injective
  have hFx : ∀ f ∈ F, x * f * x⁻¹ ∈ F := by
    rintro f ⟨f0, hf0, rfl⟩
    exact (mem_F (σ f0)).mpr (hΦchar σ f0 hf0)
  have hFinv : ∀ f, f ∈ F ↔ x * f * x⁻¹ ∈ F := by
    have hle : F.map (MulAut.conj x).toMonoidHom ≤ F := by
      rintro _ ⟨f, hf, rfl⟩; exact hFx f hf
    have heq : F.map (MulAut.conj x).toMonoidHom = F :=
      eq_of_le_of_card_ge hle (card_map_of_injective (MulAut.conj x).injective).ge
    intro f
    refine ⟨hFx f, fun hf => ?_⟩
    rw [← heq] at hf
    obtain ⟨f', hf', e⟩ := hf
    exact (MulAut.conj x).injective e ▸ hf'
  -- `x` centralizes `Φ`
  have hcen : ∀ f ∈ F, x * f * x⁻¹ = f := by
    intro f hf
    by_contra hne
    have hbad : Bad F := ⟨hFR.trans hRQ, hFinv, f, hf, hne⟩
    have hlt : Nat.card F < Nat.card R := by
      refine lt_of_le_of_ne (card_le_of_le hFR) fun he => hΦtop ?_
      have : F = R := eq_of_le_of_card_ge hFR he.ge
      refine top_le_iff.mp fun r _ => (mem_F r).mp ?_
      rw [this]; exact r.2
    exact absurd (hmin F hbad) (not_le.mpr hlt)
  -- the quotient `V = R / Φ`
  have : Φ.Normal := by
    refine ⟨fun f hf g => ?_⟩
    have : g * f * g⁻¹ = ⁅g, f⁆ * f := by rw [commutatorElement_def]; group
    rw [this]
    exact mul_mem (hΦcomm g f) hf
  have hcommV : ∀ a b : R ⧸ Φ, a * b = b * a := by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Φ a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Φ b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hΦcomm a b)
  have hpowV : ∀ a : R ⧸ Φ, a ^ p = 1 := by
    intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Φ a
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hΦpow a)
  -- `x` acts non-trivially on `V`
  have hxn : x ^ orderOf x = 1 := pow_orderOf_eq_one x
  have hcop : ∀ c : Γ, c ∈ R → c ^ orderOf x = 1 → c = 1 := by
    intro c hc hcn
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hRp) ⟨c, hc⟩
    rw [orderOf_mk] at hk
    have h1 : orderOf c ∣ orderOf x := orderOf_dvd_of_pow_eq_one hcn
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, orderOf_eq_one_iff] at hk
      exact hk
    · exact absurd ((dvd_pow_self p h0.ne').trans (hk ▸ h1)) hxord
  have hmove : ∃ v : R, ¬ (σ v) * v⁻¹ ∈ Φ := by
    by_contra hall
    push Not at hall
    apply hr0x
    set r : R := ⟨r0, hr0⟩ with hr
    set c : Γ := (x * r0 * x⁻¹) * r0⁻¹ with hc
    have hcF : c ∈ F := (mem_F (σ r * r⁻¹)).mpr (hall r)
    have hxc : x * c * x⁻¹ = c := hcen c hcF
    have hiter : ∀ n : ℕ, x ^ n * r0 * (x ^ n)⁻¹ = c ^ n * r0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : x ^ (n + 1) * r0 * (x ^ (n + 1))⁻¹ = x * (x ^ n * r0 * (x ^ n)⁻¹) * x⁻¹ := by
          rw [pow_succ']; group
        have hxcn : x * c ^ n * x⁻¹ = c ^ n := by
          rw [← conj_pow, hxc]
        have e2 : x * (c ^ n * r0) * x⁻¹ = (x * c ^ n * x⁻¹) * (x * r0 * x⁻¹) := by group
        have e3 : x * r0 * x⁻¹ = c * r0 := by rw [hc]; group
        calc x ^ (n + 1) * r0 * (x ^ (n + 1))⁻¹ = x * (c ^ n * r0) * x⁻¹ := by rw [e, ih]
          _ = c ^ n * (c * r0) := by
            rw [e2, hxcn]
            exact congrArg (c ^ n * ·) e3
          _ = c ^ (n + 1) * r0 := by simp only [pow_succ, mul_assoc]
    have h1 := hiter (orderOf x)
    rw [hxn, one_mul, inv_one, mul_one] at h1
    have h2 : c ^ orderOf x = 1 := by
      have := congrArg (· * r0⁻¹) h1
      simpa using this.symm
    have h3 : c = 1 := hcop c (hFR hcF) h2
    rw [hc, mul_inv_eq_one] at h3
    exact h3
  -- the ambient subgroup `H = ⟨R, x⟩` and the normal subgroup `N = Φ`
  set H : Subgroup Γ := R ⊔ zpowers x with hH
  have hRH : R ≤ H := le_sup_left
  have hxH : x ∈ H := mem_sup_right (mem_zpowers x)
  have hHR : H ≤ normalizer (R : Set Γ) := sup_le le_normalizer (zpowers_le.mpr hxR)
  have hHF : H ≤ normalizer (F : Set Γ) := by
    refine sup_le (fun r hr => ?_) (zpowers_le.mpr (mem_normalizer_iff.mpr hFinv))
    rw [mem_normalizer_iff]
    intro f
    have conj : ∀ (s : R) (g : Γ), g ∈ F → (s : Γ) * g * (s : Γ)⁻¹ ∈ F := by
      rintro s g ⟨g0, hg0, rfl⟩
      exact (mem_F (s * g0 * s⁻¹)).mpr (Normal.conj_mem inferInstance g0 hg0 s)
    refine ⟨conj ⟨r, hr⟩ f, fun hf => ?_⟩
    have := conj ⟨r, hr⟩⁻¹ _ hf
    have e : ((⟨r, hr⟩⁻¹ : R) : Γ) * (r * f * r⁻¹) * (((⟨r, hr⟩⁻¹ : R) : Γ))⁻¹ = f := by
      simp only [InvMemClass.coe_inv]; group
    rwa [e] at this
  set N : Subgroup H := F.subgroupOf H with hN
  have : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    exact (mem_normalizer_iff.mp (hHF g.2) (n : Γ)).mp hn
  set incl : R →* H := inclusion hRH with hincl
  set q : H →* H ⧸ N := QuotientGroup.mk' N with hq
  have hq1 : ∀ r : R, q (incl r) = 1 ↔ r ∈ Φ := by
    intro r
    rw [hq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hN, mem_subgroupOf]
    exact mem_F r
  set f : R →* H ⧸ N := q.comp incl with hf
  have hfΦ : ∀ r ∈ Φ, f r = 1 := fun r hr => (hq1 r).mpr hr
  set fbar : R ⧸ Φ →* H ⧸ N := QuotientGroup.lift Φ f hfΦ with hfbar
  have hfinj : Function.Injective fbar := by
    rw [injective_iff_map_eq_one]
    intro v hv
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective Φ v
    exact (QuotientGroup.eq_one_iff _).mpr ((hq1 r).mp hv)
  set a : H ⧸ N := q ⟨x, hxH⟩ with ha
  have hact : ∀ r : R, a * f r * a⁻¹ = f (σ r) := by
    intro r
    rw [ha, hf, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg q (Subtype.ext rfl)
  -- the image of `v ↦ σ v * v⁻¹`
  have hcomm : ∀ s t : R, f s * f t = f t * f s := by
    intro s t
    have := congrArg fbar (hcommV (QuotientGroup.mk' Φ s) (QuotientGroup.mk' Φ t))
    rw [map_mul, map_mul] at this
    exact this
  have hpow : ∀ s : R, f s ^ p = 1 := by
    intro s
    have := congrArg fbar (hpowV (QuotientGroup.mk' Φ s))
    rw [map_pow, map_one] at this
    exact this
  set δ : R →* H ⧸ N :=
    { toFun := fun v => f (σ v) * (f v)⁻¹
      map_one' := by simp
      map_mul' := fun u v => by
        have c : Commute (f (σ v) * (f v)⁻¹) ((f u)⁻¹) := by
          refine Commute.inv_right ?_
          exact Commute.mul_left (hcomm _ _) (Commute.inv_left (hcomm _ _))
        rw [map_mul, map_mul, map_mul, mul_inv_rev]
        calc f (σ u) * f (σ v) * ((f v)⁻¹ * (f u)⁻¹)
            = f (σ u) * ((f (σ v) * (f v)⁻¹) * (f u)⁻¹) := by group
          _ = f (σ u) * ((f u)⁻¹ * (f (σ v) * (f v)⁻¹)) := by rw [c.eq]
          _ = f (σ u) * (f u)⁻¹ * (f (σ v) * (f v)⁻¹) := by group } with hδ
  have hδf : ∀ v, δ v = f (σ v * v⁻¹) := fun v => by
    change f (σ v) * (f v)⁻¹ = _
    rw [map_mul, map_inv]
  refine ⟨H, N, inferInstance, δ.range, a, hp, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hmove
    intro hbot
    have h1 : δ v ∈ δ.range := ⟨v, rfl⟩
    rw [hbot, mem_bot, hδf] at h1
    exact hv ((hq1 _).mp h1)
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [hδf, hδf]; exact hcomm _ _
  · rintro _ ⟨u, rfl⟩
    rw [hδf]; exact hpow _
  · rintro _ ⟨u, rfl⟩
    refine ⟨σ u, ?_⟩
    rw [hδf, hδf, hact, map_mul σ, map_inv σ]
  · rintro _ ⟨v, rfl⟩ hfix
    -- a fixed element has trivial norm and order dividing `p`
    set n := orderOf x with hn
    set w : H ⧸ N := δ v with hw
    have han : a ^ n = 1 := by
      rw [ha, ← map_pow]
      have : (⟨x, hxH⟩ : H) ^ n = 1 := Subtype.ext (by simp [hn, pow_orderOf_eq_one])
      rw [this, map_one]
    have hσiter : ∀ (i : ℕ) (r : R), a ^ i * f r * (a ^ i)⁻¹ = f ((σ ^ i) r) := by
      intro i
      induction i with
      | zero => intro r; simp
      | succ i ih =>
        intro r
        have e : a ^ (i + 1) * f r * (a ^ (i + 1))⁻¹ = a * (a ^ i * f r * (a ^ i)⁻¹) * a⁻¹ := by
          rw [pow_succ']; group
        rw [e, ih, hact, pow_succ', MulAut.mul_apply]
    have hwfix : ∀ i : ℕ, a ^ i * w * (a ^ i)⁻¹ = w := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have e : a ^ (i + 1) * w * (a ^ (i + 1))⁻¹ = a * (a ^ i * w * (a ^ i)⁻¹) * a⁻¹ := by
          rw [pow_succ']; group
        rw [e, ih, hfix]
    -- telescoping
    have htel : ∀ k : ℕ, w ^ k = f ((σ ^ k) v) * (f v)⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : w = f ((σ ^ (k + 1)) v) * (f ((σ ^ k) v))⁻¹ := by
          have h1 := hwfix k
          have h2 : a ^ k * w * (a ^ k)⁻¹ = (a ^ k * f (σ v) * (a ^ k)⁻¹) * (a ^ k * f v * (a ^ k)⁻¹)⁻¹ := by
            rw [hw]
            change a ^ k * (f (σ v) * (f v)⁻¹) * (a ^ k)⁻¹ = _
            group
          rw [h2, hσiter, hσiter, ← MulAut.mul_apply, ← pow_succ] at h1
          exact h1.symm
        rw [pow_succ']
        conv_lhs => arg 1; rw [hk]
        rw [ih]
        group
    have hσn : σ ^ n = 1 := by
      rw [hσ, ← map_pow]
      have : (⟨x, hxR⟩ : normalizer (R : Set Γ)) ^ n = 1 :=
        Subtype.ext (by simp [hn, pow_orderOf_eq_one])
      rw [this, map_one]
    have hwn : w ^ n = 1 := by
      rw [htel, hσn, MulAut.one_apply, mul_inv_cancel]
    have hwp : w ^ p = 1 := by rw [hw, hδf]; exact hpow _
    have h1 : orderOf w ∣ n := orderOf_dvd_of_pow_eq_one hwn
    have h2 : orderOf w ∣ p := orderOf_dvd_of_pow_eq_one hwp
    rcases (Nat.dvd_prime hp).mp h2 with h3 | h3
    · exact orderOf_eq_one_iff.mp h3
    · exact absurd (h3 ▸ h1) hxord

lemma mem_finsetInf {Γ : Type} [Group Γ] {s : Finset ℕ} {N : ℕ → Subgroup Γ} {x : Γ} :
    x ∈ s.inf N ↔ ∀ r ∈ s, x ∈ N r := by
  rw [Finset.inf_eq_iInf]
  simp only [Subgroup.mem_iInf]

/-- Normal `p`-complements for every prime in `s`, with trivial intersection of orders, make a
group solvable. -/
lemma isSolvable_of_complements {Γ : Type} [Group Γ] [Finite Γ] (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (N : ℕ → Subgroup Γ)
    (hN : ∀ p ∈ s, (N p).Normal ∧ ¬ p ∣ Nat.card (N p) ∧ ∃ k, (N p).index = p ^ k)
    (hcore : Group.IsSolvable (s.inf N : Subgroup Γ)) : Group.IsSolvable Γ := by
  classical
  -- adding one complement at a time keeps the quotient solvable
  have step : ∀ t : Finset ℕ, t ⊆ s → Group.IsSolvable (t.inf N : Subgroup Γ) → Group.IsSolvable Γ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ h
      rw [Finset.inf_empty] at h
      exact Group.isSolvable_of_surjective (f := (topEquiv : (⊤ : Subgroup Γ) ≃* Γ).toMonoidHom)
        topEquiv.surjective
    | insert p t hpt ih =>
      intro hsub h
      refine ih (fun q hq => hsub (Finset.mem_insert_of_mem hq)) ?_
      have hp := hs p (hsub (Finset.mem_insert_self p t))
      obtain ⟨hnormal, -, k, hk⟩ := hN p (hsub (Finset.mem_insert_self p t))
      have : (N p).Normal := hnormal
      have : Fact p.Prime := ⟨hp⟩
      have hquot : IsPGroup p (Γ ⧸ N p) := IsPGroup.of_card (n := k) (by rw [← index_eq_card, hk])
      have : Group.IsNilpotent (Γ ⧸ N p) := hquot.isNilpotent
      rw [Finset.inf_insert] at h
      set M : Subgroup Γ := t.inf N with hM
      set g : M →* Γ ⧸ N p := (QuotientGroup.mk' (N p)).comp M.subtype with hg
      have : Group.IsSolvable (N p ⊓ M : Subgroup Γ) := h
      refine Group.isSolvable_of_ker_le_range (inclusion (inf_le_right : N p ⊓ M ≤ M)) g fun m hm => ?_
      have hmN : (m : Γ) ∈ N p := (QuotientGroup.eq_one_iff _).mp hm
      exact ⟨⟨m, hmN, m.2⟩, Subtype.ext rfl⟩
  exact step s le_rfl hcore

/-- A finite group of prime-power order, or one whose order has no prime factor, is solvable. -/
lemma isSolvable_of_isPGroup {Γ : Type} [Group Γ] [Finite Γ] {p : ℕ} (hp : p.Prime)
    (h : IsPGroup p Γ) : Group.IsSolvable Γ := by
  have : Fact p.Prime := ⟨hp⟩
  have := h.isNilpotent
  infer_instance

/-- Proposition 5.3, the section of a non-nilpotent group. -/
theorem prop_5_3_section_proved (Γ : Type) [Group Γ] [Finite Γ] (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ p : ℕ, p.Prime ∧ HasFixedPointFreeSection Γ p := by
  classical
  by_contra hcon
  push Not at hcon
  apply hnn
  -- every prime has a normal complement, so every Sylow subgroup is normal
  have comp : ∀ p : ℕ, p.Prime → HasNormalPComplement p Γ := fun p hp =>
    hasNormalPComplement_of_frobeniusCondition hp
      (by_contra fun h => hcon p hp (hasFixedPointFreeSection_of_not_frobenius hp h))
  refine ((Group.isNilpotent_of_finite_tfae (G := Γ)).out 1 4).mpr fun p hpF P => ?_
  have hp : p.Prime := hpF.out
  have : Fact p.Prime := hpF
  set s := (Nat.card Γ).primeFactors.erase p with hs
  have hsprime : ∀ r ∈ s, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
  choose! N hNnormal hNcard k hk using fun r (hr : r ∈ s) => comp r (hsprime r hr)
  set M : Subgroup Γ := s.inf N with hM
  have : M.Normal := by
    refine ⟨fun m hm g => ?_⟩
    rw [hM, mem_finsetInf] at hm ⊢
    exact fun r hr => (hNnormal r hr).conj_mem m (hm r hr) g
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
  have hMp : IsPGroup p M := by
    have : ∀ r : ℕ, r.Prime → r ∣ Nat.card M → r = p := by
      intro r hr hdvd
      by_contra hne
      have hrs : r ∈ s := Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
        ⟨hr, hdvd.trans (card_subgroup_dvd_card M), Nat.card_pos.ne'⟩⟩
      exact hNcard r hrs (hdvd.trans (card_dvd_of_le (Finset.inf_le hrs)))
    exact IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
      (fun {r} hr hdvd => this r hr hdvd))
  rw [← P.is_maximal' hMp hPM]
  infer_instance

/-- Proposition 5.3, the odd section of a non-solvable group. -/
theorem prop_5_3_odd_section_proved (Γ : Type) [Group Γ] [Finite Γ] (h : ¬ Group.IsSolvable Γ) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ HasFixedPointFreeSection Γ p := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  set s := (Nat.card Γ).primeFactors.erase 2 with hs
  have hsprime : ∀ r ∈ s, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
  have comp : ∀ r ∈ s, HasNormalPComplement r Γ := fun r hr => by
    have hr2 := (hsprime r hr).odd_of_ne_two (Finset.ne_of_mem_erase hr)
    exact hasNormalPComplement_of_frobeniusCondition (hsprime r hr)
      (by_contra fun hf => hcon r (hsprime r hr) hr2
        (hasFixedPointFreeSection_of_not_frobenius (hsprime r hr) hf))
  choose! N hNnormal hNcard k hk using comp
  refine isSolvable_of_complements s hsprime N
    (fun r hr => ⟨hNnormal r hr, hNcard r hr, k r, hk r hr⟩) ?_
  set M : Subgroup Γ := s.inf N with hM
  have hM2 : IsPGroup 2 M := by
    have : ∀ r : ℕ, r.Prime → r ∣ Nat.card M → r = 2 := by
      intro r hr hdvd
      by_contra hne
      have hrs : r ∈ s := Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
        ⟨hr, hdvd.trans (card_subgroup_dvd_card M), Nat.card_pos.ne'⟩⟩
      exact hNcard r hrs (hdvd.trans (card_dvd_of_le (Finset.inf_le hrs)))
    exact IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
      (fun {r} hr hdvd => this r hr hdvd))
  exact isSolvable_of_isPGroup Nat.prime_two hM2

/-- Proposition 5.3, the even section, from the odd order theorem. -/
theorem prop_5_3_even_section_proved (hFT : FeitThompson) (Γ : Type) [Group Γ] [Finite Γ]
    (h : ¬ Group.IsSolvable Γ) : HasFixedPointFreeSection Γ 2 := by
  by_contra hcon
  apply h
  obtain ⟨N, hN, hodd, k, hk⟩ := hasNormalPComplement_of_frobeniusCondition (G := Γ) Nat.prime_two
    (by_contra fun hf => hcon (hasFixedPointFreeSection_of_not_frobenius Nat.prime_two hf))
  refine isSolvable_of_complements {2} (by simp [Nat.prime_two]) (fun _ => N)
    (fun p hp => ?_) ?_
  · rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨hN, hodd, k, hk⟩
  · rw [Finset.inf_singleton]
    exact hFT N (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hodd))

end GroupMatching
