/-
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Frobenius's normal `p`-complement theorem: if every element of order prime to `p` that normalizes
a `p`-subgroup centralizes it, then the group has a normal `p`-complement.
The proof controls fusion in a Sylow `p`-subgroup by induction on the index of the subgroup moved,
and then applies the focal subgroup theorem.
-/
module

public import Mathlib.GroupTheory.Focal
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Abelianization.Finite

@[expose] public section

open Subgroup
open scoped Pointwise commutatorElement

namespace GroupMatching

universe u

variable {G : Type u} [Group G] {p : ℕ}

/-- `G` has a normal `p`-complement: a normal subgroup of order prime to `p` and `p`-power index. -/
def HasNormalPComplement (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ ¬ p ∣ Nat.card N ∧ ∃ k, N.index = p ^ k

/-- Every element of order prime to `p` that normalizes a `p`-subgroup centralizes it. -/
def FrobeniusCondition (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ Q : Subgroup G, IsPGroup p Q → ∀ x ∈ normalizer (Q : Set G), ¬ p ∣ orderOf x →
    ∀ y ∈ Q, x * y * x⁻¹ = y

/-- An element of finite order is a product of its `p`-part and its `p'`-part. -/
lemma exists_pPart_mul [Finite G] (hp : p.Prime) (g : G) :
    ∃ a ∈ zpowers g, ∃ b ∈ zpowers g, g = a * b ∧ (∃ k, orderOf a = p ^ k) ∧ ¬ p ∣ orderOf b := by
  have h0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  have hcop : Nat.Coprime (p ^ k) m := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
  have hbez : ((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) m + (m : ℤ) * Nat.gcdB (p ^ k) m = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  set s := Nat.gcdA (p ^ k) m
  set t := Nat.gcdB (p ^ k) m
  have hg : (g : G) ^ (orderOf g : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
  refine ⟨g ^ ((m : ℤ) * t), zpow_mem (mem_zpowers g) _, g ^ (((p ^ k : ℕ) : ℤ) * s),
    zpow_mem (mem_zpowers g) _, ?_, ?_, ?_⟩
  · rw [← zpow_add, add_comm, hbez, zpow_one]
  · have : (g ^ ((m : ℤ) * t)) ^ (p ^ k) = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      have e : (m : ℤ) * t * ((p ^ k : ℕ) : ℤ) = (orderOf g : ℤ) * t := by
        rw [hkm]; push_cast; ring
      rw [e, zpow_mul, hg, one_zpow]
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one this)
    exact ⟨j, hj⟩
  · have : (g ^ (((p ^ k : ℕ) : ℤ) * s)) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      have e : ((p ^ k : ℕ) : ℤ) * s * (m : ℤ) = (orderOf g : ℤ) * s := by
        rw [hkm]; push_cast; ring
      rw [e, zpow_mul, hg, one_zpow]
    intro hdvd
    exact hm (hdvd.trans (orderOf_dvd_of_pow_eq_one this))

lemma FrobeniusCondition.to_subgroup (h : FrobeniusCondition p G) (K : Subgroup G) :
    FrobeniusCondition p K := by
  intro Q hQ x hx hord y hy
  have hQ' : IsPGroup p (Q.map K.subtype) := hQ.map K.subtype
  have hx' : (x : G) ∈ normalizer ((Q.map K.subtype : Subgroup G) : Set G) := by
    rw [mem_normalizer_iff] at hx ⊢
    intro g
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨x * q * x⁻¹, (hx q).mp hq, by simp⟩
    · rintro ⟨q, hq, hqg⟩
      have hg : g = ((x⁻¹ * q * x : K) : G) := by
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        have : (q : G) = x * g * (x : G)⁻¹ := hqg
        rw [this]; group
      refine ⟨x⁻¹ * q * x, (hx _).mpr ?_, hg.symm⟩
      have e : x * (x⁻¹ * q * x) * x⁻¹ = q := by group
      rw [e]; exact hq
  have := h _ hQ' (x : G) hx' (by rwa [orderOf_coe]) (y : G) ⟨y, hy, rfl⟩
  exact Subtype.ext (by simpa using this)

section Fusion

variable [Finite G]

/-- Under the Frobenius condition, conjugation of a `p`-subgroup `T` by an element of its
normalizer agrees on `T` with conjugation by an element of a Sylow `p`-subgroup of the
normalizer. -/
lemma exists_mem_sylow_normalizer [Fact p.Prime] (h : FrobeniusCondition p G) (T : Subgroup G)
    (hT : IsPGroup p T) (S : Sylow p (normalizer (T : Set G))) (n : G)
    (hn : n ∈ normalizer (T : Set G)) :
    ∃ v : normalizer (T : Set G), v ∈ S ∧ ∀ t ∈ T, n * t * n⁻¹ = (v : G) * t * (v : G)⁻¹ := by
  have hp : p.Prime := Fact.out
  let M : Subgroup G := normalizer (T : Set G)
  let C : Subgroup M := (centralizer (T : Set G)).subgroupOf M
  have memC : ∀ x : M, x ∈ C ↔ ∀ t ∈ T, (x : G) * t * (x : G)⁻¹ = t := by
    intro x
    change x ∈ (centralizer (T : Set G)).subgroupOf M ↔ _
    rw [mem_subgroupOf, mem_centralizer_iff]
    refine ⟨fun hx t ht => ?_, fun hx t ht => ?_⟩
    · rw [← hx t ht, mul_inv_cancel_right]
    · have := hx t ht
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  have conjT : ∀ (x : M) (t : G), t ∈ T → (x : G) * t * (x : G)⁻¹ ∈ T :=
    fun x t ht => (mem_normalizer_iff.mp x.2 t).mp ht
  have : C.Normal := by
    refine ⟨fun c hc g => (memC _).mpr fun t ht => ?_⟩
    have h1 : (g⁻¹ : G) * t * (g : G) ∈ T := by simpa using conjT g⁻¹ t ht
    have h2 := (memC c).mp hc _ h1
    calc (((g * c * g⁻¹ : M)) : G) * t * (((g * c * g⁻¹ : M)) : G)⁻¹
        = (g : G) * ((c : G) * ((g : G)⁻¹ * t * g) * (c : G)⁻¹) * (g : G)⁻¹ := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
      _ = t := by rw [h2]; group
  have hquot : IsPGroup p (M ⧸ C) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C q
    obtain ⟨a, -, b, hb, hxab, ⟨k, hk⟩, hbord⟩ := exists_pPart_mul hp x
    have hbC : b ∈ C := by
      refine (memC b).mpr fun t ht => ?_
      exact h T hT (b : G) b.2 (by rwa [orderOf_coe]) t ht
    refine ⟨k, ?_⟩
    have : QuotientGroup.mk' C x = QuotientGroup.mk' C a := by
      rw [hxab, map_mul, (QuotientGroup.eq_one_iff b).mpr hbC |> fun e =>
        show QuotientGroup.mk' C b = 1 from e, mul_one]
    rw [this, ← map_pow, ← hk, pow_orderOf_eq_one, map_one]
  have htop : (S.mapSurjective (QuotientGroup.mk'_surjective C) : Subgroup (M ⧸ C)) = ⊤ := by
    have htopP : IsPGroup p (⊤ : Subgroup (M ⧸ C)) := hquot.to_subgroup ⊤
    exact ((S.mapSurjective (QuotientGroup.mk'_surjective C)).is_maximal' htopP le_top).symm
  have hmem : QuotientGroup.mk' C ⟨n, hn⟩ ∈ (S : Subgroup M).map (QuotientGroup.mk' C) := by
    have : QuotientGroup.mk' C ⟨n, hn⟩ ∈
        (S.mapSurjective (QuotientGroup.mk'_surjective C) : Subgroup (M ⧸ C)) := by
      rw [htop]; trivial
    exact this
  obtain ⟨v, hv, hvn⟩ := hmem
  refine ⟨v, (show v ∈ (S : Subgroup M) from hv), fun t ht => ?_⟩
  have hc : v⁻¹ * ⟨n, hn⟩ ∈ C := QuotientGroup.eq.mp hvn
  have := (memC _).mp hc t ht
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at this
  calc n * t * n⁻¹ = (v : G) * ((v : G)⁻¹ * n * t * ((v : G)⁻¹ * n)⁻¹) * (v : G)⁻¹ := by group
    _ = (v : G) * t * (v : G)⁻¹ := by rw [this]

/-- Control of fusion: under the Frobenius condition, if `g` conjugates a subgroup `R` of a Sylow
`p`-subgroup `P` into `P`, then it acts on `R` as some element of `P`. -/
theorem exists_mem_conj_eq [Fact p.Prime] (h : FrobeniusCondition p G) (P : Sylow p G) :
    ∀ (R : Subgroup G), R ≤ P → ∀ g : G, (∀ r ∈ R, g * r * g⁻¹ ∈ (P : Subgroup G)) →
      ∃ w ∈ (P : Subgroup G), ∀ r ∈ R, g * r * g⁻¹ = w * r * w⁻¹ := by
  have hp : p.Prime := Fact.out
  suffices H : ∀ (n : ℕ) (R : Subgroup G), Nat.card P - Nat.card R = n → R ≤ P → ∀ g : G,
      (∀ r ∈ R, g * r * g⁻¹ ∈ (P : Subgroup G)) →
        ∃ w ∈ (P : Subgroup G), ∀ r ∈ R, g * r * g⁻¹ = w * r * w⁻¹ from
    fun R hR g hg => H _ R rfl hR g hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hn hRP g hg
    by_cases hRtop : R = (P : Subgroup G)
    · -- `g` normalizes `P`
      have hgN : g ∈ normalizer ((P : Subgroup G) : Set G) := by
        have hle : (P : Subgroup G).map (MulAut.conj g).toMonoidHom ≤ P := by
          rintro y ⟨x, hx, rfl⟩
          exact hg x (hRtop ▸ hx)
        have heq : (P : Subgroup G).map (MulAut.conj g).toMonoidHom = P :=
          Subgroup.eq_of_le_of_card_ge hle
            (le_of_eq (card_map_of_injective (MulAut.conj g).injective).symm)
        rw [mem_normalizer_iff]
        intro x
        constructor
        · intro hx; exact hle ⟨x, hx, rfl⟩
        · intro hx
          have hx' : g * x * g⁻¹ ∈ (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
            rw [heq]; exact hx
          obtain ⟨y, hy, hyx⟩ := hx'
          have : y = x := (MulAut.conj g).injective hyx
          exact this ▸ hy
      obtain ⟨a, ha, b, hb, hgab, ⟨k, hk⟩, hbord⟩ := exists_pPart_mul hp g
      set N := normalizer ((P : Subgroup G) : Set G) with hN
      have haN : a ∈ N := (zpowers_le.mpr hgN) ha
      have hbN : b ∈ N := (zpowers_le.mpr hgN) hb
      have haP : a ∈ (P : Subgroup G) := by
        have hza : IsPGroup p (zpowers a) := IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
        have hsup : IsPGroup p (zpowers a ⊔ (P : Subgroup G) : Subgroup G) :=
          hza.to_sup_of_normal_right' P.isPGroup' (zpowers_le.mpr haN)
        have := P.is_maximal' hsup le_sup_right
        rw [← this]
        exact mem_sup_left (mem_zpowers a)
      have hbcen : ∀ y ∈ (P : Subgroup G), b * y * b⁻¹ = y :=
        fun y hy => h _ P.isPGroup' b hbN hbord y hy
      refine ⟨a, haP, fun r hr => ?_⟩
      have hr' : r ∈ (P : Subgroup G) := hRP hr
      calc g * r * g⁻¹ = a * (b * r * b⁻¹) * a⁻¹ := by rw [hgab]; group
        _ = a * r * a⁻¹ := by rw [hbcen r hr']
    · -- `R` is a proper subgroup of `P`
      have hRlt : R < (P : Subgroup G) := lt_of_le_of_ne hRP hRtop
      have hRp : IsPGroup p R := P.isPGroup'.to_le hRP
      set S : Subgroup G := R.map (MulAut.conj g).toMonoidHom with hS
      have hSP : S ≤ (P : Subgroup G) := by
        rintro y ⟨x, hx, rfl⟩; exact hg x hx
      have hSp : IsPGroup p S := hRp.map _
      -- a conjugate `T` of `R` in `P` whose normalizer in `P` is Sylow in its normalizer
      obtain ⟨T, z, hTP, hTz, hTsyl⟩ : ∃ (T : Subgroup G) (z : G), T ≤ (P : Subgroup G) ∧
          (∀ x, x ∈ T ↔ z⁻¹ * x * z ∈ S) ∧
          ∃ Q : Sylow p (normalizer (T : Set G)),
            ∀ q : normalizer (T : Set G), q ∈ Q ↔ (q : G) ∈ (P : Subgroup G) := by
        obtain ⟨Q0⟩ : Nonempty (Sylow p (normalizer (S : Set G))) := inferInstance
        have hQ0p : IsPGroup p ((Q0 : Subgroup (normalizer (S : Set G))).map
            (normalizer (S : Set G)).subtype) := Q0.isPGroup'.map _
        obtain ⟨P1, hP1⟩ := hQ0p.exists_le_sylow
        have hSQ0 : S ≤ (Q0 : Subgroup (normalizer (S : Set G))).map
            (normalizer (S : Set G)).subtype := by
          have hSN : S ≤ normalizer (S : Set G) := le_normalizer
          have : (S.subgroupOf (normalizer (S : Set G))).Normal := normal_in_normalizer
          have hsub : IsPGroup p (S.subgroupOf (normalizer (S : Set G))) :=
            hSp.comap_subtype
          have hle : S.subgroupOf (normalizer (S : Set G)) ≤ Q0 := by
            have hsup := Q0.isPGroup'.to_sup_of_normal_right hsub
            have := Q0.is_maximal' hsup le_sup_left
            rw [← this]; exact le_sup_right
          intro x hx
          exact ⟨⟨x, hSN hx⟩, hle (mem_subgroupOf.mpr hx), rfl⟩
        obtain ⟨z, hz⟩ := MulAction.exists_smul_eq G P1 P
        set T : Subgroup G := S.map (MulAut.conj z).toMonoidHom with hT
        have hTz : ∀ x, x ∈ T ↔ z⁻¹ * x * z ∈ S := by
          intro x
          constructor
          · rintro ⟨s, hs, rfl⟩
            have : z⁻¹ * (z * s * z⁻¹) * z = s := by group
            simpa [MulAut.conj_apply, this] using hs
          · intro hx
            exact ⟨z⁻¹ * x * z, hx, by simp [MulAut.conj_apply]; group⟩
        have conjP1 : ∀ x ∈ (P1 : Subgroup G), z * x * z⁻¹ ∈ (P : Subgroup G) := by
          intro x hx
          rw [← hz, Sylow.smul_def]
          change z * x * z⁻¹ ∈ MulAut.conj z • (P1 : Subgroup G)
          exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj z) _ hx
        have hTP : T ≤ (P : Subgroup G) := by
          rintro y ⟨s, hs, rfl⟩
          obtain ⟨q, hq, rfl⟩ := hSQ0 hs
          exact conjP1 _ (hP1 ⟨q, hq, rfl⟩)
        refine ⟨T, z, hTP, hTz, ?_⟩
        -- the normalizer of `T` in `P` has order at least that of a Sylow subgroup
        let M : Subgroup G := normalizer (T : Set G)
        let PM : Subgroup M := (P : Subgroup G).subgroupOf M
        have hPMp : IsPGroup p PM := P.isPGroup'.comap_subtype
        obtain ⟨Q1, hQ1⟩ := hPMp.exists_le_sylow
        have conjN : ∀ x ∈ normalizer (S : Set G), z * x * z⁻¹ ∈ M := by
          intro x hx
          change _ ∈ normalizer (T : Set G)
          rw [mem_normalizer_iff]
          intro t
          rw [hTz, hTz]
          have e : z⁻¹ * (z * x * z⁻¹ * t * (z * x * z⁻¹)⁻¹) * z = x * (z⁻¹ * t * z) * x⁻¹ := by group
          rw [e]
          exact mem_normalizer_iff.mp hx _
        let f : ↥(Q0 : Subgroup (normalizer (S : Set G))) → PM := fun q =>
          ⟨⟨z * ((q : normalizer (S : Set G)) : G) * z⁻¹, conjN _ (q : normalizer (S : Set G)).2⟩,
            mem_subgroupOf.mpr (conjP1 _ (hP1 ⟨q, q.2, rfl⟩))⟩
        have hf : Function.Injective f := by
          intro a b hab
          have := congrArg (fun y : PM => ((y : M) : G)) hab
          simp only [f] at this
          exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel this)))
        have hcardQ : Nat.card Q1 ≤ Nat.card PM := by
          have hNS : Nat.card (normalizer (S : Set G)) = Nat.card M := by
            refine Nat.card_congr (Equiv.ofBijective
              (fun x : normalizer (S : Set G) => (⟨z * (x : G) * z⁻¹, conjN _ x.2⟩ : M)) ⟨?_, ?_⟩)
            · intro a b hab
              have := congrArg (fun y : M => (y : G)) hab
              exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
            · intro y
              have hy : z⁻¹ * (y : G) * z ∈ normalizer (S : Set G) := by
                rw [mem_normalizer_iff]
                intro s
                have h1 := mem_normalizer_iff.mp y.2 (z * s * z⁻¹)
                rw [hTz, hTz] at h1
                have e1 : z⁻¹ * (z * s * z⁻¹) * z = s := by group
                have e2 : z⁻¹ * ((y : G) * (z * s * z⁻¹) * (y : G)⁻¹) * z
                    = z⁻¹ * (y : G) * z * s * (z⁻¹ * (y : G) * z)⁻¹ := by group
                rwa [e1, e2] at h1
              exact ⟨⟨_, hy⟩, Subtype.ext (by simp; group)⟩
          have hQ0Q1 : Nat.card (Q0 : Subgroup (normalizer (S : Set G))) = Nat.card Q1 := by
            rw [Q0.card_eq_multiplicity, Q1.card_eq_multiplicity, hNS]
          rw [← hQ0Q1]
          exact Nat.card_le_card_of_injective f hf
        have hPMQ : PM = Q1 := Subgroup.eq_of_le_of_card_ge hQ1 hcardQ
        refine ⟨Q1, fun q => ?_⟩
        change q ∈ (Q1 : Subgroup M) ↔ _
        rw [← hPMQ]
        exact mem_subgroupOf
      obtain ⟨Q, hQ⟩ := hTsyl
      have hTp : IsPGroup p T := P.isPGroup'.to_le hTP
      -- `y = z * g` conjugates `R` onto `T`
      set y : G := z * g with hy
      have hyR : ∀ x, y * x * y⁻¹ ∈ T ↔ x ∈ R := by
        intro x
        rw [hTz]
        have e : z⁻¹ * (y * x * y⁻¹) * z = g * x * g⁻¹ := by rw [hy]; group
        rw [e]
        constructor
        · rintro ⟨r, hr, hrx⟩
          have : r = x := (MulAut.conj g).injective hrx
          exact this ▸ hr
        · intro hx; exact ⟨x, hx, rfl⟩
      -- the claim for a map from a subgroup of `P` onto `T`
      have toT : ∀ (R' : Subgroup G), R' ≤ (P : Subgroup G) → Nat.card R' = Nat.card R →
          ∀ y' : G, (∀ x, y' * x * y'⁻¹ ∈ T ↔ x ∈ R') →
            ∃ w ∈ (P : Subgroup G), ∀ r ∈ R', y' * r * y'⁻¹ = w * r * w⁻¹ := by
        intro R' hR'P hcardR' y' hy'
        have hR'lt : R' < (P : Subgroup G) := by
          refine lt_of_le_of_ne hR'P fun hEq => hRtop ?_
          exact Subgroup.eq_of_le_of_card_ge hRP (by rw [← hcardR', hEq])
        have hR'p : IsPGroup p R' := P.isPGroup'.to_le hR'P
        -- `NR`, the normalizer of `R'` in `P`, is strictly larger than `R'`
        set NR : Subgroup G := (P : Subgroup G) ⊓ normalizer (R' : Set G) with hNR
        have hR'NR : R' ≤ NR := le_inf hR'P le_normalizer
        have hlt : R' < NR := by
          refine lt_of_le_of_ne hR'NR fun hEq => ?_
          have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
          have hNC : NormalizerCondition (P : Subgroup G) := Group.normalizerCondition_of_isNilpotent
          have hne : R'.subgroupOf (P : Subgroup G) < ⊤ := by
            refine lt_of_le_of_ne le_top fun htop => ?_
            exact hR'lt.not_ge (subgroupOf_eq_top.mp htop)
          have hlt' := hNC _ hne
          obtain ⟨a, haN, haR⟩ := IsConcreteLE.exists_of_lt hlt'
          apply haR
          rw [mem_subgroupOf, hEq]
          refine ⟨a.2, mem_normalizer_iff.mpr fun x => ?_⟩
          constructor
          · intro hx
            have hxP : x ∈ (P : Subgroup G) := hR'P hx
            exact (mem_normalizer_iff.mp haN ⟨x, hxP⟩).mp (mem_subgroupOf.mpr hx)
          · intro hx
            have hxP : x ∈ (P : Subgroup G) := by
              have h1 : (a : G)⁻¹ * ((a : G) * x * (a : G)⁻¹) * (a : G) ∈ (P : Subgroup G) :=
                mul_mem (mul_mem (inv_mem a.2) (hR'P hx)) a.2
              have e : (a : G)⁻¹ * ((a : G) * x * (a : G)⁻¹) * (a : G) = x := by group
              rwa [e] at h1
            exact mem_subgroupOf.mp ((mem_normalizer_iff.mp haN ⟨x, hxP⟩).mpr (mem_subgroupOf.mpr hx))
        have hNRP : NR ≤ (P : Subgroup G) := inf_le_left
        have hmeas : Nat.card P - Nat.card NR < n := by
          have h1 : Nat.card R' < Nat.card NR := by
            refine lt_of_not_ge fun hge => hlt.ne (Subgroup.eq_of_le_of_card_ge hR'NR hge)
          have h2 : Nat.card NR ≤ Nat.card P := Subgroup.card_le_of_le hNRP
          change Nat.card P - Nat.card NR < n
          omega
        -- `y'` maps `NR` into the normalizer of `T`; move it into `P` there
        have conjNR : ∀ x ∈ NR, y' * x * y'⁻¹ ∈ normalizer (T : Set G) := by
          intro x hx
          rw [mem_normalizer_iff]
          intro t
          set s := y'⁻¹ * t * y' with hs
          have ht : t = y' * s * y'⁻¹ := by rw [hs]; group
          have e : y' * x * y'⁻¹ * t * (y' * x * y'⁻¹)⁻¹ = y' * (x * s * x⁻¹) * y'⁻¹ := by
            rw [ht]; group
          rw [e, ht, hy', hy']
          exact mem_normalizer_iff.mp hx.2 s
        let M : Subgroup G := normalizer (T : Set G)
        set f : NR →* M :=
          { toFun := fun x => ⟨y' * (x : G) * y'⁻¹, conjNR x x.2⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun a b => Subtype.ext (by
              change y' * ((a : G) * (b : G)) * y'⁻¹ = (y' * (a : G) * y'⁻¹) * (y' * (b : G) * y'⁻¹)
              group) } with hf
        have hNRp : IsPGroup p NR := P.isPGroup'.to_le hNRP
        have hrange : IsPGroup p f.range := by
          rw [f.range_eq_map]
          exact (hNRp.to_subgroup ⊤).map f
        obtain ⟨Q2, hQ2⟩ := hrange.exists_le_sylow
        obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M Q2 Q
        have hmove : ∀ x ∈ NR, (m : G) * (y' * x * y'⁻¹) * (m : G)⁻¹ ∈ (P : Subgroup G) := by
          intro x hx
          have h1 : f ⟨x, hx⟩ ∈ (Q2 : Subgroup M) := hQ2 ⟨_, rfl⟩
          have h2 : m * f ⟨x, hx⟩ * m⁻¹ ∈ Q := by
            rw [← hm, Sylow.smul_def]
            change m * f ⟨x, hx⟩ * m⁻¹ ∈ MulAut.conj m • (Q2 : Subgroup M)
            exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj m) _ h1
          exact (hQ _).mp h2
        obtain ⟨w, hwP, hw⟩ := ih _ hmeas NR rfl hNRP ((m : G) * y') (by
          intro x hx
          have e : (m : G) * y' * x * ((m : G) * y')⁻¹ = (m : G) * (y' * x * y'⁻¹) * (m : G)⁻¹ := by group
          rw [e]; exact hmove x hx)
        obtain ⟨v, hvQ, hv⟩ := exists_mem_sylow_normalizer h T hTp Q ((m : G)⁻¹) (inv_mem m.2)
        have hvP : (v : G) ∈ (P : Subgroup G) := (hQ v).mp hvQ
        refine ⟨(v : G) * w, mul_mem hvP hwP, fun r hr => ?_⟩
        have hrNR : r ∈ NR := hR'NR hr
        have hwr : w * r * w⁻¹ = (m : G) * (y' * r * y'⁻¹) * (m : G)⁻¹ := by
          rw [← hw r hrNR]; group
        have hyrT : y' * r * y'⁻¹ ∈ T := (hy' r).mpr hr
        have hwrT : w * r * w⁻¹ ∈ T := by
          rw [hwr]; exact (mem_normalizer_iff.mp m.2 _).mp hyrT
        calc y' * r * y'⁻¹ = (m : G)⁻¹ * (w * r * w⁻¹) * ((m : G)⁻¹)⁻¹ := by rw [hwr]; group
          _ = (v : G) * (w * r * w⁻¹) * (v : G)⁻¹ := hv _ hwrT
          _ = (v : G) * w * r * ((v : G) * w)⁻¹ := by group
      -- apply it to `R` (via `y`) and to `S` (via `z`)
      obtain ⟨w1, hw1P, hw1⟩ := toT R hRP rfl y hyR
      have hzS : ∀ x, z * x * z⁻¹ ∈ T ↔ x ∈ S := by
        intro x
        rw [hTz]
        have e : z⁻¹ * (z * x * z⁻¹) * z = x := by group
        rw [e]
      obtain ⟨w2, hw2P, hw2⟩ := toT S hSP
        (by rw [hS]; exact card_map_of_injective (MulAut.conj g).injective) z hzS
      refine ⟨w2⁻¹ * w1, mul_mem (inv_mem hw2P) hw1P, fun r hr => ?_⟩
      have hs : g * r * g⁻¹ ∈ S := ⟨r, hr, rfl⟩
      have h1 : y * r * y⁻¹ = w2 * (g * r * g⁻¹) * w2⁻¹ := by
        rw [← hw2 _ hs, hy]; group
      have h2 : w1 * r * w1⁻¹ = w2 * (g * r * g⁻¹) * w2⁻¹ := by rw [← hw1 r hr, h1]
      calc g * r * g⁻¹ = w2⁻¹ * (w2 * (g * r * g⁻¹) * w2⁻¹) * w2 := by group
        _ = w2⁻¹ * (w1 * r * w1⁻¹) * w2 := by rw [h2]
        _ = w2⁻¹ * w1 * r * (w2⁻¹ * w1)⁻¹ := by group

end Fusion

/-- In a group with a normal `p`-complement `N`, the elements of `N` are those of order prime to
`p`. -/
lemma mem_iff_not_dvd_orderOf [Finite G] (hp : p.Prime) {N : Subgroup G} [N.Normal]
    (hN : ¬ p ∣ Nat.card N) {k : ℕ} (hk : N.index = p ^ k) (x : G) :
    x ∈ N ↔ ¬ p ∣ orderOf x := by
  constructor
  · intro hx h
    exact hN (h.trans (by rw [← orderOf_mk x hx]; exact orderOf_dvd_natCard _))
  · intro hx
    have h1 : orderOf (QuotientGroup.mk' N x) ∣ p ^ k := by
      rw [← hk]; exact orderOf_dvd_natCard _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp h1
    have h2 : orderOf (QuotientGroup.mk' N x) ∣ orderOf x := orderOf_map_dvd _ _
    have hj0 : j = 0 := by
      by_contra h0
      exact hx ((dvd_pow_self p h0).trans (hj ▸ h2))
    rw [hj0, pow_zero, orderOf_eq_one_iff] at hj
    exact (QuotientGroup.eq_one_iff x).mp hj

/-- **Frobenius's normal `p`-complement theorem.** -/
theorem hasNormalPComplement_of_frobeniusCondition [Finite G] (hp : p.Prime)
    (h : FrobeniusCondition p G) : HasNormalPComplement p G := by
  have : Fact p.Prime := ⟨hp⟩
  suffices H : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      FrobeniusCondition p G → HasNormalPComplement p G from H _ G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn h
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    by_cases hP : (P : Subgroup G) = ⊥
    · refine ⟨⊤, inferInstance, ?_, 0, by simp⟩
      rw [card_top]
      intro hdvd
      have := P.dvd_card_of_dvd_card hdvd
      rw [show Nat.card P = 1 from by rw [hP]; exact card_bot] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    -- the focal subgroup of `P` lies in the commutator subgroup of `P`
    have hfocal : (P : Subgroup G).focalSubgroup ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
      refine (closure_le _).mpr ?_
      rintro c ⟨hcP, x, hxP, u, rfl⟩
      have hux : u * x⁻¹ * u⁻¹ ∈ (P : Subgroup G) := by
        have : u * x⁻¹ * u⁻¹ = x⁻¹ * ⁅x, u⁆ := by rw [commutatorElement_def]; group
        rw [this]; exact mul_mem (inv_mem hxP) hcP
      have hRP : zpowers x⁻¹ ≤ (P : Subgroup G) := zpowers_le.mpr (inv_mem hxP)
      obtain ⟨w, hwP, hw⟩ := exists_mem_conj_eq h P (zpowers x⁻¹) hRP u (by
        rintro r ⟨i, rfl⟩
        change u * x⁻¹ ^ i * u⁻¹ ∈ (P : Subgroup G)
        rw [← conj_zpow]
        exact zpow_mem hux i)
      have e : ⁅x, u⁆ = ⁅x, w⁆ := by
        have e1 : ∀ v : G, ⁅x, v⁆ = x * (v * x⁻¹ * v⁻¹) := by
          intro v; rw [commutatorElement_def]; group
        rw [e1, e1, hw x⁻¹ (mem_zpowers _)]
      rw [e]
      exact commutator_mem_commutator hxP hwP
    have hnotle : ¬ (P : Subgroup G) ≤ _root_.commutator G := by
      intro hle
      have h1 : (P : Subgroup G) ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
        refine le_trans ?_ hfocal
        rw [← commutator_inf_eq_focalSubgroup P]
        exact le_inf hle le_rfl
      have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
      have : Nontrivial (P : Subgroup G) := (nontrivial_iff_ne_bot _).mpr hP
      have h2 := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := (P : Subgroup G))
      refine h2.ne (top_le_iff.mp fun a _ => ?_)
      have h3 : (a : G) ∈ (_root_.commutator (P : Subgroup G)).map (P : Subgroup G).subtype := by
        rw [map_subtype_commutator]; exact h1 a.2
      obtain ⟨b, hb, hba⟩ := h3
      have : b = a := Subtype.ext hba
      exact this ▸ hb
    -- a normal subgroup of index a non-trivial power of `p`
    set A := Abelianization G with hA
    obtain ⟨a, m, hm, ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := Nat.card A) Nat.card_pos.ne' p hp.ne_one
    set T : Subgroup A := (powMonoidHom (p ^ a) : A →* A).range with hT
    have hTm : ∀ t ∈ T, t ^ m = 1 := by
      rintro t ⟨s, rfl⟩
      rw [powMonoidHom_apply, ← pow_mul, ← ham, pow_card_eq_one']
    have hTcard : ¬ p ∣ Nat.card T := by
      intro hdvd
      obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p hdvd
      have : orderOf (t : A) ∣ m := orderOf_dvd_of_pow_eq_one (hTm _ t.2)
      rw [orderOf_coe, ht] at this
      exact hm this
    obtain ⟨x, hxP, hxc⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hfx : Abelianization.of x ≠ 1 := by
      intro h1
      apply hxc
      rw [← Abelianization.ker_of]; exact h1
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp P.isPGroup') ⟨x, hxP⟩
    rw [orderOf_mk] at hj
    have hTtop : T ≠ ⊤ := by
      intro htop
      have h1 : orderOf (Abelianization.of x) ∣ m :=
        orderOf_dvd_of_pow_eq_one (hTm _ (htop ▸ mem_top _))
      have h2 : orderOf (Abelianization.of x) ∣ p ^ j := hj ▸ orderOf_map_dvd _ _
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp h2
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [pow_zero, orderOf_eq_one_iff] at hi
        exact hfx hi
      exact hm ((dvd_pow_self p hi0).trans (hi ▸ h1))
    have hQp : IsPGroup p (A ⧸ T) := by
      intro q
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective T q
      refine ⟨a, ?_⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨s, rfl⟩
    obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp hQp
    set K : Subgroup G := T.comap Abelianization.of with hK
    have : K.Normal := Normal.comap inferInstance _
    have hsurj : Function.Surjective (Abelianization.of : G →* A) := QuotientGroup.mk_surjective
    have hKindex : K.index = p ^ i := by
      rw [hK, index_comap_of_surjective T hsurj, index_eq_card, hi]
    have hKne : K ≠ ⊤ := by
      intro htop
      apply hTtop
      refine top_le_iff.mp fun s _ => ?_
      obtain ⟨g, rfl⟩ := hsurj s
      have : g ∈ K := htop ▸ mem_top g
      exact this
    have hKcard : Nat.card K < n := by
      rw [← hn]
      exact lt_of_le_of_ne (card_le_card_group K) fun he => hKne (eq_top_of_card_eq K he)
    obtain ⟨N0, hN0, hN0card, l, hN0index⟩ := ih _ hKcard K rfl (h.to_subgroup K)
    set N : Subgroup G := N0.map K.subtype with hN
    have hNcard : Nat.card N = Nat.card N0 := card_map_of_injective K.subtype_injective
    have hNindex : N.index = p ^ (l + i) := by
      rw [hN, index_map_subtype, hN0index, hKindex, pow_add]
    have : N.Normal := by
      refine ⟨fun y hy g => ?_⟩
      obtain ⟨y0, hy0, rfl⟩ := hy
      have hconj : g * (y0 : G) * g⁻¹ ∈ K := Normal.conj_mem inferInstance _ y0.2 g
      refine ⟨⟨_, hconj⟩, ?_, rfl⟩
      have hord : ¬ p ∣ orderOf y0 := (mem_iff_not_dvd_orderOf hp hN0card hN0index y0).mp hy0
      refine (mem_iff_not_dvd_orderOf hp hN0card hN0index _).mpr ?_
      have e : orderOf (⟨_, hconj⟩ : K) = orderOf y0 := by
        rw [orderOf_mk, ← orderOf_coe y0]
        exact MulEquiv.orderOf_eq (MulAut.conj g) (y0 : G)
      rwa [e]
    exact ⟨N, inferInstance, hNcard ▸ hN0card, l + i, hNindex⟩

end GroupMatching
