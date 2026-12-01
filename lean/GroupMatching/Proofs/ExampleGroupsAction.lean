/-
Faithful actions of the two-group complement on the odd normal subgroup.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.Classes
public import GroupMatching.Defs.Examples

@[expose] public section

namespace GroupMatching

open scoped commutatorElement
open Subgroup

private abbrev actionOn {Γ : Type} [Group Γ] (P Q : Subgroup Γ) [P.Normal] : Q →* MulAut P :=
  MulAut.conjNormal.comp Q.subtype

private lemma kernel_criterion {Γ : Type} [Group Γ] (P Q : Subgroup Γ) [P.Normal] (q : Q) :
    q ∈ (actionOn P Q).ker ↔ ∀ x ∈ P, (q : Γ) * x * (q : Γ)⁻¹ = x := by
  constructor
  · intro h x hx
    exact congrArg (fun f : MulAut P => (f ⟨x,hx⟩ : Γ)) (MonoidHom.mem_ker.mp h)
  · intro h
    apply MonoidHom.mem_ker.mpr
    ext x
    exact h x x.2

private lemma kernel_contains_center {Q : Type} [Group Q] [Finite Q] {H : Type} [Group H]
    (hQ : IsPGroup 2 Q) (hZ : Nat.card (center Q) = 2) (f : Q →* H) (hK : f.ker ≠ ⊥) :
    center Q ≤ f.ker := by
  have : Group.IsNilpotent Q := hQ.isNilpotent
  obtain ⟨u, hu, hne⟩ := (Subgroup.bot_or_exists_ne_one (f.ker ⊓ center Q)).resolve_left
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hK)
  intro z hz
  have hmem : (⟨z,hz⟩ : center Q) ∈ zpowers (⟨u,hu.2⟩ : center Q) :=
    mem_zpowers_of_prime_card hZ (fun h => hne (congrArg Subtype.val h))
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hmem
  have hpow : u ^ i = z := congrArg Subtype.val hi
  rw [← hpow]
  exact f.ker.zpow_mem hu.1 i

private lemma nilpotentByAbelian_of_centralizes {Γ : Type} [Group Γ] [Finite Γ]
    {p : ℕ} (hp : p.Prime) (P Q : Subgroup Γ) [P.Normal] (hP : IsPGroup p P)
    (hQ : IsPGroup 2 Q) (hPQ : IsComplement' P Q) (hker : commutator Q ≤ (actionOn P Q).ker) :
    ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let D := commutator Q
  let proj : Γ →* Q := hPQ.symm.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' P)
  have projQ (q : Q) : proj (q : Γ) = q :=
    hPQ.symm.QuotientMulEquiv.apply_symm_apply q
  have projP (x : P) : proj (x : Γ) = 1 := by
    change hPQ.symm.QuotientMulEquiv ((x : Γ) : Γ ⧸ P) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr x.2, map_one]
  let f := P.subtype.noncommCoprod (Q.subtype.comp D.subtype) (fun x q => by
    have h := (kernel_criterion P Q q.1).mp (hker q.2) x x.2
    exact ((mul_inv_eq_iff_eq_mul.mp h).symm : (x : Γ) * (q.1 : Γ) = _))
  let N := D.comap proj
  have hr : f.range = N := by
    apply le_antisymm
    · rintro _ ⟨⟨x,q⟩,rfl⟩
      change proj ((x : Γ)*(q.1 : Γ)) ∈ D
      rw [map_mul, projP, projQ, one_mul]
      exact q.2
    · intro g hg
      obtain ⟨⟨x,q⟩, he⟩ := hPQ.surjective g
      change (x : Γ)*(q : Γ) = g at he
      subst g
      change proj ((x : Γ)*(q : Γ)) ∈ D at hg
      rw [map_mul, projP, projQ, one_mul] at hg
      exact ⟨(x,⟨q,hg⟩),rfl⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  have : Group.IsNilpotent D := (hQ.to_subgroup D).isNilpotent
  refine ⟨N, inferInstance, hr ▸ Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective, ?_⟩
  exact Subgroup.commutator_le.mpr fun a _ b _ => by
    change proj ⁅a,b⁆ ∈ commutator Q
    rw [map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

private lemma commutes_with_odd_normal {Γ : Type} [Group Γ] [Finite Γ] {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (P N : Subgroup Γ) [P.Normal] (hP : IsPGroup p P)
    [Group.IsNilpotent N] (hD : commutator Γ ≤ N) (z : Γ) (hz : z ∈ N) (hz2 : z ^ 2 = 1) :
    ∀ x ∈ P, z*x*z⁻¹ = x := by
  intro x hx
  let c := ⁅x,z⁆
  have hcn : c ∈ N := hD (commutator_mem_commutator (mem_top x) (mem_top z))
  have hcp : c ∈ P := by
    change x * z * x⁻¹ * z⁻¹ ∈ P
    rw [mul_assoc x z, mul_assoc x]
    exact P.mul_mem hx (‹P.Normal›.conj_mem _ (P.inv_mem hx) _)
  obtain ⟨k, hk⟩ := hP (⟨c,hcp⟩ : P)
  have hck : c ^ p ^ k = 1 := congrArg Subtype.val hk
  have hcop : (p ^ k).Coprime 2 := hodd.coprime_two_left.symm.pow_left _
  have hcz : Commute c z := by
    have ha : (⟨c,hcn⟩ : N) ^ p ^ k = 1 := Subtype.ext hck
    have hb : (⟨z,hz⟩ : N) ^ 2 = 1 := Subtype.ext hz2
    have eq := (Group.IsNilpotent.commute_of_orderOf_coprime
      (Nat.Coprime.of_dvd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb) hcop)).eq
    exact congrArg N.subtype eq
  have hc2 : c ^ 2 = 1 := by
    have hc : c*z = x*z*x⁻¹ := by simp [c, commutatorElement_def]
    have h := congrArg (fun a : Γ => a ^ 2) hc
    simpa only [hcz.mul_pow, hz2, mul_one, conj_pow, mul_inv_cancel] using h
  have hc : c = 1 := orderOf_eq_one_iff.mp <| (Nat.coprime_self _).mp <|
    Nat.Coprime.of_dvd (orderOf_dvd_of_pow_eq_one hck) (orderOf_dvd_of_pow_eq_one hc2) hcop
  have hcomm := (commutatorElement_eq_one_iff_commute.mp hc).symm
  rw [hcomm.eq, mul_inv_cancel_right]

/-- For the stated complements, a nontrivial kernel contains the center of the
two-group. Conversely a nilpotent derived overgroup forces its central commutators
to centralize the odd normal subgroup. -/
theorem ex_order_72_faithful_iff_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (P Q : Subgroup Γ) (hPn : P.Normal) (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hQna : ¬ IsAbelianGroup Q) (hQc : commutator Q ≤ Subgroup.center Q)
    (hZ : Nat.card (Subgroup.center Q) = 2) (hPQ : Subgroup.IsComplement' P Q) :
    (∀ q ∈ Q, (∀ x ∈ P, q * x * q⁻¹ = x) → q = 1) ↔
      ¬ ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N := by
  constructor
  · rintro hf ⟨N, _, hn, hD⟩
    have hne : commutator Q ≠ ⊥ := fun h => hQna ((commutator_eq_bot_iff Q).mp h).is_comm.comm
    obtain ⟨u,hu,hnu⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hne
    have hz := hQc hu
    have hz2 := pow_card_eq_one' (x := (⟨u,hz⟩ : center Q))
    rw [hZ] at hz2
    have hd : (u : Γ) ∈ N := hD (by
      have h := Subgroup.mem_map_of_mem Q.subtype hu
      rw [Q.map_subtype_commutator] at h
      exact Subgroup.commutator_mono le_top le_top h)
    have u2 : (u : Γ) ^ 2 = 1 := congrArg (fun t : center Q => (t.1 : Γ)) hz2
    exact hnu (Subtype.ext (hf u u.2 (commutes_with_odd_normal hp hodd P N hP hD _ hd u2)))
  · intro hn
    by_contra hf
    push_neg at hf
    obtain ⟨q,hq,hfix,hne⟩ := hf
    have hk : (actionOn P Q).ker ≠ ⊥ := by
      intro he
      have hm := (kernel_criterion P Q ⟨q,hq⟩).2 hfix
      rw [he, Subgroup.mem_bot] at hm
      exact hne (congrArg Subtype.val hm)
    exact hn (nilpotentByAbelian_of_centralizes hp P Q hP hQ hPQ
      (hQc.trans (kernel_contains_center hQ hZ _ hk)))


/-- A faithful action on a cyclic group has abelian image. The two factors
therefore have orders at least nine and eight, respectively. -/
theorem ex_order_72_smallest_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (P Q : Subgroup Γ) (hPn : P.Normal) (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hQna : ¬ IsAbelianGroup Q) (hQc : commutator Q ≤ Subgroup.center Q)
    (hZ : Nat.card (Subgroup.center Q) = 2) (hPQ : Subgroup.IsComplement' P Q)
    (h : (∀ q ∈ Q, (∀ x ∈ P, q * x * q⁻¹ = x) → q = 1) ∨
      ¬ ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N) :
    72 ≤ Nat.card Γ := by
  have : Fact p.Prime := ⟨hp⟩
  have hf := h.elim id (ex_order_72_faithful_iff_proved Γ p hp hodd P Q hPn hP hQ hQna hQc hZ hPQ).mpr
  have hinj : Function.Injective (actionOn P Q) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (hf _ x.2 ((kernel_criterion P Q x).mp hx)))
  have hnc : ¬ IsCyclic P := by
    intro hc
    let f := (IsCyclic.mulAutMulEquiv P).toMonoidHom.comp (actionOn P Q)
    have hf' : Function.Injective f := (IsCyclic.mulAutMulEquiv P).injective.comp hinj
    exact hQna fun a b => hf' (by simp [map_mul, mul_comm])
  obtain ⟨m, hm⟩ := hP.exists_card_eq
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  have hm2 : 2 ≤ m := by
    by_contra! hlt
    exact hnc (isCyclic_of_card_dvd_prime (p := p) (by rw [hm]; interval_cases m <;> simp))
  have hn3 : 3 ≤ n := by
    by_contra! hlt
    rcases Nat.eq_or_lt_of_le (show n ≤ 2 by omega) with h2 | h1
    · rw [h2] at hn
      exact hQna (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hn).is_comm.comm
    · have hc : IsCyclic Q := isCyclic_of_card_dvd_prime (p := 2) (by rw [hn]; interval_cases n <;> simp)
      exact hQna hc.isMulCommutative.is_comm.comm
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨j,hj⟩ := hodd; omega
  have h9 : 9 ≤ p ^ m := (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right hp.pos hm2)
  have h8 : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn3
  rw [← hPQ.card_mul_card, hm, hn]
  exact Nat.mul_le_mul h9 h8

end GroupMatching
