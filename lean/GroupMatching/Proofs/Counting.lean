/-
Lemma 5.1 (subquotients) and the counting formula of the prime-power algorithm.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Pfaffian
public import GroupMatching.Proofs.Algorithm
public import Mathlib

@[expose] public section

namespace GroupMatching

lemma ordProd_map {Γ Δ : Type*} {E : Type} [Monoid Γ] [Monoid Δ] [LinearOrder E] (f : Γ →* Δ)
    (w : E → Γ) (M : Finset E) : ordProd (fun e => f (w e)) M = f (ordProd w M) := by
  unfold ordProd
  rw [map_list_prod, List.map_map]
  rfl

theorem lem_5_1_proved {Γ V E : Type} [Group Γ] [Finite Γ] [Fintype E] [LinearOrder E]
    (S : Subgroup Γ) (H : Subgroup S) [H.Normal] (G : OEGraph V E) (w : E → S ⧸ H)
    (lift : E → S) (hlift : ∀ e, (QuotientGroup.mk (lift e) : S ⧸ H) = w e) (gbar : S ⧸ H) :
    matchCount G w gbar =
      ∑ᶠ g : {g : S // (QuotientGroup.mk g : S ⧸ H) = gbar},
        matchCount G (fun e => (lift e : Γ)) ((g.1 : S) : Γ) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [finsum_eq_sum_of_fintype]
  have down : ∀ M : Finset E, ordProd w M = (QuotientGroup.mk (ordProd lift M) : S ⧸ H) := by
    intro M
    have h := ordProd_map (QuotientGroup.mk' H) lift M
    simp only [QuotientGroup.mk'_apply, hlift] at h
    exact h
  have up : ∀ M : Finset E, ordProd (fun e => (lift e : Γ)) M = ((ordProd lift M : S) : Γ) :=
    fun M => ordProd_map S.subtype lift M
  unfold matchCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun M => ordProd lift M)
    (t := Finset.univ.filter fun g : S => (QuotientGroup.mk g : S ⧸ H) = gbar) (fun M hM => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM
      simpa [← down] using hM.2)]
  rw [Finset.sum_subtype (p := fun g : S => (QuotientGroup.mk g : S ⧸ H) = gbar)
    (Finset.univ.filter fun g : S => (QuotientGroup.mk g : S ⧸ H) = gbar) (fun g => by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  ext M
  simp only [Finset.mem_filter, up, Subtype.coe_inj, down]
  constructor
  · rintro ⟨⟨hM, -⟩, h⟩
    exact ⟨hM, h⟩
  · rintro ⟨hM, h⟩
    exact ⟨⟨hM, by rw [h]; exact g.2⟩, h⟩

open Classical in
theorem thm_1_1_IIa_formula_proved {Γ V E R T : Type} [Monoid Γ] [Fintype E] [LinearOrder E]
    [Fintype T] [CommRing R] (G : OEGraph V E) (w : E → Γ) (g : Γ) (c : T → R)
    (S : T → Finset E) (v : T → E → Bool → R)
    (hv : ∀ τ r, v τ r false = if r ∈ S τ then 0 else 1)
    (hind : ∀ M : Finset E,
      (if ordProd w M = g then (1 : R) else 0) = ∑ τ, c τ * ∏ r, v τ r (decide (r ∈ M))) :
    (matchCount G w g : R) =
      ∑ τ, c τ * if IsMatchingSet G (S τ) then
        haf G (forcedWeight G (S τ) fun r => v τ r true) else 0 := by
  have count : (matchCount G w g : R)
      = ∑ M ∈ G.perfectMatchings, if ordProd w M = g then (1 : R) else 0 := by
    unfold matchCount
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun M _ => by split_ifs <;> rfl
  rw [count]
  simp only [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  convert thm_1_1_IIa_hafnian_proved G (S τ) (v τ) (fun r => by convert hv τ r) using 1
  exact Finset.sum_congr rfl fun M _ => Finset.prod_congr rfl fun r _ =>
    congrArg (v τ r) (decide_eq_decide.mpr Iff.rfl)

end GroupMatching
