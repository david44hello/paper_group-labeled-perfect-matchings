/-
Character orthogonality and counts of perfect matchings with a prescribed product.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.AbelianFormula

@[expose] public section

namespace GroupMatching

open Classical in
private theorem character_sum {Γ F : Type} [CommGroup Γ] [Fintype Γ] [Field F]
    [HasEnoughRootsOfUnity F (Monoid.exponent Γ)] [Fintype (Γ →* Fˣ)] (x : Γ) :
    (∑ χ : Γ →* Fˣ, ((χ x : Fˣ) : F)) = if x = 1 then (Fintype.card Γ : F) else 0 := by
  by_cases hx : x = 1
  · subst x
    have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Γ F
    simp only [Nat.card_eq_fintype_card] at hc
    simp [hc]
  · rw [if_neg hx]
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Γ F hx
    refine eq_zero_of_mul_eq_self_left (show ((ψ x : Fˣ) : F) ≠ 1 from fun h => hψ (Units.ext h)) ?_
    have hsum := (Equiv.mulLeft ψ).bijective.sum_comp (fun χ : Γ →* Fˣ => ((χ x : Fˣ) : F))
    change (∑ χ : Γ →* Fˣ, (((ψ * χ) x : Fˣ) : F)) = _ at hsum
    simpa only [Finset.mul_sum, MonoidHom.mul_apply, Units.val_mul] using hsum

/-- Character orthogonality selects exactly the perfect matchings of prescribed label. -/
theorem sec_2_1_characters_proved {Γ V E F : Type} [CommGroup Γ] [Fintype Γ] [Fintype E]
    [LinearOrder E] [Field F] [HasEnoughRootsOfUnity F (Monoid.exponent Γ)]
    (hF : (Fintype.card Γ : F) ≠ 0) [Fintype (Γ →* Fˣ)] (G : OEGraph V E) (w : E → Γ) (g : Γ) :
    (Fintype.card Γ : F) * (matchCount G w g : F) =
      ∑ chi : Γ →* Fˣ, ((chi g⁻¹ : Fˣ) : F) * haf G (fun e => ((chi (w e) : Fˣ) : F)) := by
  classical
  symm
  unfold haf
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hm (M : Finset E) (χ : Γ →* Fˣ) :
      ((χ g⁻¹ : Fˣ) : F) * ∏ e ∈ M, ((χ (w e) : Fˣ) : F) =
        ((χ (g⁻¹ * ordProd w M) : Fˣ) : F) := by
    simp [map_mul, sec_2_1_abelian_product_proved, map_prod]
  simp_rw [hm, character_sum, inv_mul_eq_one]
  simp only [eq_comm (a := g), matchCount, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_comm]

end GroupMatching
