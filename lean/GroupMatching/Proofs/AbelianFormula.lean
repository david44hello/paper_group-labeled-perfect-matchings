/-
Products of abelian labels and the single-edge Pfaffian orientation.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Pfaffian

@[expose] public section

namespace GroupMatching

/-- Sorting the edges has no effect on the product of commuting labels. -/
theorem sec_2_1_abelian_product_proved {Γ E : Type} [CommGroup Γ] [LinearOrder E]
    (w : E → Γ) (M : Finset E) : ordProd w M = ∏ e ∈ M, w e := by
  change (Multiset.map w (↑(M.sort (· ≤ ·)) : Multiset E)).prod = _
  simp

/-- For a single edge the unique ordered pairing has positive sign. -/
theorem sec_2_pfaffian_witness_proved :
    let edge : OEGraph (Fin (2 * 1)) Unit :=
      { ends := fun _ => s(0, 1)
        ends_injective := fun _ _ _ => rfl
        ends_not_isDiag := fun _ => by decide }
    IsPfaffianOrientationFor edge (fun _ => 1) 1 := by
  intro edge M _ m _
  have h := m.pair_lt 0
  change m.perm 0 < m.perm 1 at h
  have h0 := (m.perm 0).isLt
  have h1 := (m.perm 1).isLt
  change (m.perm 0).val < (m.perm 1).val at h
  have he : m.perm = 1 := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    fin_cases i
    · change (m.perm 0).val = 0
      omega
    · change (m.perm 1).val = 1
      omega
  simp [he]

end GroupMatching
