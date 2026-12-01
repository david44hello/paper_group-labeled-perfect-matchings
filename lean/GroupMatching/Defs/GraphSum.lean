/-
The disjoint union of two edge-indexed graphs.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Matching

@[expose] public section

namespace GroupMatching

variable {V E V' E' : Type}

private lemma sym2_map_isDiag {α β : Type} (f : α → β) (hf : Function.Injective f) (z : Sym2 α) :
    (z.map f).IsDiag ↔ z.IsDiag :=
  Sym2.isDiag_map hf

/-- The disjoint union of two graphs: the vertices and the edges are the two disjoint unions. -/
def OEGraph.disjointSum (G : OEGraph V E) (H : OEGraph V' E') : OEGraph (V ⊕ V') (E ⊕ E') where
  ends := Sum.elim (fun e => (G.ends e).map Sum.inl) (fun e => (H.ends e).map Sum.inr)
  ends_injective := by
    have apart : ∀ (a : Sym2 V) (b : Sym2 V'),
        a.map (Sum.inl : V → V ⊕ V') ≠ b.map Sum.inr := by
      intro a b h
      induction a using Sym2.ind with
      | _ x y =>
        have hx : (Sum.inl x : V ⊕ V') ∈ b.map Sum.inr := by
          rw [← h]; simp
        obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp hx
        exact Sum.inr_ne_inl hz
    rintro (e | e) (f | f) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [G.ends_injective (Sym2.map.injective Sum.inl_injective h)]
    · exact absurd h (apart _ _)
    · exact absurd h.symm (apart _ _)
    · rw [H.ends_injective (Sym2.map.injective Sum.inr_injective h)]
  ends_not_isDiag := by
    rintro (e | e) h
    · exact G.ends_not_isDiag e ((sym2_map_isDiag _ Sum.inl_injective _).mp h)
    · exact H.ends_not_isDiag e ((sym2_map_isDiag _ Sum.inr_injective _).mp h)

end GroupMatching
