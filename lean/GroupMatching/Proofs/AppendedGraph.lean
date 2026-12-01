/-
Theorem 1.3(c): appending a disjoint copy of `O_10` with labels `1` multiplies the counts by 3.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.GadgetsValid
public import GroupMatching.Defs.GraphSum
public import Mathlib

@[expose] public section

namespace GroupMatching

variable {V E V' E' : Type}

/-- A set of edges of a disjoint union is a perfect matching when both of its parts are. -/
lemma isPerfectMatching_disjointSum (G : OEGraph V E) (H : OEGraph V' E') (M : Finset (E ⊕ E')) :
    (G.disjointSum H).IsPerfectMatching M ↔
      G.IsPerfectMatching M.toLeft ∧ H.IsPerfectMatching M.toRight := by
  have left : ∀ (v : V) (e : E ⊕ E'),
      Sum.inl v ∈ (G.disjointSum H).ends e ↔ ∃ e0, e = .inl e0 ∧ v ∈ G.ends e0 := by
    rintro v (e | e)
    · change Sum.inl v ∈ (G.ends e).map (Sum.inl : V → V ⊕ V') ↔ _
      simp [Sym2.mem_map]
    · change Sum.inl v ∈ (H.ends e).map (Sum.inr : V' → V ⊕ V') ↔ _
      simp [Sym2.mem_map]
  have right : ∀ (v : V') (e : E ⊕ E'),
      Sum.inr v ∈ (G.disjointSum H).ends e ↔ ∃ e0, e = .inr e0 ∧ v ∈ H.ends e0 := by
    rintro v (e | e)
    · change Sum.inr v ∈ (G.ends e).map (Sum.inl : V → V ⊕ V') ↔ _
      simp [Sym2.mem_map]
    · change Sum.inr v ∈ (H.ends e).map (Sum.inr : V' → V ⊕ V') ↔ _
      simp [Sym2.mem_map]
  have onLeft : ∀ v : V, (∃! e, e ∈ M ∧ Sum.inl v ∈ (G.disjointSum H).ends e) ↔
      ∃! e0, e0 ∈ M.toLeft ∧ v ∈ G.ends e0 := by
    intro v
    constructor
    · rintro ⟨e, ⟨mem, on⟩, unique⟩
      obtain ⟨e0, rfl, on0⟩ := (left v e).mp on
      refine ⟨e0, ⟨Finset.mem_toLeft.mpr mem, on0⟩, fun e1 h1 => ?_⟩
      exact Sum.inl_injective
        (unique (.inl e1) ⟨Finset.mem_toLeft.mp h1.1, (left v _).mpr ⟨e1, rfl, h1.2⟩⟩)
    · rintro ⟨e0, ⟨mem, on0⟩, unique⟩
      refine ⟨.inl e0, ⟨Finset.mem_toLeft.mp mem, (left v _).mpr ⟨e0, rfl, on0⟩⟩, fun e h => ?_⟩
      obtain ⟨e1, rfl, on1⟩ := (left v e).mp h.2
      rw [unique e1 ⟨Finset.mem_toLeft.mpr h.1, on1⟩]
  have onRight : ∀ v : V', (∃! e, e ∈ M ∧ Sum.inr v ∈ (G.disjointSum H).ends e) ↔
      ∃! e0, e0 ∈ M.toRight ∧ v ∈ H.ends e0 := by
    intro v
    constructor
    · rintro ⟨e, ⟨mem, on⟩, unique⟩
      obtain ⟨e0, rfl, on0⟩ := (right v e).mp on
      refine ⟨e0, ⟨Finset.mem_toRight.mpr mem, on0⟩, fun e1 h1 => ?_⟩
      exact Sum.inr_injective
        (unique (.inr e1) ⟨Finset.mem_toRight.mp h1.1, (right v _).mpr ⟨e1, rfl, h1.2⟩⟩)
    · rintro ⟨e0, ⟨mem, on0⟩, unique⟩
      refine ⟨.inr e0, ⟨Finset.mem_toRight.mp mem, (right v _).mpr ⟨e0, rfl, on0⟩⟩,
        fun e h => ?_⟩
      obtain ⟨e1, rfl, on1⟩ := (right v e).mp h.2
      rw [unique e1 ⟨Finset.mem_toRight.mpr h.1, on1⟩]
  unfold OEGraph.IsPerfectMatching
  rw [Sum.forall]
  exact and_congr (forall_congr' onLeft) (forall_congr' onRight)

/-- Edges labelled `1` that are added to a graph do not change the ordered products. -/
lemma ordProd_sum_one {E F Γ : Type} [Monoid Γ] [LinearOrder E] [LinearOrder (E ⊕ F)]
    (horder : ∀ e f : E, (Sum.inl e : E ⊕ F) < Sum.inl f ↔ e < f) (w : E → Γ)
    (M : Finset (E ⊕ F)) :
    ordProd (Sum.elim w fun _ => 1) M = ordProd w M.toLeft := by
  unfold ordProd
  have drop : ∀ L : List (E ⊕ F), (L.map (Sum.elim w fun _ => 1)).prod
      = ((L.filter Sum.isLeft).map (Sum.elim w fun _ => 1)).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      cases x with
      | inl e =>
        rw [List.filter_cons_of_pos (by rfl), List.map_cons, List.map_cons, List.prod_cons,
          List.prod_cons, ih]
      | inr f =>
        rw [List.filter_cons_of_neg (by simp), List.map_cons, List.prod_cons, ih]
        exact one_mul _
  have mono : StrictMono (Sum.inl : E → E ⊕ F) := fun e f h => (horder e f).mpr h
  have sorted : (M.sort (· ≤ ·)).filter Sum.isLeft
      = (M.toLeft.sort (· ≤ ·)).map Sum.inl := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      ((Finset.pairwise_sort _ _).filter _)
      (List.pairwise_map.mpr ((Finset.pairwise_sort M.toLeft _).imp fun h => mono.monotone h)) ?_
    refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
      ((Finset.sort_nodup _ _).map Sum.inl_injective)).mpr fun x => ?_
    cases x <;> simp
  rw [drop, sorted, List.map_map]
  rfl

theorem thm_1_3_c_append_o10_proved {V E Γ : Type} [Fintype E] [LinearOrder E] [Monoid Γ]
    (G : OEGraph V E) (w : E → Γ) (g : Γ) [LinearOrder (E ⊕ o10Gadget.E)]
    (horder : ∀ e f : E, (Sum.inl e : E ⊕ o10Gadget.E) < Sum.inl f ↔ e < f) :
    matchCount (G.disjointSum o10Gadget.graph) (Sum.elim w fun _ => 1) g =
      3 * matchCount G w g := by
  classical
  have three : o10Gadget.graph.perfectMatchings.card = 3 := by
    have all : o10Gadget.graph.perfectMatchings
        = Finset.univ.image (fun k : Fin 3 => (O10.matching k : Finset o10Gadget.E)) := by
      ext M
      refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_image.symm)
      simp only [Finset.mem_univ, true_and]
      exact o10Gadget_isValid.complete M
    rw [all]
    exact (Finset.card_image_of_injective Finset.univ o10Gadget_isValid.injective).trans rfl
  have product : matchCount (G.disjointSum o10Gadget.graph) (Sum.elim w fun _ => 1) g
      = matchCount G w g * o10Gadget.graph.perfectMatchings.card := by
    unfold matchCount
    rw [← Finset.card_product]
    refine Finset.card_bij' (fun M _ => (M.toLeft, M.toRight))
      (fun pair _ => pair.1.disjSum pair.2) ?_ ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_product, Finset.mem_filter, OEGraph.perfectMatchings, Finset.mem_univ,
        true_and] at hM ⊢
      rw [isPerfectMatching_disjointSum, ordProd_sum_one horder] at hM
      exact ⟨⟨hM.1.1, hM.2⟩, hM.1.2⟩
    · intro pair h
      simp only [Finset.mem_product, Finset.mem_filter, OEGraph.perfectMatchings, Finset.mem_univ,
        true_and] at h ⊢
      rw [isPerfectMatching_disjointSum, ordProd_sum_one horder, Finset.toLeft_disjSum,
        Finset.toRight_disjSum]
      exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    · intro M _
      exact Finset.toLeft_disjSum_toRight
    · intro pair _
      simp
  rw [product, three, mul_comm]

end GroupMatching
