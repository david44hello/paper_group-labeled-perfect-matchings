/-
Lemma 3.1, second half: counting independent sets of the clause graph modulo `ℓ`.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.ClauseGraph
public import Mathlib

@[expose] public section

namespace GroupMatching

open Classical in
theorem lem_3_1_independent_sets_proved {n m : ℕ} (F : OneInThree n m) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((Finset.univ.filter fun I : Finset (Fin n ⊕ (Fin m × Fin (ℓ - 1))) =>
        ∀ u ∈ I, ∀ v ∈ I, ¬ (lemThreeOneGraph F ℓ).Adj u v).card : ZMod ℓ) =
      (F.satCount : ZMod ℓ) := by
  have adj_vars : ∀ a b : Fin n, (lemThreeOneGraph F ℓ).Adj (.inl a) (.inl b)
      ↔ a ≠ b ∧ ∃ j s t, F.clause j s = a ∧ F.clause j t = b := by
    intro a b
    simp only [lemThreeOneGraph, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
    refine and_congr_right fun _ => ⟨?_, Or.inl⟩
    rintro (h | ⟨j, s, t, hs, ht⟩)
    · exact h
    · exact ⟨j, t, s, ht, hs⟩
  have adj_mixed : ∀ (a : Fin n) (x : Fin m × Fin (ℓ - 1)),
      ((lemThreeOneGraph F ℓ).Adj (.inl a) (.inr x) ↔ ∃ s, F.clause x.1 s = a)
        ∧ ((lemThreeOneGraph F ℓ).Adj (.inr x) (.inl a) ↔ ∃ s, F.clause x.1 s = a) := by
    intro a x
    simp [lemThreeOneGraph, SimpleGraph.fromRel_adj]
  have adj_clique : ∀ x y : Fin m × Fin (ℓ - 1),
      (lemThreeOneGraph F ℓ).Adj (.inr x) (.inr y) ↔ x ≠ y ∧ x.1 = y.1 := by
    intro x y
    simp only [lemThreeOneGraph, SimpleGraph.fromRel_adj, ne_eq, Sum.inr.injEq]
    exact and_congr_right fun _ => ⟨fun h => h.elim id Eq.symm, Or.inl⟩
  let good : (Fin n → Bool) → Prop := fun x =>
    ∀ j s t, x (F.clause j s) = true → x (F.clause j t) = true → s = t
  let free : (Fin n → Bool) → Fin m → Prop := fun x j => ∀ s, x (F.clause j s) = false
  let allowed : (Fin n → Bool) → Fin m → Option (Fin (ℓ - 1)) → Prop := fun x j c =>
    c ≠ none → free x j
  let Choice := Σ x : {x : Fin n → Bool // good x},
    (j : Fin m) → {c : Option (Fin (ℓ - 1)) // allowed x.1 j c}
  let toSet : Choice → Finset (Fin n ⊕ (Fin m × Fin (ℓ - 1))) := fun w =>
    Finset.univ.filter fun v => Sum.elim (fun a => w.1.1 a = true)
      (fun y => (w.2 y.1).1 = some y.2) v
  have memVar : ∀ w a, (Sum.inl a) ∈ toSet w ↔ w.1.1 a = true := by
    intro w a
    simp [toSet]
  have memNew : ∀ w y, (Sum.inr y) ∈ toSet w ↔ (w.2 y.1).1 = some y.2 := by
    intro w y
    simp [toSet]
  have independent : ∀ w, ∀ u ∈ toSet w, ∀ v ∈ toSet w, ¬ (lemThreeOneGraph F ℓ).Adj u v := by
    intro w u hu v hv h
    rcases u with a | y <;> rcases v with b | z
    · rw [memVar] at hu hv
      obtain ⟨ne, j, s, t, hs, ht⟩ := (adj_vars a b).mp h
      have := w.1.2 j s t (by rw [hs]; exact hu) (by rw [ht]; exact hv)
      exact ne (by rw [← hs, ← ht, this])
    · rw [memVar] at hu
      rw [memNew] at hv
      obtain ⟨s, hs⟩ := (adj_mixed a z).1.mp h
      have := (w.2 z.1).2 (by rw [hv]; exact Option.some_ne_none _) s
      rw [hs, hu] at this
      exact Bool.noConfusion this
    · rw [memNew] at hu
      rw [memVar] at hv
      obtain ⟨s, hs⟩ := (adj_mixed b y).2.mp h
      have := (w.2 y.1).2 (by rw [hu]; exact Option.some_ne_none _) s
      rw [hs, hv] at this
      exact Bool.noConfusion this
    · rw [memNew] at hu hv
      obtain ⟨ne, same⟩ := (adj_clique y z).mp h
      rw [same, hv] at hu
      exact ne (Prod.ext same (Option.some_injective _ hu).symm)
  have count : (Finset.univ.filter fun I : Finset (Fin n ⊕ (Fin m × Fin (ℓ - 1))) =>
        ∀ u ∈ I, ∀ v ∈ I, ¬ (lemThreeOneGraph F ℓ).Adj u v).card = Fintype.card Choice := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun w _ => toSet w)
      (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, independent w⟩) ?_ ?_
    · rintro ⟨⟨x, hx⟩, c⟩ _ ⟨⟨x', hx'⟩, c'⟩ _ h
      have vars : x = x' := by
        funext a
        have e : (Sum.inl a ∈ toSet ⟨⟨x, hx⟩, c⟩) ↔ (Sum.inl a ∈ toSet ⟨⟨x', hx'⟩, c'⟩) := by
          rw [h]
        rw [memVar, memVar] at e
        exact Bool.eq_iff_iff.mpr e
      subst vars
      have news : c = c' := by
        funext j
        refine Subtype.ext (Option.ext fun k => ?_)
        have e : (Sum.inr (j, k) ∈ toSet ⟨⟨x, hx⟩, c⟩)
            ↔ (Sum.inr (j, k) ∈ toSet ⟨⟨x, hx'⟩, c'⟩) := by rw [h]
        rwa [memNew, memNew] at e
      subst news
      rfl
    · intro I hI
      have ind := (Finset.mem_filter.mp hI).2
      set x : Fin n → Bool := fun a => decide (Sum.inl a ∈ I) with hx
      have xmem : ∀ a, x a = true ↔ Sum.inl a ∈ I := fun a => by simp [hx]
      have xgood : good x := by
        intro j s t hs ht
        by_contra ne
        exact ind _ ((xmem _).mp hs) _ ((xmem _).mp ht)
          ((adj_vars _ _).mpr ⟨fun e => ne (F.distinct j e), j, s, t, rfl, rfl⟩)
      let pick : Fin m → Option (Fin (ℓ - 1)) := fun j =>
        if h : ∃ k, Sum.inr (j, k) ∈ I then some h.choose else none
      have pick_iff : ∀ j k, pick j = some k ↔ Sum.inr (j, k) ∈ I := by
        intro j k
        constructor
        · intro h
          simp only [pick] at h
          split_ifs at h with hex
          rw [← Option.some_injective _ h]
          exact hex.choose_spec
        · intro hk
          have hex : ∃ k, Sum.inr (j, k) ∈ I := ⟨k, hk⟩
          simp only [pick, dite_eq_left hex]
          congr 1
          by_contra ne
          exact ind _ hex.choose_spec _ hk
            ((adj_clique _ _).mpr ⟨fun e => ne (Prod.ext_iff.mp e).2, rfl⟩)
      have ok : ∀ j, allowed x j (pick j) := by
        intro j h s
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h
        rw [Bool.eq_false_iff]
        intro ht
        exact ind _ ((xmem _).mp ht) _ ((pick_iff j k).mp hk)
          ((adj_mixed _ _).1.mpr ⟨s, rfl⟩)
      refine ⟨⟨⟨x, xgood⟩, fun j => ⟨pick j, ok j⟩⟩, Finset.mem_univ _, ?_⟩
      ext v
      rcases v with a | ⟨j, k⟩
      · rw [memVar]
        exact xmem a
      · rw [memNew]
        exact pick_iff j k
  have fibre : ∀ x : Fin n → Bool, ∀ j,
      (Fintype.card {c : Option (Fin (ℓ - 1)) // allowed x j c} : ZMod ℓ)
        = if free x j then 0 else 1 := by
    intro x j
    split_ifs with h
    · have : Fintype.card {c : Option (Fin (ℓ - 1)) // allowed x j c} = ℓ := by
        rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => fun _ => h), Fintype.card_option,
          Fintype.card_fin]
        omega
      rw [this, ZMod.natCast_self]
    · have : Fintype.card {c : Option (Fin (ℓ - 1)) // allowed x j c} = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨none, fun h' => absurd rfl h'⟩, fun c => ?_⟩
        refine Subtype.ext ?_
        by_contra ne
        exact h (c.2 ne)
      rw [this, Nat.cast_one]
  have sat : ∀ x : Fin n → Bool,
      (∀ j, (Finset.univ.filter fun s => x (F.clause j s) = true).card = 1)
        ↔ good x ∧ ∀ j, ¬free x j := by
    intro x
    have each : ∀ j, (Finset.univ.filter fun s => x (F.clause j s) = true).card = 1
        ↔ (∀ s t, x (F.clause j s) = true → x (F.clause j t) = true → s = t) ∧ ¬free x j := by
      intro j
      rw [le_antisymm_iff, Finset.card_le_one, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies, free,
        Bool.not_eq_true]
      exact and_congr_left fun _ =>
        ⟨fun h s t hs ht => h s hs t ht, fun h s hs t ht => h s t hs ht⟩
    simp only [each, forall_and, good]
  have size : Fintype.card Choice = ∑ x : {x : Fin n → Bool // good x},
      ∏ j, Fintype.card {c : Option (Fin (ℓ - 1)) // allowed x.1 j c} := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun x _ => Fintype.card_pi
  have product : ∀ x : Fin n → Bool,
      (∏ j, if free x j then (0 : ZMod ℓ) else 1) = if ∀ j, ¬free x j then 1 else 0 := by
    intro x
    split_ifs with h
    · exact Finset.prod_eq_one fun j _ => ite_eq_right (h j)
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_left hj)
  have final : F.satCount = (Finset.univ.filter fun x : {x : Fin n → Bool // good x} =>
      ∀ j, ¬free x.1 j).card := by
    unfold OneInThree.satCount
    symm
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ e => Subtype.ext e)
      (fun x hx => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sat x.1).mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩
    · have h := (sat x).mp (Finset.mem_filter.mp hx).2
      exact ⟨⟨x, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩
  rw [count, size, final, Finset.card_filter]
  push_cast
  simp only [fibre, product]

end GroupMatching
