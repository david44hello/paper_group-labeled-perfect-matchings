/-
Class, degrees and size of the graph built from a word.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Gadgets
public import Mathlib

@[expose] public section

namespace GroupMatching

theorem lem_3_2_c_bipartite_proved {ι : Type} {n : ι → ℕ} {Γ : Type} (G : ∀ j, Gadget (n j))
    (W : List (Letter ι n Γ)) (h : ∀ j, (G j).graph.IsBipartite) :
    (Compile.graph G W).IsBipartite := by
  choose colour hcolour using h
  refine ⟨Sum.elim (fun v => colour v.1 v.2) (fun c => decide (c.2 = 1)), ?_⟩
  rintro (⟨j, e⟩ | i) u v huv
  · obtain ⟨⟨a, b⟩, hmk⟩ := Quot.exists_rep ((G j).graph.ends e)
    have hab : (G j).graph.ends e = s(a, b) := hmk.symm
    have differ := hcolour j e a b hab
    change (((G j).graph.ends e).map fun w => (Sum.inl ⟨j, w⟩ : Compile.Vertex G W)) = s(u, v)
      at huv
    have image : (s(a, b)).map (fun w => (Sum.inl ⟨j, w⟩ : Compile.Vertex G W))
        = s(Sum.inl ⟨j, a⟩, Sum.inl ⟨j, b⟩) := rfl
    rw [hab, image] at huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact differ
    · exact differ.symm
  · change s((Sum.inr (i, 0) : Compile.Vertex G W), Sum.inr (i, 1)) = s(u, v) at huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma node_first {p d : ℕ} (k : Fin p) (i : ℕ) :
    (Sum.inl 0 : Theta.Vertex p d) = Theta.node k i ↔ i = 0 := by
  unfold Theta.node
  by_cases h : i = 0
  · simp [h]
  · rw [dite_eq_right h]
    split_ifs <;> simp [h]

lemma node_last {p d : ℕ} (k : Fin p) (i : ℕ) (hi : i ≤ 2 * d + 1) :
    (Sum.inl 1 : Theta.Vertex p d) = Theta.node k i ↔ i = 2 * d + 1 := by
  unfold Theta.node
  by_cases h : i = 0
  · rw [dite_eq_left h]
    simp [h]
  · rw [dite_eq_right h]
    split_ifs with h'
    · simp
      omega
    · simp
      omega

lemma node_inner {p d : ℕ} (k k' : Fin p) (m : Fin (2 * d)) (i : ℕ) :
    (Sum.inr (k, m) : Theta.Vertex p d) = Theta.node k' i ↔ k = k' ∧ i = m.val + 1 := by
  unfold Theta.node
  have hm := m.isLt
  by_cases h : i = 0
  · rw [dite_eq_left h]
    simp [h]
  · rw [dite_eq_right h]
    split_ifs with h'
    · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      omega

/-- Every vertex of the theta graph with two paths has degree two. -/
lemma theta_two_degree (d : ℕ) (hd : 1 ≤ d) (u : Theta.Vertex 2 d) :
    {e : Theta.Edge 2 d | u ∈ (thetaGadget 2 d hd).graph.ends e}.ncard = 2 := by
  have inc : ∀ e : Theta.Edge 2 d, u ∈ (thetaGadget 2 d hd).graph.ends e ↔
      u = Theta.node e.1 e.2.val ∨ u = Theta.node e.1 (e.2.val + 1) := fun e => Sym2.mem_iff
  have poles : ∀ (i : Fin (2 * d + 1)), {e : Theta.Edge 2 d | e.2 = i}.ncard = 2 := by
    intro i
    have e : {e : Theta.Edge 2 d | e.2 = i} = {((0 : Fin 2), i), ((1 : Fin 2), i)} := by
      ext ⟨k, j⟩
      have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro h
        rcases two k with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h', h⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    rw [e, Set.ncard_pair]
    intro h
    exact absurd (congrArg Prod.fst h) (show (0 : Fin 2) ≠ 1 by decide)
  rcases u with c | ⟨k, m⟩
  · have two : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    rcases two c with rfl | rfl
    · have e : {e : Theta.Edge 2 d | (Sum.inl 0 : Theta.Vertex 2 d)
          ∈ (thetaGadget 2 d hd).graph.ends e}
          = {e : Theta.Edge 2 d | e.2 = ⟨0, by omega⟩} := by
        ext ⟨k, i⟩
        have hi := i.isLt
        simp only [Set.mem_ofPred_eq, inc, node_first, Fin.ext_iff]
        omega
      rw [e, poles]
    · have e : {e : Theta.Edge 2 d | (Sum.inl 1 : Theta.Vertex 2 d)
          ∈ (thetaGadget 2 d hd).graph.ends e}
          = {e : Theta.Edge 2 d | e.2 = ⟨2 * d, by omega⟩} := by
        ext ⟨k, i⟩
        have hi := i.isLt
        simp only [Set.mem_ofPred_eq, inc]
        rw [node_last k i.val (by omega), node_last k (i.val + 1) (by omega)]
        simp only [Fin.ext_iff]
        omega
      rw [e, poles]
  · have hm := m.isLt
    have e : {e : Theta.Edge 2 d | (Sum.inr (k, m) : Theta.Vertex 2 d)
        ∈ (thetaGadget 2 d hd).graph.ends e}
        = {(k, ⟨m.val, by omega⟩), (k, ⟨m.val + 1, by omega⟩)} := by
      ext ⟨k', i⟩
      have hi := i.isLt
      simp only [Set.mem_ofPred_eq, inc, node_inner, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq, Fin.ext_iff]
      omega
    rw [e, Set.ncard_pair]
    intro h
    have := congrArg (fun x : Theta.Edge 2 d => x.2.val) h
    change m.val = m.val + 1 at this
    omega

theorem lem_3_2_c_two_regular_proved {ι : Type} [DecidableEq ι] {Γ : Type}
    (W : List (Letter ι (fun _ => 2) Γ)) (hW : ∀ letter ∈ W, ¬ letter.IsConst) :
    let G : ∀ _ : ι, Gadget 2 := fun j =>
      thetaGadget 2 (max 1 (occurrences W j).length) (le_max_left _ _)
    ∀ v : Compile.Vertex G W, {e : Compile.Edge G W | v ∈ (Compile.graph G W).ends e}.ncard = 2 := by
  intro G v
  have noConst : IsEmpty (Compile.ConstPos W) :=
    ⟨fun i => hW _ (List.get_mem W i.1) i.2⟩
  rcases v with ⟨j, u⟩ | ⟨i, -⟩
  swap
  · exact (noConst.false i).elim
  have image : {e : Compile.Edge G W | (Sum.inl ⟨j, u⟩ : Compile.Vertex G W)
        ∈ (Compile.graph G W).ends e}
      = (fun e => (Sum.inl ⟨j, e⟩ : Compile.Edge G W)) ''
          {e : (G j).E | u ∈ (G j).graph.ends e} := by
    ext (⟨j', e⟩ | i)
    swap
    · exact (noConst.false i).elim
    change (Sum.inl ⟨j, u⟩ : Compile.Vertex G W)
        ∈ ((G j').graph.ends e).map (fun w => (Sum.inl ⟨j', w⟩ : Compile.Vertex G W)) ↔ _
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, h⟩
      have h1 : j' = j := congrArg Sigma.fst (Sum.inl.inj h)
      subst h1
      have h2 : w = u := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      exact ⟨e, h2 ▸ hw, rfl⟩
    · rintro ⟨e', he', h⟩
      have h1 : j = j' := congrArg Sigma.fst (Sum.inl.inj h)
      subst h1
      have h2 : e' = e := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      exact ⟨u, h2 ▸ he', rfl⟩
  rw [image, Set.ncard_image_of_injective]
  · exact theta_two_degree _ _ u
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

lemma sum_length_occurrences {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    (W : List (Letter ι n Γ)) : ∑ j, (occurrences W j).length ≤ W.length := by
  have general : ∀ L : List (Letter ι n Γ × ℕ),
      ∑ j, (L.filterMap fun p => (p.1.ofVar j).map fun f => (p.2, f)).length ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      have step : ∀ j, ((a :: L).filterMap fun p => (p.1.ofVar j).map fun f => (p.2, f)).length
          = (if (a.1.ofVar j).isSome then 1 else 0)
            + (L.filterMap fun p => (p.1.ofVar j).map fun f => (p.2, f)).length := by
        intro j
        rw [List.filterMap_cons]
        cases h : a.1.ofVar j with
        | none => simp
        | some f => simp [Nat.add_comm]
      have one : ∑ j, (if (a.1.ofVar j).isSome then 1 else 0) ≤ 1 := by
        rw [Finset.sum_boole]
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases a with ⟨letter, pos⟩
        cases letter with
        | const g => simp [Letter.ofVar] at hx
        | var i f =>
          unfold Letter.ofVar at hx hy
          by_cases hix : i = x
          · by_cases hiy : i = y
            · exact hix.symm.trans hiy
            · simp [hiy] at hy
          · simp [hix] at hx
      simp only [step, Finset.sum_add_distrib, List.length_cons]
      omega
  have h := general W.zipIdx
  rw [List.length_zipIdx] at h
  exact h

theorem lem_3_2_c_size_proved {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    (W : List (Letter ι n Γ)) (N : ℕ) (hN : ∀ j, n j ≤ N) :
    let G : ∀ j, Gadget (n j) := fun j =>
      thetaGadget (n j) (max 1 (occurrences W j).length) (le_max_left _ _)
    Fintype.card (Compile.Edge G W) ≤ 3 * N * (W.length + Fintype.card ι) + W.length := by
  intro G
  have gadget : ∀ j, Fintype.card (G j).E ≤ 3 * N * ((occurrences W j).length + 1) := by
    intro j
    have e : Fintype.card (G j).E
        = n j * (2 * max 1 (occurrences W j).length + 1) := by
      change Fintype.card (Fin (n j) × Fin (2 * max 1 (occurrences W j).length + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [e]
    calc n j * (2 * max 1 (occurrences W j).length + 1)
        ≤ N * (3 * ((occurrences W j).length + 1)) :=
          Nat.mul_le_mul (hN j) (by omega)
      _ = 3 * N * ((occurrences W j).length + 1) := by ring
  have constants : Fintype.card (Compile.ConstPos W) ≤ W.length := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fin]
  have total : ∑ j, Fintype.card (G j).E ≤ 3 * N * (W.length + Fintype.card ι) := by
    refine (Finset.sum_le_sum fun j _ => gadget j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (sum_length_occurrences W) _)
  rw [Fintype.card_sum, Fintype.card_sigma]
  exact Nat.add_le_add total constants

end GroupMatching
