/-
The theta graph, the fan-cycle and O_10 are simple graphs with exactly the stated perfect
matchings.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Gadgets

@[expose] public section

namespace GroupMatching

/-- Two edges at a vertex: a perfect matching takes exactly one of them. -/
lemma existsUnique_pair {E : Type} {M : Finset E} {inc : E → Prop} {a b : E} (hab : a ≠ b)
    (hinc : ∀ e, inc e ↔ e = a ∨ e = b) : (∃! e, e ∈ M ∧ inc e) ↔ (a ∈ M ↔ b ∉ M) := by
  constructor
  · rintro ⟨e, ⟨heM, hei⟩, huniq⟩
    rcases (hinc e).mp hei with rfl | rfl
    · exact iff_of_true heM fun hb => hab (huniq b ⟨hb, (hinc b).mpr (Or.inr rfl)⟩).symm
    · exact iff_of_false (fun ha => hab (huniq a ⟨ha, (hinc a).mpr (Or.inl rfl)⟩))
        (not_not_intro heM)
  · intro h
    by_cases ha : a ∈ M
    · refine ⟨a, ⟨ha, (hinc a).mpr (Or.inl rfl)⟩, fun e he => ?_⟩
      rcases (hinc e).mp he.2 with rfl | rfl
      · rfl
      · exact absurd he.1 (h.mp ha)
    · have hb : b ∈ M := by
        by_contra hb; exact ha (h.mpr hb)
      refine ⟨b, ⟨hb, (hinc b).mpr (Or.inr rfl)⟩, fun e he => ?_⟩
      rcases (hinc e).mp he.2 with rfl | rfl
      · exact absurd he.1 ha
      · rfl

namespace Theta

variable {p d : ℕ}

lemma node_zero (k : Fin p) : (node k 0 : Vertex p d) = .inl 0 := by simp [node]

lemma node_inner (k : Fin p) (j : Fin (2 * d)) : node k (j.val + 1) = (.inr (k, j) : Vertex p d) := by
  simp [node, j.isLt]

lemma node_last (k : Fin p) : (node k (2 * d + 1) : Vertex p d) = .inl 1 := by simp [node]

lemma node_eq_pole_zero (k : Fin p) (i : ℕ) : (node k i : Vertex p d) = .inl 0 ↔ i = 0 := by
  unfold node
  split_ifs <;> simp_all

lemma node_eq_pole_one (k : Fin p) (i : ℕ) :
    (node k i : Vertex p d) = .inl 1 ↔ i ≠ 0 ∧ ¬ i - 1 < 2 * d := by
  unfold node
  split_ifs <;> simp_all

lemma node_eq_inner (k k' : Fin p) (i : ℕ) (j : Fin (2 * d)) :
    (node k i : Vertex p d) = .inr (k', j) ↔ k = k' ∧ i = j.val + 1 := by
  unfold node
  split_ifs with h0 h
  · simp [h0]
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  · refine iff_of_false (by simp) fun hc => ?_
    have := j.isLt
    omega

/-- The end points of edge `e`. -/
def theEnds (p d : ℕ) (e : Edge p d) : Sym2 (Vertex p d) :=
  s(node e.1 e.2.val, node e.1 (e.2.val + 1))

lemma mem_pole_zero (e : Edge p d) : (.inl 0 : Vertex p d) ∈ theEnds p d e ↔ e.2.val = 0 := by
  rw [theEnds, Sym2.mem_iff, eq_comm, node_eq_pole_zero, eq_comm (a := Sum.inl 0), node_eq_pole_zero]
  omega

lemma mem_pole_one (e : Edge p d) : (.inl 1 : Vertex p d) ∈ theEnds p d e ↔ e.2.val = 2 * d := by
  rw [theEnds, Sym2.mem_iff, eq_comm, node_eq_pole_one, eq_comm (a := Sum.inl 1), node_eq_pole_one]
  have := e.2.isLt
  omega

lemma mem_inner (k : Fin p) (j : Fin (2 * d)) (e : Edge p d) :
    (.inr (k, j) : Vertex p d) ∈ theEnds p d e ↔
      e = (k, ⟨j.val, by omega⟩) ∨ e = (k, ⟨j.val + 1, by omega⟩) := by
  rw [theEnds, Sym2.mem_iff, eq_comm, node_eq_inner, eq_comm (a := Sum.inr (k, j)), node_eq_inner]
  obtain ⟨k', i⟩ := e
  simp only [Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro (⟨h, hi⟩ | ⟨h, hi⟩)
    · exact Or.inr ⟨h, hi⟩
    · exact Or.inl ⟨h, by omega⟩
  · rintro (⟨h, hi⟩ | ⟨h, hi⟩)
    · exact Or.inr ⟨h, by omega⟩
    · exact Or.inl ⟨h, hi⟩

lemma not_isDiag (hd : 1 ≤ d) (e : Edge p d) : ¬ (theEnds p d e).IsDiag := by
  rw [theEnds, Sym2.mk_isDiag_iff]
  intro h
  have hi := e.2.isLt
  by_cases h0 : e.2.val = 0
  · rw [h0, node_zero, eq_comm, node_eq_pole_zero] at h
    omega
  · have hlt : e.2.val - 1 < 2 * d := by omega
    have : (node e.1 e.2.val : Vertex p d) = .inr (e.1, ⟨e.2.val - 1, hlt⟩) :=
      (node_eq_inner _ _ _ _).mpr ⟨rfl, by simp; omega⟩
    rw [this, eq_comm, node_eq_inner] at h
    simp at h
    omega

lemma ends_injective (hd : 1 ≤ d) : Function.Injective (theEnds p d) := by
  intro a b h
  -- every edge has an inner end point, which fixes the path
  have inner : ∀ e : Edge p d, ∃ j : Fin (2 * d), (.inr (e.1, j) : Vertex p d) ∈ theEnds p d e := by
    intro e
    have hi := e.2.isLt
    by_cases h0 : e.2.val = 0
    · exact ⟨⟨0, by omega⟩, (mem_inner _ _ _).mpr (Or.inl (Prod.ext rfl (Fin.ext h0)))⟩
    · exact ⟨⟨e.2.val - 1, by omega⟩, (mem_inner _ _ _).mpr
        (Or.inr (Prod.ext rfl (Fin.ext (by simp; omega))))⟩
  obtain ⟨j, hj⟩ := inner a
  have hk : b.1 = a.1 := by
    have := (mem_inner a.1 j b).mp (h ▸ hj)
    rcases this with rfl | rfl <;> rfl
  -- and the set of positions of its end points fixes the index
  have pos : ∀ (e : Edge p d) (v : Vertex p d), v ∈ theEnds p d e →
      v = node e.1 e.2.val ∨ v = node e.1 (e.2.val + 1) := fun e v hv => Sym2.mem_iff.mp hv
  have index : ∀ (k : Fin p) (i i' : ℕ), i ≤ 2 * d + 1 → i' ≤ 2 * d + 1 →
      (node k i : Vertex p d) = node k i' → i = i' := by
    intro k i i' hi hi' he
    unfold node at he
    split_ifs at he <;> simp_all <;> omega
  have ha := a.2.isLt
  have hb := b.2.isLt
  rw [theEnds, theEnds, hk, Sym2.eq_iff] at h
  refine Prod.ext hk.symm (Fin.ext ?_)
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact index _ _ _ (by omega) (by omega) h1
  · have e1 := index _ _ _ (by omega) (by omega) h1
    have e2 := index _ _ _ (by omega) (by omega) h2
    omega

lemma mem_matching (k : Fin p) (e : Edge p d) :
    e ∈ matching k ↔ if e.1 = k then e.2.val % 2 = 0 else e.2.val % 2 = 1 := by
  simp [matching]

end Theta

open Theta in
set_option linter.unusedVariables false in
/-- The theta graph `B_{p,d}` has exactly the `p` perfect matchings `M^(k)`. -/
theorem thetaGadget_isValid (p d : ℕ) (hd : 1 ≤ d) (hp : 0 < p) :
    (thetaGadget p d hd).IsValid Theta.matching := by
  have first : ∀ k k' : Fin p, ((k', ⟨0, by omega⟩) : Edge p d) ∈ Theta.matching k ↔ k' = k := by
    intro k k'
    rw [mem_matching]
    split_ifs with h
    · simpa using h
    · simpa using h
  have atInner : ∀ (M : Finset (Edge p d)) (k : Fin p) (j : Fin (2 * d)),
      (∃! e, e ∈ M ∧ (.inr (k, j) : Vertex p d) ∈ theEnds p d e) ↔
        (((k, ⟨j.val, by omega⟩) : Edge p d) ∈ M ↔ ((k, ⟨j.val + 1, by omega⟩) : Edge p d) ∉ M) := by
    intro M k j
    exact existsUnique_pair (by simp [Fin.ext_iff]) (mem_inner k j)
  have perfect : ∀ k : Fin p, ∀ v : Vertex p d,
      ∃! e, e ∈ Theta.matching k ∧ v ∈ theEnds p d e := by
    intro k v
    rcases v with side | ⟨k', j⟩
    · fin_cases side
      · refine ⟨(k, ⟨0, by omega⟩), ⟨(first k k).mpr rfl, (mem_pole_zero _).mpr rfl⟩, ?_⟩
        rintro ⟨k', i⟩ ⟨hm, hv⟩
        have hi : i = ⟨0, by omega⟩ := Fin.ext ((mem_pole_zero _).mp hv)
        subst hi
        rw [(first k k').mp hm]
      · refine ⟨(k, ⟨2 * d, by omega⟩), ⟨by simp [mem_matching], (mem_pole_one _).mpr rfl⟩, ?_⟩
        rintro ⟨k', i⟩ ⟨hm, hv⟩
        have hi : i.val = 2 * d := (mem_pole_one _).mp hv
        rw [mem_matching] at hm
        split_ifs at hm with h
        · exact Prod.ext h (Fin.ext hi)
        · simp only at hm; omega
    · rw [atInner]
      simp only [mem_matching]
      split_ifs <;> omega
  have complete : ∀ M : Finset (Edge p d), (∀ v : Vertex p d, ∃! e, e ∈ M ∧ v ∈ theEnds p d e) →
      ∃ k, Theta.matching k = M := by
    intro M hM'
    obtain ⟨⟨k, i⟩, ⟨hmem, hv⟩, huniq⟩ := hM' (.inl 0)
    have hi : i = ⟨0, by omega⟩ := Fin.ext ((mem_pole_zero _).mp hv)
    subst hi
    refine ⟨k, Finset.ext fun e => ?_⟩
    obtain ⟨k', i, hi⟩ := e
    have zero : ((k', ⟨0, by omega⟩) : Edge p d) ∈ M ↔ k' = k := by
      constructor
      · intro h
        exact congrArg Prod.fst (huniq _ ⟨h, (mem_pole_zero _).mpr rfl⟩)
      · rintro rfl; exact hmem
    have along : ∀ (i : ℕ) (hi : i < 2 * d + 1),
        (((k', ⟨i, hi⟩) : Edge p d) ∈ M ↔ if k' = k then i % 2 = 0 else i % 2 = 1) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [zero]
        split_ifs with h <;> simp [h]
      | succ i ih =>
        intro hi
        have h1 : (((k', ⟨i, by omega⟩) : Edge p d) ∈ M ↔ ((k', ⟨i + 1, hi⟩) : Edge p d) ∉ M) :=
          (atInner M k' ⟨i, by omega⟩).mp (hM' _)
        rw [ih (by omega)] at h1
        have h2 : ((k', ⟨i + 1, hi⟩) : Edge p d) ∈ M ↔ ¬ (if k' = k then i % 2 = 0 else i % 2 = 1) :=
          ⟨fun h hc => h1.mp hc h, fun h => by
            by_contra hn; exact h (h1.mpr hn)⟩
        rw [h2]
        split_ifs <;> omega
    rw [mem_matching, along i hi]
  refine ⟨?_, fun M => ⟨fun hM => complete M hM, ?_⟩, ?_, ?_⟩
  · intro k k' h
    exact (first k' k).mp (h ▸ (first k k).mpr rfl)
  · rintro ⟨k, rfl⟩
    exact perfect k
  · intro t k e h k'
    change (if h : 2 * t < 2 * d + 1 then some ((k, ⟨2 * t, h⟩) : Edge p d) else none) = some e at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    change (k, ⟨2 * t, ht⟩) ∈ Theta.matching k' ↔ k' = k
    rw [mem_matching]
    split_ifs with hk
    · simp only at hk ⊢
      exact iff_of_true (by omega) hk.symm
    · simp only at hk ⊢
      exact iff_of_false (by omega) fun h => hk h.symm
  · intro t t' k k' e h h'
    change (if h : 2 * t < 2 * d + 1 then some ((k, ⟨2 * t, h⟩) : Edge p d) else none) = some e at h
    change (if h : 2 * t' < 2 * d + 1 then some ((k', ⟨2 * t', h⟩) : Edge p d) else none) = some e at h'
    split_ifs at h h' with ht ht'
    obtain rfl := Option.some.inj h
    have := Option.some.inj h'
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    exact ⟨by omega, this.1.symm⟩

/-- `O_10` has exactly the three perfect matchings `M_0, M_1, M_2`. -/
theorem o10Gadget_isValid : o10Gadget.IsValid O10.matching := by
  have inc : ∀ (e : Fin 11) (v : Fin 10), v ∈ O10.ends e ↔
      v = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] e ∨ v = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 3] e := by
    intro e v
    have h : O10.ends e = s(![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] e, ![1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 3] e) := by
      revert e; decide
    rw [h, Sym2.mem_iff]
  have table : ∀ M : Finset (Fin 11),
      (∀ v : Fin 10, (M.filter fun e => v = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] e
        ∨ v = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 3] e).card = 1) ↔ ∃ k : Fin 3, O10.matching k = M := by
    decide +kernel
  have key : ∀ M : Finset (Fin 11),
      (∀ v : Fin 10, ∃! e, e ∈ M ∧ v ∈ O10.ends e) ↔ ∃ k, O10.matching k = M := by
    intro M
    rw [← table M]
    refine forall_congr' fun v => ?_
    rw [Finset.card_eq_one, Finset.singleton_iff_unique_mem]
    simp only [Finset.mem_filter, inc]
  refine ⟨?_, fun M => key M, ?_, ?_⟩
  · have : ∀ a b : Fin 3, O10.matching a = O10.matching b → a = b := by decide
    exact fun a b h => this a b h
  · intro t k e h k'
    change (if k = 1 then O10.privateEdges[t]? else none) = some e at h
    split_ifs at h with hk
    subst hk
    have hmem := List.mem_of_getElem? h
    have : ∀ e ∈ O10.privateEdges, ∀ k' : Fin 3, e ∈ O10.matching k' ↔ k' = 1 := by decide
    exact this e hmem k'
  · intro t t' k k' e h h'
    change (if k = 1 then O10.privateEdges[t]? else none) = some e at h
    change (if k' = 1 then O10.privateEdges[t']? else none) = some e at h'
    split_ifs at h h' with hk hk'
    refine ⟨?_, hk.trans hk'.symm⟩
    obtain ⟨ht, hget⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨ht', hget'⟩ := List.getElem?_eq_some_iff.mp h'
    have hnd : O10.privateEdges.Nodup := by decide
    exact (hnd.getElem_inj_iff (hi := ht) (hj := ht')).mp (hget.trans hget'.symm)

namespace Fan

variable {l : ℕ}

lemma ends_not_isDiag' (hl : 2 ≤ l) (e : Edge l) : ¬ (ends hl e).IsDiag := by
  rcases e with i | i | c | ⟨s, step⟩
  · simp [ends]
  · simp [ends]
  · simp [ends]
  · fin_cases step <;> simp [ends]

set_option maxHeartbeats 1600000 in
-- one case for each pair of edge shapes
lemma ends_injective' (hl : 2 ≤ l) : Function.Injective (ends hl) := by
  intro a b h
  rcases a with i | i | c | ⟨s, step⟩ <;> rcases b with i' | i' | c' | ⟨s', step'⟩ <;>
    (try fin_cases step) <;> (try fin_cases step') <;> (try cases s) <;> (try cases s') <;>
    simp [ends, Fin.ext_iff] at h ⊢ <;> omega

/-- The edges at `u_i`, `v_i`, `p`, `q`. -/
lemma mem_p (hl : 2 ≤ l) (s : Bool) (e : Edge l) :
    Vertex.p s ∈ ends hl e ↔ e = .path s 0 ∨ e = .path s 1 := by
  rcases e with i | i | c | ⟨s', step⟩
  · simp [ends]
  · simp [ends]
  · simp [ends]
  · fin_cases step <;> simp [ends, eq_comm]

lemma mem_q (hl : 2 ≤ l) (s : Bool) (e : Edge l) :
    Vertex.q s ∈ ends hl e ↔ e = .path s 1 ∨ e = .path s 2 := by
  rcases e with i | i | c | ⟨s', step⟩
  · simp [ends]
  · simp [ends]
  · simp [ends]
  · fin_cases step <;> simp [ends, eq_comm]

lemma mem_v (hl : 2 ≤ l) (i : Fin (l - 1)) (e : Edge l) :
    Vertex.v ⟨i.val, by omega⟩ ∈ ends hl e ↔ e = .uv i ∨ e = .vu i := by
  have hi := i.isLt
  have hne : ¬ i.val = l - 1 := by omega
  rcases e with j | j | c | ⟨s, step⟩
  · simp [ends, Fin.ext_iff, eq_comm]
  · simp [ends, Fin.ext_iff, eq_comm]
  · simp [ends, Fin.ext_iff, hne]
  · fin_cases step <;> simp [ends, Fin.ext_iff, hne]

lemma mem_v_last (hl : 2 ≤ l) (e : Edge l) :
    Vertex.v ⟨l - 1, by omega⟩ ∈ ends hl e ↔
      (∃ c, e = .chord c) ∨ e = .path false 2 ∨ e = .path true 2 := by
  rcases e with j | j | c | ⟨s, step⟩
  · have := j.isLt
    simp [ends, Fin.ext_iff]; omega
  · have := j.isLt
    simp [ends, Fin.ext_iff]; omega
  · simp [ends]
  · fin_cases step <;> cases s <;> simp [ends]

lemma mem_u_zero (hl : 2 ≤ l) (e : Edge l) :
    Vertex.u ⟨0, by omega⟩ ∈ ends hl e ↔ e = .uv ⟨0, by omega⟩ ∨ e = .path false 0 := by
  rcases e with j | j | c | ⟨s, step⟩
  · simp [ends, Fin.ext_iff, eq_comm]
  · simp [ends, Fin.ext_iff]
  · simp [ends, Fin.ext_iff]
  · fin_cases step <;> cases s <;> simp [ends, Fin.ext_iff]
    omega

lemma mem_u_last (hl : 2 ≤ l) (e : Edge l) :
    Vertex.u ⟨l - 1, by omega⟩ ∈ ends hl e ↔ e = .vu ⟨l - 2, by omega⟩ ∨ e = .path true 0 := by
  rcases e with j | j | c | ⟨s, step⟩
  · have := j.isLt
    simp [ends, Fin.ext_iff]; omega
  · have := j.isLt
    simp [ends, Fin.ext_iff]; omega
  · have := c.isLt
    simp [ends, Fin.ext_iff]; omega
  · fin_cases step <;> cases s <;> simp [ends, Fin.ext_iff]
    omega

lemma mem_u_mid (hl : 2 ≤ l) (c : Fin (l - 2)) (e : Edge l) :
    Vertex.u ⟨c.val + 1, by omega⟩ ∈ ends hl e ↔
      e = .vu ⟨c.val, by omega⟩ ∨ e = .uv ⟨c.val + 1, by omega⟩ ∨ e = .chord c := by
  have hc := c.isLt
  rcases e with j | j | c' | ⟨s, step⟩
  · simp [ends, Fin.ext_iff, eq_comm]
  · simp [ends, Fin.ext_iff, eq_comm]
  · simp [ends, Fin.ext_iff, eq_comm]
  · have h1 : ¬ c.val + 1 = l - 1 := by omega
    fin_cases step <;> cases s <;> simp [ends, Fin.ext_iff, h1]

lemma mem_matching (k : Fin l) (e : Edge l) : e ∈ matching k ↔ inMatching k e := by
  simp [matching]

lemma mem_uv (k : Fin l) (i : Fin (l - 1)) : Edge.uv i ∈ matching k ↔ i.val < k.val := by
  rw [mem_matching]; simp only [inMatching]
  have := i.isLt; have := k.isLt; omega

lemma mem_vu (k : Fin l) (i : Fin (l - 1)) : Edge.vu i ∈ matching k ↔ k.val ≤ i.val := by
  rw [mem_matching]; simp only [inMatching]
  have := i.isLt; have := k.isLt; omega

lemma mem_chord (k : Fin l) (c : Fin (l - 2)) : Edge.chord c ∈ matching k ↔ c.val + 1 = k.val := by
  rw [mem_matching]; rfl

lemma mem_path_end (k : Fin l) (s : Bool) :
    (Edge.path s 0 ∈ matching k ↔ if s then k.val = l - 1 else k.val = 0) ∧
    (Edge.path s 2 ∈ matching k ↔ if s then k.val = l - 1 else k.val = 0) ∧
    (Edge.path s 1 ∈ matching k ↔ ¬ if s then k.val = l - 1 else k.val = 0) := by
  simp only [mem_matching, inMatching]
  cases s <;> simp

/-- Every vertex of `H_l` lies on exactly one edge of the matching `k`. -/
lemma perfect (hl : 2 ≤ l) (k : Fin l) (vertex : Vertex l) :
    ∃! e, e ∈ matching k ∧ vertex ∈ ends hl e := by
  have hk := k.isLt
  have first : 0 < l := by omega
  have final : l - 1 < l := by omega
  rcases vertex with i | i | s | s
  · by_cases h0 : i.val = 0
    · obtain rfl : i = ⟨0, first⟩ := Fin.ext h0
      rw [existsUnique_pair (by simp) (mem_u_zero hl), mem_uv, (mem_path_end k false).1]
      simp; omega
    by_cases hlast : i.val = l - 1
    · obtain rfl : i = ⟨l - 1, final⟩ := Fin.ext hlast
      rw [existsUnique_pair (by simp) (mem_u_last hl), mem_vu, (mem_path_end k true).1]
      simp; omega
    -- an inner `u`: three edges
    obtain ⟨c, rfl⟩ : ∃ c : Fin (l - 2), i = ⟨c.val + 1, by omega⟩ :=
      ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hc := c.isLt
    simp only [mem_u_mid hl c]
    rcases lt_trichotomy k.val (c.val + 1) with h | h | h
    · refine ⟨.vu ⟨c.val, by omega⟩, ⟨(mem_vu _ _).mpr (by simp; omega), Or.inl rfl⟩, ?_⟩
      rintro e ⟨hm, rfl | rfl | rfl⟩
      · rfl
      · rw [mem_uv] at hm; simp at hm; omega
      · rw [mem_chord] at hm; omega
    · refine ⟨.chord c, ⟨(mem_chord _ _).mpr h.symm, Or.inr (Or.inr rfl)⟩, ?_⟩
      rintro e ⟨hm, rfl | rfl | rfl⟩
      · rw [mem_vu] at hm; simp at hm; omega
      · rw [mem_uv] at hm; simp at hm; omega
      · rfl
    · refine ⟨.uv ⟨c.val + 1, by omega⟩, ⟨(mem_uv _ _).mpr (by simpa using h),
        Or.inr (Or.inl rfl)⟩, ?_⟩
      rintro e ⟨hm, rfl | rfl | rfl⟩
      · rw [mem_vu] at hm; simp at hm; omega
      · rfl
      · rw [mem_chord] at hm; omega
  · by_cases hlast : i.val = l - 1
    · obtain rfl : i = ⟨l - 1, final⟩ := Fin.ext hlast
      simp only [mem_v_last hl]
      by_cases h0 : k.val = 0
      · refine ⟨.path false 2, ⟨(mem_path_end k false).2.1.mpr (by simpa), Or.inr (Or.inl rfl)⟩, ?_⟩
        rintro e ⟨hm, ⟨c, rfl⟩ | rfl | rfl⟩
        · rw [mem_chord] at hm; omega
        · rfl
        · rw [(mem_path_end k true).2.1] at hm; simp at hm; omega
      by_cases h1 : k.val = l - 1
      · refine ⟨.path true 2, ⟨(mem_path_end k true).2.1.mpr (by simpa), Or.inr (Or.inr rfl)⟩, ?_⟩
        rintro e ⟨hm, ⟨c, rfl⟩ | rfl | rfl⟩
        · have := c.isLt
          rw [mem_chord] at hm; omega
        · rw [(mem_path_end k false).2.1] at hm; simp at hm; omega
        · rfl
      refine ⟨.chord ⟨k.val - 1, by omega⟩, ⟨(mem_chord _ _).mpr (by simp; omega),
        Or.inl ⟨_, rfl⟩⟩, ?_⟩
      rintro e ⟨hm, ⟨c, rfl⟩ | rfl | rfl⟩
      · rw [mem_chord] at hm
        exact congrArg Edge.chord (Fin.ext (by simp; omega))
      · rw [(mem_path_end k false).2.1] at hm; simp at hm; omega
      · rw [(mem_path_end k true).2.1] at hm; simp at hm; omega
    · have hi := i.isLt
      have below : ∀ j : Fin (l - 1), j.val < l := fun j => by have := j.isLt; omega
      obtain ⟨j, rfl⟩ : ∃ j : Fin (l - 1), i = ⟨j.val, below j⟩ :=
        ⟨⟨i.val, by omega⟩, rfl⟩
      rw [existsUnique_pair (by simp) (mem_v hl j), mem_uv, mem_vu]
      omega
  · rw [existsUnique_pair (by simp) (mem_p hl s), (mem_path_end k s).1, (mem_path_end k s).2.2,
      not_not]
  · rw [existsUnique_pair (by simp) (mem_q hl s), (mem_path_end k s).2.2, (mem_path_end k s).2.1]

set_option maxHeartbeats 1600000 in
-- a long induction along the chain of vertices
/-- A perfect matching of `H_l` is one of the matchings `k`. -/
lemma eq_matching (hl : 2 ≤ l) (M : Finset (Edge l))
    (hM : ∀ vertex : Vertex l, ∃! e, e ∈ M ∧ vertex ∈ ends hl e) : ∃ k, matching k = M := by
  have hp : ∀ s, (Edge.path s 0 ∈ M ↔ (.path s 1 : Edge l) ∉ M) := fun s =>
    (existsUnique_pair (by simp) (mem_p hl s)).mp (hM _)
  have hq : ∀ s, ((.path s 1 : Edge l) ∈ M ↔ (.path s 2 : Edge l) ∉ M) := fun s =>
    (existsUnique_pair (by simp) (mem_q hl s)).mp (hM _)
  -- the edge at `v_l` determines the matching
  obtain ⟨last, ⟨hlast, hv⟩, huniq⟩ := hM (.v ⟨l - 1, by omega⟩)
  obtain ⟨k, hfalse, htrue, hchord⟩ : ∃ k : Fin l,
      ((.path false 2 : Edge l) ∈ M ↔ k.val = 0) ∧ ((.path true 2 : Edge l) ∈ M ↔ k.val = l - 1) ∧
      ∀ c : Fin (l - 2), (Edge.chord c ∈ M ↔ c.val + 1 = k.val) := by
    have only : ∀ e : Edge l, Vertex.v ⟨l - 1, by omega⟩ ∈ ends hl e → (e ∈ M ↔ e = last) :=
      fun e he => ⟨fun h => huniq e ⟨h, he⟩, fun h => h ▸ hlast⟩
    have o1 := only (.path false 2) ((mem_v_last hl _).mpr (Or.inr (Or.inl rfl)))
    have o2 := only (.path true 2) ((mem_v_last hl _).mpr (Or.inr (Or.inr rfl)))
    have o3 := fun c => only (.chord c) ((mem_v_last hl _).mpr (Or.inl ⟨c, rfl⟩))
    rcases (mem_v_last hl last).mp hv with ⟨c0, rfl⟩ | rfl | rfl
    · have := c0.isLt
      refine ⟨⟨c0.val + 1, by omega⟩, ?_, ?_, fun c => ?_⟩
      · rw [o1]; simp
      · rw [o2]; simp; omega
      · rw [o3]; simp [Fin.ext_iff]
    · refine ⟨⟨0, by omega⟩, ?_, ?_, fun c => ?_⟩
      · simpa using o1
      · rw [o2]; simp; omega
      · rw [o3]; simp
    · refine ⟨⟨l - 1, by omega⟩, ?_, ?_, fun c => ?_⟩
      · rw [o1]; simp; omega
      · simpa using o2
      · have := c.isLt
        rw [o3]; simp; omega
  have hk := k.isLt
  have uv : ∀ (i : ℕ) (hi : i < l - 1), ((.uv ⟨i, hi⟩ : Edge l) ∈ M ↔ i < k.val) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h := (existsUnique_pair (by simp) (mem_u_zero hl)).mp (hM _)
      have h0 : (.path false 0 : Edge l) ∈ M ↔ k.val = 0 := by
        have a := hp false
        have b := hq false
        rw [← hfalse]
        tauto
      rw [h, h0]
      omega
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have hvu : (.vu ⟨i, by omega⟩ : Edge l) ∈ M ↔ ¬ i < k.val := by
        have h := (existsUnique_pair (by simp) (mem_v hl ⟨i, by omega⟩)).mp (hM _)
        rw [← prev]
        tauto
      have c : Fin (l - 2) := ⟨i, by omega⟩
      obtain ⟨e, ⟨he, hve⟩, huniq'⟩ := hM (.u ⟨i + 1, by omega⟩)
      have mid := mem_u_mid hl ⟨i, by omega⟩
      have only : ∀ e' : Edge l, Vertex.u ⟨i + 1, by omega⟩ ∈ ends hl e' → e' ∈ M → e' = e :=
        fun e' h1 h2 => huniq' e' ⟨h2, h1⟩
      have m1 : Vertex.u ⟨i + 1, by omega⟩ ∈ ends hl (.vu ⟨i, by omega⟩) := (mid _).mpr (Or.inl rfl)
      have m2 : Vertex.u ⟨i + 1, by omega⟩ ∈ ends hl (.uv ⟨i + 1, hi⟩) :=
        (mid _).mpr (Or.inr (Or.inl rfl))
      have m3 : Vertex.u ⟨i + 1, by omega⟩ ∈ ends hl (.chord ⟨i, by omega⟩) :=
        (mid _).mpr (Or.inr (Or.inr rfl))
      constructor
      · intro h
        have e2 := only _ m2 h
        by_contra hcon
        by_cases h3 : i + 1 = k.val
        · have e3 := only _ m3 ((hchord _).mpr h3)
          rw [← e2] at e3
          exact absurd e3 (by simp)
        · have e1 := only _ m1 (hvu.mpr (by omega))
          rw [← e2] at e1
          exact absurd e1 (by simp)
      · intro h
        rcases (mid e).mp hve with rfl | rfl | rfl
        · exact absurd (hvu.mp he) (by omega)
        · exact he
        · have := (hchord _).mp he
          simp at this; omega
  refine ⟨k, Finset.ext fun e => ?_⟩
  rcases e with i | i | c | ⟨s, step⟩
  · rw [mem_uv]; exact (uv i.val i.isLt).symm
  · rw [mem_vu]
    have h := (existsUnique_pair (by simp) (mem_v hl i)).mp (hM _)
    have := uv i.val i.isLt
    have h' : (.vu i : Edge l) ∈ M ↔ ¬ i.val < k.val := by
      rw [← this]; tauto
    rw [h']; omega
  · rw [mem_chord]; exact (hchord c).symm
  · have h2 : (.path s 2 : Edge l) ∈ M ↔ if s then k.val = l - 1 else k.val = 0 := by
      cases s <;> simpa
    have a := hp s
    have b := hq s
    have m := mem_path_end k s
    fin_cases step
    · change Edge.path s 0 ∈ matching k ↔ Edge.path s 0 ∈ M
      rw [m.1, ← h2]; tauto
    · change Edge.path s 1 ∈ matching k ↔ Edge.path s 1 ∈ M
      rw [m.2.2, ← h2]; tauto
    · change Edge.path s 2 ∈ matching k ↔ Edge.path s 2 ∈ M
      rw [m.2.1, h2]

end Fan

/-- The fan-cycle `H_l` has exactly `l` perfect matchings, with the stated private edges. -/
theorem fanGadget_isValid (l : ℕ) (hl : 2 ≤ l) : (fanGadget l hl).IsValid Fan.matching := by
  -- occurrences `0, 1` belong to the first matching, `2, 3` to the last
  have slots : ∀ (t : ℕ) (k : Fin l) (e : Fan.Edge l), (fanGadget l hl).slot t k = some e →
      ∃ s : Bool, (if s then k.val = l - 1 else k.val = 0) ∧
        ((t = (if s then 2 else 0) ∧ e = .path s 0) ∨ (t = (if s then 3 else 1) ∧ e = .path s 2)) := by
    intro t k e h
    change (if k.val = 0 then [Fan.Edge.path false 0, Fan.Edge.path false 2][t]?
      else if k.val = l - 1 then
        (if t = 2 then some (Fan.Edge.path true 0)
         else if t = 3 then some (Fan.Edge.path true 2) else none)
      else none) = some e at h
    split_ifs at h with h0 h1 h2 h3
    · refine ⟨false, by simpa using h0, ?_⟩
      match t, h with
      | 0, h => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      | 1, h => exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · exact ⟨true, by simpa using h1, Or.inl ⟨h2, (Option.some.inj h).symm⟩⟩
    · exact ⟨true, by simpa using h1, Or.inr ⟨h3, (Option.some.inj h).symm⟩⟩
  have side : ∀ (k : Fin l) (s : Bool), (if s then k.val = l - 1 else k.val = 0) →
      ∀ k' : Fin l, (if s then k'.val = l - 1 else k'.val = 0) ↔ k' = k := by
    intro k s h k'
    rw [Fin.ext_iff]
    cases s <;> simp at h ⊢ <;> omega
  refine ⟨?_, fun M => ⟨fun hM => Fan.eq_matching hl M hM, ?_⟩, ?_, ?_⟩
  · intro a b h
    obtain ⟨e, ⟨hm, hv⟩, -⟩ := Fan.perfect hl a (.v ⟨l - 1, by omega⟩)
    have hm' : e ∈ Fan.matching b := h ▸ hm
    rcases (Fan.mem_v_last hl e).mp hv with ⟨c, rfl⟩ | rfl | rfl
    · rw [Fan.mem_chord] at hm hm'
      exact Fin.ext (by omega)
    · rw [(Fan.mem_path_end _ false).2.1] at hm hm'
      exact Fin.ext (by simp at hm hm'; omega)
    · rw [(Fan.mem_path_end _ true).2.1] at hm hm'
      exact Fin.ext (by simp at hm hm'; omega)
  · rintro ⟨k, rfl⟩
    exact Fan.perfect hl k
  · intro t k e h k'
    obtain ⟨s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := slots t k e h
    · exact (Fan.mem_path_end k' s).1.trans (side k s hs k')
    · exact (Fan.mem_path_end k' s).2.1.trans (side k s hs k')
  · intro t t' k k' e h h'
    obtain ⟨s, hs, ht⟩ := slots t k e h
    obtain ⟨s', hs', ht'⟩ := slots t' k' e h'
    have key : t = t' ∧ s = s' := by
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        simp at h2 <;> subst h2 <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := key
    exact ⟨rfl, ((side k s hs k').mp hs').symm⟩

end GroupMatching
