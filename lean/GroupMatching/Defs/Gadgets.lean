/-
The gadgets of the paper: the theta graph B_{p,d}, the fan-cycle H_l, and the graph O_10.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Words

@[expose] public section

namespace GroupMatching

/-! ### The theta graph `B_{p,d}`: `p` paths of length `2d+1` between two poles. -/

namespace Theta

/-- Two poles and `2d` inner vertices on each of the `p` paths. -/
abbrev Vertex (p d : ℕ) := Fin 2 ⊕ (Fin p × Fin (2 * d))

/-- Edge number `i` (from `0`) of path number `k`. -/
abbrev Edge (p d : ℕ) := Fin p × Fin (2 * d + 1)

/-- The `i`-th node of path `k`, `i = 0, ..., 2d+1`: first pole, inner nodes, second pole. -/
def node {p d : ℕ} (k : Fin p) (i : ℕ) : Vertex p d :=
  if _h0 : i = 0 then .inl 0
  else if h : i - 1 < 2 * d then .inr (k, ⟨i - 1, h⟩) else .inl 1

/-- On the nodes `0, ..., 2d+1`, equal nodes have equal numbers, and the same path unless the
node is a pole. -/
theorem node_inj {p d : ℕ} (k k' : Fin p) (i i' : ℕ) (hi : i ≤ 2 * d + 1) (hi' : i' ≤ 2 * d + 1)
    (h : (node k i : Vertex p d) = node k' i') :
    i = i' ∧ (k = k' ∨ i = 0 ∨ i = 2 * d + 1) := by
  unfold node at h
  split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega

/-- The matching `M^(k)`: path `k` takes its edges `0, 2, ..., 2d`, every other path takes its
edges `1, 3, ..., 2d-1`. -/
def matching {p d : ℕ} (k : Fin p) : Finset (Edge p d) :=
  Finset.univ.filter fun e => if e.1 = k then e.2.val % 2 = 0 else e.2.val % 2 = 1

end Theta

/-- The theta graph `B_{p,d}`; it needs `d ≥ 1` to be a simple graph.
The `t`-th private edge of matching `k` is edge `2t` of path `k`. -/
def thetaGadget (p d : ℕ) (hd : 1 ≤ d) : Gadget p where
  V := Theta.Vertex p d
  E := Theta.Edge p d
  graph :=
    { ends := fun e => s(Theta.node e.1 e.2.val, Theta.node e.1 (e.2.val + 1))
      ends_injective := by
        rintro ⟨k, i⟩ ⟨k', i'⟩ h
        have hi := i.isLt
        have hi' := i'.isLt
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨first, same1⟩ := Theta.node_inj k k' _ _ (by omega) (by omega) h1
          obtain ⟨-, same2⟩ := Theta.node_inj k k' _ _ (by omega) (by omega) h2
          have hpath : k = k' := by
            rcases same1 with same | pole | pole
            · exact same
            · rcases same2 with same | pole2 | pole2
              · exact same
              · omega
              · omega
            · omega
          exact Prod.ext hpath (Fin.ext first)
        · have first := (Theta.node_inj k k' _ _ (by omega) (by omega) h1).1
          have second := (Theta.node_inj k k' _ _ (by omega) (by omega) h2).1
          omega
      ends_not_isDiag := by
        rintro ⟨k, i⟩ h
        have hi := i.isLt
        have := (Theta.node_inj k k i.val (i.val + 1) (by omega) (by omega)
          (Sym2.mk_isDiag_iff.mp h)).1
        omega }
  slot := fun t k => if h : 2 * t < 2 * d + 1 then some (k, ⟨2 * t, h⟩) else none

/-- The theta graph with paths of length `2d+3`, whose private edges skip the first one: for
`t < d` the `t`-th private edge of matching `k` is edge `2t+2` of path `k` (Remark 1.7 of the
expanded version). -/
def longThetaGadget (p d : ℕ) : Gadget p where
  V := Theta.Vertex p (d + 1)
  E := Theta.Edge p (d + 1)
  graph := (thetaGadget p (d + 1) (Nat.le_add_left 1 d)).graph
  slot := fun t k => if h : t < d then some (k, ⟨2 * t + 2, by omega⟩) else none

/-! ### The fan-cycle `H_l`. Indices are `0, ..., l-1`; the paper's `v_l` is `v (l-1)`. -/

namespace Fan

/-- `u_i`, `v_i`, and the four subdivision vertices `p_1, q_1` (`false`), `p_2, q_2` (`true`). -/
inductive Vertex (l : ℕ) where
  | u (i : Fin l)
  | v (i : Fin l)
  | p (second : Bool)
  | q (second : Bool)
  deriving DecidableEq, Fintype

/-- The edges of `H_l`. -/
inductive Edge (l : ℕ) where
  /-- `u_i v_i` for `i < l - 1` (the edge `u_l v_l` is subdivided). -/
  | uv (i : Fin (l - 1))
  /-- `v_i u_{i+1}` for `i < l - 1` (the edge `v_l u_1` is subdivided). -/
  | vu (i : Fin (l - 1))
  /-- The chord `u_k v_l`, `2 ≤ k ≤ l - 1`. -/
  | chord (k : Fin (l - 2))
  /-- Edge number `0, 1, 2` of the path `u_1 - p_1 - q_1 - v_l` (`false`) or
  `u_l - p_2 - q_2 - v_l` (`true`). -/
  | path (second : Bool) (step : Fin 3)
  deriving DecidableEq, Fintype

/-- End points, for `l ≥ 2`. -/
def ends {l : ℕ} (hl : 2 ≤ l) : Edge l → Sym2 (Vertex l)
  | .uv i => s(.u ⟨i.val, by omega⟩, .v ⟨i.val, by omega⟩)
  | .vu i => s(.v ⟨i.val, by omega⟩, .u ⟨i.val + 1, by omega⟩)
  | .chord k => s(.u ⟨k.val + 1, by omega⟩, .v ⟨l - 1, by omega⟩)
  | .path second step =>
      let start : Vertex l := .u ⟨if second then l - 1 else 0, by split <;> omega⟩
      if step = 0 then s(start, .p second)
      else if step = 1 then s(.p second, .q second)
      else s(.q second, .v ⟨l - 1, by omega⟩)

end Fan

/-- Is the edge in the matching number `k` (the paper's `M^(k+1)`)?
`k = 0`: `v_l` is matched to `q_1`; `k = l-1`: to `q_2`; otherwise to `u_{k+1}`. -/
def Fan.inMatching {l : ℕ} (k : Fin l) : Fan.Edge l → Prop
  | .uv i => k.val = l - 1 ∨ (k.val ≠ 0 ∧ i.val < k.val)
  | .vu i => k.val = 0 ∨ (k.val ≠ l - 1 ∧ k.val ≤ i.val)
  | .chord c => c.val + 1 = k.val
  | .path second step =>
      if step = 1 then (if second then k.val ≠ l - 1 else k.val ≠ 0)
      else (if second then k.val = l - 1 else k.val = 0)

open Classical in
/-- The matchings of `H_l`. -/
noncomputable def Fan.matching {l : ℕ} (k : Fin l) : Finset (Fan.Edge l) :=
  Finset.univ.filter (Fan.inMatching k)

/-- The fan-cycle `H_l` (`l ≥ 2`). -/
def fanGraph (l : ℕ) (hl : 2 ≤ l) : OEGraph (Fan.Vertex l) (Fan.Edge l) where
  ends := Fan.ends hl
  ends_injective := by
    intro e e' h
    rcases e with i | i | c | ⟨s, st⟩ <;> rcases e' with i' | i' | c' | ⟨s', st'⟩ <;>
      (try fin_cases st) <;> (try fin_cases st') <;> (try cases s) <;> (try cases s') <;>
      simp [Fan.ends, Fin.ext_iff] at h ⊢ <;> omega
  ends_not_isDiag := by
    intro e h
    rcases e with i | i | c | ⟨s, st⟩ <;> (try fin_cases st) <;> (try cases s) <;>
      simp [Fan.ends, Fin.ext_iff] at h

/-- `H_l` as a gadget. Occurrences number `0, 1` of the variable use the private edges
`u_1 p_1`, `q_1 v_l` of the first matching; occurrences number `2, 3` use the private edges
`u_l p_2`, `q_2 v_l` of the last matching. -/
def fanGadget (l : ℕ) (hl : 2 ≤ l) : Gadget l where
  V := Fan.Vertex l
  E := Fan.Edge l
  graph := fanGraph l hl
  slot := fun t k =>
    if k.val = 0 then [Fan.Edge.path false 0, Fan.Edge.path false 2][t]?
    else if k.val = l - 1 then
      (if t = 2 then some (Fan.Edge.path true 0)
       else if t = 3 then some (Fan.Edge.path true 2) else none)
    else none

/-! ### The graph `O_10`: a 10-cycle with one chord. Vertex `i` is the paper's `v_{i+1}`. -/

namespace O10

/-- Edges `0..9` of the cycle (edge `i` joins `i` and `i+1 mod 10`), edge `10` the chord. -/
def ends (e : Fin 11) : Sym2 (Fin 10) :=
  if h : e.val < 10 then s(⟨e.val, h⟩, ⟨(e.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
  else s(0, 3)

/-- `M_0`, `M_1`, `M_2` of the paper. -/
def matching : Fin 3 → Finset (Fin 11) :=
  ![{0, 2, 4, 6, 8}, {1, 3, 5, 7, 9}, {10, 1, 4, 6, 8}]

/-- The four edges `v4v5, v6v7, v8v9, v10v1`, which lie in `M_1` alone. -/
def privateEdges : List (Fin 11) := [3, 5, 7, 9]

end O10

/-- The graph `O_10`, with the four private edges of `M_1` as slots. -/
def o10Gadget : Gadget 3 where
  V := Fin 10
  E := Fin 11
  graph :=
    { ends := O10.ends
      ends_injective := by decide
      ends_not_isDiag := by decide }
  slot := fun t k => if k = 1 then O10.privateEdges[t]? else none

end GroupMatching
