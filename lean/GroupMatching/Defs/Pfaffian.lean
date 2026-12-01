/-
The Pfaffian as the signed sum over pairings, and signed adjacency matrices of graphs.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Matching

@[expose] public section

namespace GroupMatching

/-- The pairings of `{0, ..., 2k-1}` into pairs `u < v`, listed by increasing first element. -/
structure OrderedPairing (k : ℕ) where
  /-- Position `2i` and `2i+1` hold the `i`-th pair. -/
  perm : Equiv.Perm (Fin (2 * k))
  pair_lt : ∀ i : Fin k,
    perm ⟨2 * i.val, by omega⟩ < perm ⟨2 * i.val + 1, by omega⟩
  fst_mono : ∀ i j : Fin k, i < j →
    perm ⟨2 * i.val, by omega⟩ < perm ⟨2 * j.val, by omega⟩

noncomputable instance (k : ℕ) : Fintype (OrderedPairing k) :=
  Fintype.ofInjective (fun m : OrderedPairing k => m.perm) fun a b h => by
    cases a; cases b; cases h; rfl

/-- The Pfaffian `∑ sgn(pairing) ∏ M_{uv}` over all pairings. -/
noncomputable def pfaffian {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * k)) (Fin (2 * k)) R) : R :=
  ∑ m : OrderedPairing k,
    ((Equiv.Perm.sign m.perm : ℤ) : R) *
      ∏ i : Fin k, M (m.perm ⟨2 * i.val, by omega⟩) (m.perm ⟨2 * i.val + 1, by omega⟩)

open Classical in
/-- The signed adjacency matrix `K(G; w)`: entry `σ(u,v) w(e)` if the edge `e` joins `u < v`,
its negative if `v < u`, and `0` if no edge joins them. -/
noncomputable def signedMatrix {k : ℕ} {E : Type} {R : Type*} [Fintype E] [CommRing R]
    (G : OEGraph (Fin (2 * k)) E) (orient : E → ℤˣ) (w : E → R) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) R :=
  fun u v => ∑ e : E,
    if G.ends e = s(u, v) then
      (if u < v then 1 else -1) * (((orient e : ℤˣ) : ℤ) : R) * w e
    else 0

/-- `orient` is a Pfaffian (Kasteleyn) orientation of `G` with sign `ε`: every perfect matching
`M`, written as a pairing, has `sgn(pairing) ∏_{e ∈ M} orient(e) = ε`. -/
def IsPfaffianOrientationFor {k : ℕ} {E : Type} (G : OEGraph (Fin (2 * k)) E)
    (orient : E → ℤˣ) (ε : ℤˣ) : Prop :=
  ∀ M : Finset E, G.IsPerfectMatching M →
    ∀ m : OrderedPairing k,
      (∀ i : Fin k, ∃ e ∈ M, G.ends e =
        s(m.perm ⟨2 * i.val, by omega⟩, m.perm ⟨2 * i.val + 1, by omega⟩)) →
      (Equiv.Perm.sign m.perm : ℤ) *
        (∏ e ∈ M, ((orient e : ℤˣ) : ℤ)) = ((ε : ℤˣ) : ℤ)

end GroupMatching
