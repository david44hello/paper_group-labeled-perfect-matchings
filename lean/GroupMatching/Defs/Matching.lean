/-
Edge-ordered graphs, perfect matchings, ordered products and weighted matching sums.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GroupMatching

/-- A simple graph on `V` whose edges are indexed by `E`. When `E` is linearly ordered, that
order is the global edge order `e_1 < e_2 < ... < e_m`. -/
structure OEGraph (V E : Type) where
  /-- The two end points of an edge. -/
  ends : E → Sym2 V
  /-- No two edges have the same end points. -/
  ends_injective : Function.Injective ends
  /-- No loops. -/
  ends_not_isDiag : ∀ e, ¬ (ends e).IsDiag

variable {V E E' : Type}

namespace OEGraph

/-- `M` is a perfect matching: every vertex lies on exactly one edge of `M`. -/
def IsPerfectMatching (G : OEGraph V E) (M : Finset E) : Prop :=
  ∀ v : V, ∃! e, e ∈ M ∧ v ∈ G.ends e

open Classical in
/-- The set of all perfect matchings. -/
noncomputable def perfectMatchings [Fintype E] (G : OEGraph V E) : Finset (Finset E) :=
  Finset.univ.filter G.IsPerfectMatching

/-- The same graph with its edges renamed (used to put an order on the edges). -/
def relabel (G : OEGraph V E) (σ : E ≃ E') : OEGraph V E' where
  ends e := G.ends (σ.symm e)
  ends_injective := G.ends_injective.comp σ.symm.injective
  ends_not_isDiag e := G.ends_not_isDiag (σ.symm e)

/-- Bipartite: the vertices can be coloured with two colours so that every edge joins both. -/
def IsBipartite (G : OEGraph V E) : Prop :=
  ∃ colour : V → Bool, ∀ (e : E) (u v : V), G.ends e = s(u, v) → colour u ≠ colour v

end OEGraph

/-- The ordered product `∏ w(e)` over `e ∈ M`, the factors taken in increasing order of `e`. -/
def ordProd {Γ : Type*} [Monoid Γ] [LinearOrder E] (w : E → Γ) (M : Finset E) : Γ :=
  ((M.sort (· ≤ ·)).map w).prod

open Classical in
/-- `#M_g(G)`: the number of perfect matchings of `G` whose ordered product equals `g`. -/
noncomputable def matchCount {Γ : Type*} [Monoid Γ] [Fintype E] [LinearOrder E]
    (G : OEGraph V E) (w : E → Γ) (g : Γ) : ℕ :=
  (G.perfectMatchings.filter fun M => ordProd w M = g).card

/-- The weighted matching sum (Hafnian) `Haf(G; w) = Σ_M ∏_{e ∈ M} w(e)`. -/
noncomputable def haf {R : Type*} [CommSemiring R] [Fintype E] (G : OEGraph V E)
    (w : E → R) : R :=
  ∑ M ∈ G.perfectMatchings, ∏ e ∈ M, w e

open Classical in
/-- The scalar weights of the prime-power algorithm. `forced` is the set of forced edges and
`value e` the value of the unary factor at `x_e = 1`. An edge that is not forced but meets a
forced edge gets weight `0`; every other edge `e` gets weight `value e`. -/
noncomputable def forcedWeight {R : Type*} [Zero R] (G : OEGraph V E) (forced : Finset E)
    (value : E → R) (e : E) : R :=
  if e ∉ forced ∧ ∃ f ∈ forced, ∃ v, v ∈ G.ends e ∧ v ∈ G.ends f then 0 else value e

/-- No two of the edges in `forced` share an end point. -/
def IsMatchingSet (G : OEGraph V E) (forced : Finset E) : Prop :=
  ∀ e ∈ forced, ∀ f ∈ forced, ∀ v, v ∈ G.ends e → v ∈ G.ends f → e = f

end GroupMatching
