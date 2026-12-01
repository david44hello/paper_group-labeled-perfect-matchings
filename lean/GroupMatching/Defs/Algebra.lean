/-
Augmentation ideals, quadratic forms over F_2, Z_4-quadratic Gauss sums, disjoint even cycles.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Matching
public import GroupMatching.Defs.Groups

@[expose] public section

namespace GroupMatching

/-! ### Augmentation ideal -/

/-- The augmentation ideal of the group ring `R[P]`: the kernel of `∑ c_g g ↦ ∑ c_g`. -/
noncomputable def augIdeal (R P : Type*) [CommRing R] [Group P] : Ideal (MonoidAlgebra R P) :=
  RingHom.ker (MonoidAlgebra.lift R R P (1 : P →* R)).toRingHom

/-! ### Disjoint even cycles `C_{2 n_0} ⊔ ... ⊔ C_{2 n_{k-1}}` -/

namespace Cycles

variable {k : ℕ} (len : Fin k → ℕ)

/-- Vertices, and also edges: position `j` on cycle `i`, which has `2 * len i` vertices. -/
abbrev Index := Σ i : Fin k, Fin (2 * len i)

/-- Edge `(i, j)` joins the vertices `j` and `j + 1` (mod `2 * len i`) of cycle `i`.
The cycles have length at least 4. -/
def graph (hlen : ∀ i, 2 ≤ len i) : OEGraph (Index len) (Index len) where
  ends e := s(e, ⟨e.1, ⟨(e.2.val + 1) % (2 * len e.1),
    Nat.mod_lt _ (by have := hlen e.1; omega)⟩⟩)
  ends_injective := by
    intro e e' h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · obtain ⟨i, j⟩ := e
      obtain ⟨i', j'⟩ := e'
      simp only [Sigma.mk.injEq] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      simp only [heq_eq_eq, Fin.ext_iff] at h1 h2
      exfalso
      have hn := hlen i
      have hj' := j'.isLt
      rw [h1, Nat.mod_add_mod] at h2
      rcases lt_or_ge (j'.val + 2) (2 * len i) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h2
        omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h2
        omega
  ends_not_isDiag := by
    intro e h
    have h' := Sym2.mk_isDiag_iff.mp h
    obtain ⟨i, j⟩ := e
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff] at h'
    have hn := hlen i
    have hj := j.isLt
    rcases lt_or_ge (j.val + 1) (2 * len i) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h'
      omega
    · have hlast : j.val + 1 = 2 * len i := by omega
      rw [hlast, Nat.mod_self] at h'
      omega

/-- The matching chosen by the bits `y`: on cycle `i` the edges of parity `y i`. -/
def matching (y : Fin k → Bool) : Finset (Index len) :=
  Finset.univ.filter fun e => e.2.val % 2 = (if y e.1 then 1 else 0)

end Cycles

/-! ### Quadratic forms over `F_2` -/

/-- A polynomial of degree at most 2 in `k` variables over `F_2`. -/
structure Quad2 (k : ℕ) where
  /-- Constant term. -/
  const : ZMod 2
  /-- Linear part. -/
  lin : Fin k → ZMod 2
  /-- Coefficients of `y_i y_j`. -/
  quad : Fin k → Fin k → ZMod 2

namespace Quad2

variable {k : ℕ}

/-- The value at a vector of `F_2^k`. -/
def eval (q : Quad2 k) (y : Fin k → ZMod 2) : ZMod 2 :=
  q.const + ∑ i, q.lin i * y i + ∑ i, ∑ j, q.quad i j * y i * y j

/-- The associated alternating bilinear form `Q(u+v) + Q(u) + Q(v) + Q(0)`. -/
def polar (q : Quad2 k) (u v : Fin k → ZMod 2) : ZMod 2 :=
  q.eval (u + v) + q.eval u + q.eval v + q.eval 0

/-- `(e_j, f_j)`, `j < r`, is a symplectic basis of a complement of the radical `R`:
`B(e_i, f_j) = δ_ij`, `B(e_i, e_j) = B(f_i, f_j) = 0`, together with `R` they span the whole
space, and `k = dim R + 2r`. -/
def IsSymplecticComplement (q : Quad2 k) (R : Submodule (ZMod 2) (Fin k → ZMod 2)) (r : ℕ)
    (e f : Fin r → (Fin k → ZMod 2)) : Prop :=
  (∀ i j, q.polar (e i) (f j) = if i = j then 1 else 0) ∧
    (∀ i j, q.polar (e i) (e j) = 0) ∧ (∀ i j, q.polar (f i) (f j) = 0) ∧
    R ⊔ Submodule.span (ZMod 2) (Set.range e ∪ Set.range f) = ⊤ ∧
    k = Module.finrank (ZMod 2) R + 2 * r

/-- The sum `∑_y (-1)^{Q(y)}`. -/
def gaussSum (q : Quad2 k) : ℤ :=
  ∑ y : Fin k → ZMod 2, (-1) ^ (q.eval y).val

end Quad2

/-! ### Z_4-quadratic Gauss sums -/

/-- The exponent `∑_{u,v} M_{uv} y_u y_v + ∑_u a_u y_u`; for a symmetric `M` with zero diagonal
the first sum is the paper's `2 ∑_{u<v} M_{uv} y_u y_v`. -/
def z4Exponent {V : Type*} [Fintype V] (M : V → V → ZMod 2) (a : V → ZMod 4) (y : V → Bool) : ℕ :=
  (∑ u, ∑ v, (M u v).val * (y u).toNat * (y v).toNat) + ∑ u, (a u).val * (y u).toNat

/-- The Gaussian-integer sum `S(M, a)`. -/
noncomputable def z4Sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : V → V → ZMod 2) (a : V → ZMod 4) : ℂ :=
  ∑ y : V → Bool, Complex.I ^ z4Exponent M a y

/-! ### Counting satisfying assignments and independent sets -/

/-- A positive 1-in-3 formula with `n` variables and `m` clauses of three distinct variables. -/
structure OneInThree (n m : ℕ) where
  /-- The three variables of each clause. -/
  clause : Fin m → Fin 3 → Fin n
  /-- They are distinct. -/
  distinct : ∀ j, Function.Injective (clause j)

/-- The number of assignments with exactly one true variable in every clause. -/
def OneInThree.satCount {n m : ℕ} (F : OneInThree n m) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool =>
    ∀ j, (Finset.univ.filter fun s => x (F.clause j s)).card = 1).card

/-- A list of `m` edges on the vertices `0, ..., n-1`. -/
abbrev EdgeList (n m : ℕ) := Fin m → Fin n × Fin n

/-- The number of vertex sets that contain no edge of the list (independent sets). -/
def indepCount {n m : ℕ} (H : EdgeList n m) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool => ∀ j, ¬ (x (H j).1 = true ∧ x (H j).2 = true)).card

/-- The number of edges whose two ends have equal bits. -/
def monoCount {n m : ℕ} (H : EdgeList n m) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j => x (H j).1 = x (H j).2).card

/-- The number of edges whose two ends are both chosen. -/
def insideCount {n m : ℕ} (H : EdgeList n m) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j => x (H j).1 = true ∧ x (H j).2 = true).card

/-! ### Sections used by the non-nilpotent wall -/

/-- `Γ` has a subquotient with a nontrivial abelian subgroup `V` of exponent `p` and an element
`a` that normalises `V` and fixes no element of `V` but `1`. -/
def HasFixedPointFreeSection (Γ : Type) [Group Γ] (p : ℕ) : Prop :=
  ∃ (H : Subgroup Γ) (N : Subgroup H) (_ : N.Normal) (V : Subgroup (H ⧸ N)) (a : H ⧸ N),
    p.Prime ∧ V ≠ ⊥ ∧ (∀ v ∈ V, ∀ w ∈ V, v * w = w * v) ∧ (∀ v ∈ V, v ^ p = 1) ∧
    (∀ v ∈ V, a * v * a⁻¹ ∈ V) ∧ (∀ v ∈ V, a * v * a⁻¹ = v → v = 1)

/-- The odd order theorem, taken as a hypothesis where it is used. Source (refereed): W. Feit and
J. G. Thompson, Solvability of groups of odd order, Pacific J. Math. 13 (1963) 775-1029;
Chapter I, Section 1, page 775: "THEOREM. All finite groups of odd order are solvable." -/
def FeitThompson : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

end GroupMatching
