/-
Exact and Modular Counting Dichotomies for Group-Labeled Perfect Matchings
Self-contained Palomar registry Challenge (Mathlib-only imports; 10 headline theorems).
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

namespace GroupMatching

open scoped commutatorElement

/-! ## Definitions (byte-for-byte from `GroupMatching.Defs.{Groups,Matching,Algebra}`) -/

/-- `Γ` is abelian. -/
def IsAbelianGroup (Γ : Type*) [Group Γ] : Prop := ∀ a b : Γ, a * b = b * a

/-- The class `C_p`: `Γ` has a normal Sylow `p`-subgroup `P` with abelian quotient `Γ ⧸ P`
(that is, `P` contains the derived subgroup). -/
def InCp (Γ : Type*) [Group Γ] (p : ℕ) : Prop :=
  ∃ P : Sylow p Γ, (P : Subgroup Γ).Normal ∧ commutator Γ ≤ (P : Subgroup Γ)

/-- `Γ` lies in none of the classes `C_p`, `p` prime (Class III of the trichotomy). -/
def OutsideAllCp (Γ : Type*) [Group Γ] : Prop := ∀ p : ℕ, p.Prime → ¬ InCp Γ p

/-- The class `Q_4`: 2-groups of nilpotency class at most 2 and exponent at most 4. -/
def InQ4 (Γ : Type*) [Group Γ] : Prop :=
  IsPGroup 2 Γ ∧ commutator Γ ≤ Subgroup.center Γ ∧ ∀ x : Γ, x ^ 4 = 1

/-- A prime `p` is active in `Γ` if `Γ` contains a non-abelian subgroup that lies in `C_p`. -/
def IsActivePrime (Γ : Type*) [Group Γ] (p : ℕ) : Prop :=
  p.Prime ∧ ∃ H : Subgroup Γ, InCp H p ∧ ¬ IsAbelianGroup H

/-- A simple graph on `V` whose edges are indexed by `E`. When `E` is linearly ordered, that
order is the global edge order `e_1 < e_2 < ... < e_m`. -/
structure OEGraph (V E : Type) where
  /-- The two end points of an edge. -/
  ends : E → Sym2 V
  /-- No two edges have the same end points. -/
  ends_injective : Function.Injective ends
  /-- No loops. -/
  ends_not_isDiag : ∀ e, ¬ (ends e).IsDiag

namespace OEGraph

variable {V E : Type}

/-- `M` is a perfect matching: every vertex lies on exactly one edge of `M`. -/
def IsPerfectMatching (G : OEGraph V E) (M : Finset E) : Prop :=
  ∀ v : V, ∃! e, e ∈ M ∧ v ∈ G.ends e

open Classical in
/-- The set of all perfect matchings. -/
noncomputable def perfectMatchings [Fintype E] (G : OEGraph V E) : Finset (Finset E) :=
  Finset.univ.filter G.IsPerfectMatching

end OEGraph

/-- The ordered product `∏ w(e)` over `e ∈ M`, the factors taken in increasing order of `e`. -/
def ordProd {E : Type} {Γ : Type*} [Monoid Γ] [LinearOrder E] (w : E → Γ) (M : Finset E) : Γ :=
  ((M.sort (· ≤ ·)).map w).prod

open Classical in
/-- `#M_g(G)`: the number of perfect matchings of `G` whose ordered product equals `g`. -/
noncomputable def matchCount {V E : Type} {Γ : Type*} [Monoid Γ] [Fintype E] [LinearOrder E]
    (G : OEGraph V E) (w : E → Γ) (g : Γ) : ℕ :=
  (G.perfectMatchings.filter fun M => ordProd w M = g).card

/-- The weighted matching sum (Hafnian) `Haf(G; w) = Σ_M ∏_{e ∈ M} w(e)`. -/
noncomputable def haf {V E : Type} {R : Type*} [CommSemiring R] [Fintype E] (G : OEGraph V E)
    (w : E → R) : R :=
  ∑ M ∈ G.perfectMatchings, ∏ e ∈ M, w e

open Classical in
/-- The scalar weights of the prime-power algorithm. -/
noncomputable def forcedWeight {V E : Type} {R : Type*} [Zero R] (G : OEGraph V E)
    (forced : Finset E) (value : E → R) (e : E) : R :=
  if e ∉ forced ∧ ∃ f ∈ forced, ∃ v, v ∈ G.ends e ∧ v ∈ G.ends f then 0 else value e

/-- No two of the edges in `forced` share an end point. -/
def IsMatchingSet {V E : Type} (G : OEGraph V E) (forced : Finset E) : Prop :=
  ∀ e ∈ forced, ∀ f ∈ forced, ∀ v, v ∈ G.ends e → v ∈ G.ends f → e = f

/-- The augmentation ideal of the group ring `R[P]`: the kernel of `∑ c_g g ↦ ∑ c_g`. -/
noncomputable def augIdeal (R P : Type*) [CommRing R] [Group P] : Ideal (MonoidAlgebra R P) :=
  RingHom.ker (MonoidAlgebra.lift R R P (1 : P →* R)).toRingHom

namespace Cycles

variable {k : ℕ} (len : Fin k → ℕ)

/-- Vertices, and also edges: position `j` on cycle `i`, which has `2 * len i` vertices. -/
abbrev Index := Σ i : Fin k, Fin (2 * len i)

/-- The matching chosen by the bits `y`: on cycle `i` the edges of parity `y i`. -/
def matching (y : Fin k → Bool) : Finset (Index len) :=
  Finset.univ.filter fun e => e.2.val % 2 = (if y e.1 then 1 else 0)

end Cycles

/-- A polynomial of degree at most 2 in `k` variables over `F_2`. -/
structure Quad2 (k : ℕ) where
  /-- Constant term. -/
  const : ZMod 2
  /-- Linear part. -/
  lin : Fin k → ZMod 2
  /-- Coefficients of `y_i y_j`. -/
  quad : Fin k → Fin k → ZMod 2

namespace Quad2

/-- The value at a vector of `F_2^k`. -/
def eval {k : ℕ} (q : Quad2 k) (y : Fin k → ZMod 2) : ZMod 2 :=
  q.const + ∑ i, q.lin i * y i + ∑ i, ∑ j, q.quad i j * y i * y j

end Quad2

/-- The exponent `∑_{u,v} M_{uv} y_u y_v + ∑_u a_u y_u`. -/
def z4Exponent {V : Type*} [Fintype V] (M : V → V → ZMod 2) (a : V → ZMod 4) (y : V → Bool) : ℕ :=
  (∑ u, ∑ v, (M u v).val * (y u).toNat * (y v).toNat) + ∑ u, (a u).val * (y u).toNat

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

/-! ## Headline Theorems Compared by Palomar (`comparator.json`, 10 targets) -/

/-- Theorem 1.1: every finite group lies in exactly one of the classes (I) abelian,
(II) non-abelian in some `C_p`, (III) in no `C_p`. -/
theorem thm_1_1_three_classes (Γ : Type) [Group Γ] [Finite Γ] :
    let one := IsAbelianGroup Γ
    let two := ¬ IsAbelianGroup Γ ∧ ∃ p : ℕ, p.Prime ∧ InCp Γ p
    let three := OutsideAllCp Γ
    (one ∨ two ∨ three) ∧ ¬ (one ∧ two) ∧ ¬ (one ∧ three) ∧ ¬ (two ∧ three) := by
  sorry

/-- Lemma 3.3 (two active primes). -/
theorem lem_3_3 (Γ : Type) [Group Γ] [Finite Γ] (h : OutsideAllCp Γ) :
    ∃ p q : ℕ, p ≠ q ∧ IsActivePrime Γ p ∧ IsActivePrime Γ q := by
  sorry

open Classical in
/-- Lemma 2.1: indicator expansion of `w_ord(M) = g` over a finite local ring of char `p^e`. -/
theorem lem_2_1 (Γ : Type) [Group Γ] [Finite Γ] (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e)
    (hΓ : InCp Γ p) :
    ∃ (R : Type) (_ : CommRing R) (_ : Fintype R) (_ : IsLocalRing R) (s ν C : ℕ),
      CharP R (p ^ e) ∧ Fintype.card R = p ^ (e * s) ∧ 1 ≤ s ∧
      IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} ∧
      ν + 1 ≤ e * ordProj[p] (Nat.card Γ) ∧
      (∀ (P : Sylow p Γ) (n : ℕ), augIdeal (ZMod p) (P : Subgroup Γ) ^ (n + 1) = ⊥ →
        ν + 1 ≤ e * (n + 1)) ∧
      ∀ (E : Type) [Fintype E] [LinearOrder E] (w : E → Γ) (g : Γ),
        ∃ (T : Type) (_ : Fintype T) (c : T → R) (S : T → Finset E) (v : T → E → Bool → R),
          Fintype.card T ≤ C * (Fintype.card E + 1) ^ ν ∧ (∀ τ, (S τ).card ≤ ν) ∧
          (∀ τ r, v τ r false = if r ∈ S τ then 0 else 1) ∧ (∀ τ r, IsUnit (v τ r true)) ∧
          ∀ M : Finset E,
            (if ordProd w M = g then (1 : R) else 0) = ∑ τ, c τ * ∏ r, v τ r (decide (r ∈ M)) := by
  sorry

open Classical in
/-- Proof of Theorem 1.1(II)(a), the Hafnian counting formula in `R`. -/
theorem thm_1_1_IIa_formula {Γ V E R T : Type} [Monoid Γ] [Fintype E] [LinearOrder E]
    [Fintype T] [CommRing R] (G : OEGraph V E) (w : E → Γ) (g : Γ) (c : T → R)
    (S : T → Finset E) (v : T → E → Bool → R)
    (hv : ∀ τ r, v τ r false = if r ∈ S τ then 0 else 1)
    (hind : ∀ M : Finset E,
      (if ordProd w M = g then (1 : R) else 0) = ∑ τ, c τ * ∏ r, v τ r (decide (r ∈ M))) :
    (matchCount G w g : R) =
      ∑ τ, c τ * if IsMatchingSet G (S τ) then
        haf G (forcedWeight G (S τ) fun r => v τ r true) else 0 := by
  sorry

open Classical in
/-- Theorem 1.2(b), the mod-`p` quadratic-form formula on disjoint even cycles. -/
theorem thm_1_2_b_formula (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (P Q : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hcl : commutator Q ≤ Subgroup.center Q) (hz : Nat.card (Subgroup.center Q) = 2)
    (hcompl : Subgroup.IsComplement' P Q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (ν C : ℕ),
      ν + 1 ≤ Nat.card P ∧
      (∀ n : ℕ, augIdeal (ZMod p) P ^ (n + 1) = ⊥ → ν ≤ n) ∧
      ∀ (k : ℕ) (len : Fin k → ℕ) [LinearOrder (Cycles.Index len)] (w : Cycles.Index len → Γ)
        (g : Γ),
        ∃ (T : Type) (_ : Fintype T) (c : T → F) (pinned : T → Finset (Fin k × Bool))
          (q : T → Quad2 k),
          Fintype.card T ≤ C * (Fintype.card (Cycles.Index len) + 1) ^ ν ∧
          (∀ τ, (pinned τ).card ≤ ν) ∧
          ∀ y : Fin k → Bool,
            (if ordProd w (Cycles.matching len y) = g then (1 : F) else 0) =
              ∑ τ, c τ * (if ∀ ib ∈ pinned τ, y ib.1 = ib.2 then 1 else 0) *
                (-1) ^ ((q τ).eval fun i => if y i then 1 else 0).val := by
  sorry

open Classical in
/-- Theorem 1.3(a), the exact formula for `Q ∈ Q_4` on disjoint even cycles. -/
theorem thm_1_3_a_formula (Γ : Type) [Group Γ] [Finite Γ] (hΓ : InQ4 Γ) :
    ∃ D C : ℕ, 0 < D ∧
      ∀ (k : ℕ) (len : Fin k → ℕ) [LinearOrder (Cycles.Index len)] (w : Cycles.Index len → Γ)
        (g : Γ),
        ∃ (T : Type) (_ : Fintype T) (c : T → GaussianInt) (M : T → Fin k → Fin k → ZMod 2)
          (a : T → Fin k → ZMod 4),
          Fintype.card T ≤ C ∧ (∀ τ i j, M τ i j = M τ j i) ∧ (∀ τ i, M τ i i = 0) ∧
          ∀ y : Fin k → Bool,
            (D : ℂ) * (if ordProd w (Cycles.matching len y) = g then 1 else 0) =
              ∑ τ, (GaussianInt.toComplex (c τ)) * Complex.I ^ z4Exponent (M τ) (a τ) y := by
  sorry

/-- Theorem 1.3(a), exhaustiveness of the three nilpotent walls outside `Ab ∪ Q_4`. -/
theorem thm_1_3_walls_exhaustive (Γ : Type) [Group Γ] [Finite Γ] (hnil : Group.IsNilpotent Γ)
    (hna : ¬ IsAbelianGroup Γ) (hq : ¬ InQ4 Γ) :
    (∃ (p : ℕ) (a b : Γ), p.Prime ∧ Odd p ∧ ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = p) ∨
    (∃ a b c : Γ, ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = 2 ∧
      (orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c))) ∨
    (∃ a b c : Γ, ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅⁅a, b⁆, c⁆ = 2) := by
  sorry

/-- Proof of Proposition 5.3(a): a finite non-nilpotent group has a fixed-point-free section. -/
theorem prop_5_3_section (Γ : Type) [Group Γ] [Finite Γ] (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ p : ℕ, p.Prime ∧ HasFixedPointFreeSection Γ p := by
  sorry

/-- Proof of Proposition 5.3(b): a finite non-solvable group has a fixed-point-free section for
an odd prime. -/
theorem prop_5_3_odd_section (Γ : Type) [Group Γ] [Finite Γ] (h : ¬ Group.IsSolvable Γ) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ HasFixedPointFreeSection Γ p := by
  sorry

/-- Proof of Proposition 5.3(b): given the odd order theorem, a finite non-solvable group also
has a fixed-point-free section for the prime 2. -/
theorem prop_5_3_even_section (hFT : FeitThompson) (Γ : Type) [Group Γ] [Finite Γ]
    (h : ¬ Group.IsSolvable Γ) : HasFixedPointFreeSection Γ 2 := by
  sorry

end GroupMatching
