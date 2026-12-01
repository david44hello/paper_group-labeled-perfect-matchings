/-
The words of the hardness reductions, written as the paper writes them.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Words
public import GroupMatching.Defs.Algebra

@[expose] public section

namespace GroupMatching

variable {Γ : Type} [Group Γ]

/-- The letter `g^k`, where `k` is the value of the variable `j`. -/
def powLetter {ι : Type} {n : ι → ℕ} (j : ι) (g : Γ) : Letter ι n Γ :=
  .var j fun k => g ^ k.val

/-- The letter `g^(1 - k)` for a variable with the two values `k = 0, 1`. -/
def coPowLetter {ι : Type} {n : ι → ℕ} (j : ι) (g : Γ) : Letter ι n Γ :=
  .var j fun k => if k.val = 0 then g else 1

/-! ### Variables of the reductions -/

/-- Number of values of the variables: two for the first kind, `d` for the second kind. -/
abbrev twoThen (α β : Type) (d : ℕ) : α ⊕ β → ℕ
  | .inl _ => 2
  | .inr _ => d

/-! ### Reductions of Section 3.2 -/

/-- Section 3.2: `∏_j a^{u_j} u^{y_j} a^{-u_j}` with `u_j = x_{a_j} + x_{b_j} + x_{c_j} - 1`;
`y_j` takes `d` values. -/
def conjWord {n m : ℕ} (F : OneInThree n m) (d : ℕ) (a u : Γ) :
    List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) d) Γ) :=
  (List.finRange m).flatMap fun j =>
    [powLetter (.inl (F.clause j 0)) a, powLetter (.inl (F.clause j 1)) a,
     powLetter (.inl (F.clause j 2)) a, .const a⁻¹, powLetter (.inr j) u, .const a,
     powLetter (.inl (F.clause j 2)) a⁻¹, powLetter (.inl (F.clause j 1)) a⁻¹,
     powLetter (.inl (F.clause j 0)) a⁻¹]

/-- Section 3.2, `p = 2`, second case: `∏_j a^{u_j} u^{y_j} a^{-u_j}` with
`u_j = x_{a_j} + x_{b_j} - 2`, one factor per edge of `H`. -/
def edgeConjWord {n m : ℕ} (H : EdgeList n m) (a u : Γ) :
    List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) 2) Γ) :=
  (List.finRange m).flatMap fun j =>
    [powLetter (.inl (H j).1) a, powLetter (.inl (H j).2) a, .const (a⁻¹ ^ 2),
     powLetter (.inr j) u, .const (a ^ 2),
     powLetter (.inl (H j).2) a⁻¹, powLetter (.inl (H j).1) a⁻¹]

/-- Section 3.2, `p` odd, eigenvector case:
`∏_j [a^{x_{a_j}}, u^{y_j}] [a^{x_{b_j}}, u^{y_j}] [a^{x_{c_j}}, u^{y_j}] [a, u^{-y_j}]`. -/
def commutatorWord {n m : ℕ} (F : OneInThree n m) (p : ℕ) (a u : Γ) :
    List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) p) Γ) :=
  (List.finRange m).flatMap fun j =>
    ((List.finRange 3).flatMap fun s =>
      [powLetter (.inl (F.clause j s)) a, powLetter (.inr j) u,
       powLetter (.inl (F.clause j s)) a⁻¹, powLetter (.inr j) u⁻¹]) ++
    [.const a, powLetter (.inr j) u⁻¹, .const a⁻¹, powLetter (.inr j) u]

/-- The letter `g` on the matching number `target` of an edge gadget, `1` on the others. -/
def onMatching {ι : Type} {n : ι → ℕ} (j : ι) (target : ℕ) (g : Γ) : Letter ι n Γ :=
  .var j fun k => if k.val = target then g else 1

/-- Subcase II-B: for every edge `{u,v}` and every one of `copies` gadgets with `d` matchings,
`[a^{t_1}, b^{1-x_u}] [a^{t_2}, b^{exponent (1-x_v)}]`, where `t_1` is `1` on the first matching
and `t_2` is `1` on the matching number `second`. -/
def nilpotentWord {n m : ℕ} (H : EdgeList n m) (copies d second exponent : ℕ) (a b : Γ) :
    List (Letter (Fin n ⊕ (Fin m × Fin copies)) (twoThen (Fin n) (Fin m × Fin copies) d) Γ) :=
  (List.finRange m).flatMap fun j => (List.finRange copies).flatMap fun c =>
    [onMatching (.inr (j, c)) 0 a, coPowLetter (.inl (H j).1) b,
     onMatching (.inr (j, c)) 0 a⁻¹, coPowLetter (.inl (H j).1) b⁻¹,
     onMatching (.inr (j, c)) second a, coPowLetter (.inl (H j).2) (b ^ exponent),
     onMatching (.inr (j, c)) second a⁻¹, coPowLetter (.inl (H j).2) (b⁻¹ ^ exponent)]

/-! ### Reductions of Section 5 -/

/-- The four letters of `[g^{x}, h^{y}]` for variables `x`, `y`. -/
def commLetters {ι : Type} {n : ι → ℕ} (x y : ι) (g h : Γ) : List (Letter ι n Γ) :=
  [powLetter x g, powLetter y h, powLetter x g⁻¹, powLetter y h⁻¹]

/-- Proposition 5.3: the ten letters `[a^{x_v}, [a^{x_u}, v^{y_e}]]`. -/
def doubleCommutatorBlock {ι : Type} {n : ι → ℕ} (xu xv y : ι) (a v : Γ) : List (Letter ι n Γ) :=
  [powLetter xv a, powLetter xu a, powLetter y v, powLetter xu a⁻¹, powLetter y v⁻¹,
   powLetter xv a⁻¹, powLetter y v, powLetter xu a, powLetter y v⁻¹, powLetter xu a⁻¹]

/-- Proposition 5.3, `p = 2`: one block and one midpoint variable per edge. -/
def doubleCommutatorWord {n m : ℕ} (H : EdgeList n m) (a v : Γ) :
    List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) 2) Γ) :=
  (List.finRange m).flatMap fun j =>
    doubleCommutatorBlock (.inl (H j).1) (.inl (H j).2) (.inr j) a v

/-- Proposition 5.3, `p` odd, exact counting: `k` conjugate pairs of midpoints per edge. -/
def pairedWord {n m : ℕ} (H : EdgeList n m) (k : ℕ) (a v : Γ) :
    List (Letter (Fin n ⊕ (Fin m × Fin k × Bool))
      (twoThen (Fin n) (Fin m × Fin k × Bool) 2) Γ) :=
  (List.finRange m).flatMap fun j => (List.finRange k).flatMap fun c =>
    doubleCommutatorBlock (.inl (H j).1) (.inl (H j).2) (.inr (j, c, false)) a v ++
    doubleCommutatorBlock (.inl (H j).1) (.inl (H j).2) (.inr (j, c, true)) a v⁻¹

/-- Proposition 5.3, `p` odd, modulo 2: every block is followed by the midpoint letter
`u0^{-y}`, with `copies` midpoints per edge. -/
def parityWord {n m : ℕ} (H : EdgeList n m) (copies : ℕ) (a v u0 : Γ) :
    List (Letter (Fin n ⊕ (Fin m × Fin copies)) (twoThen (Fin n) (Fin m × Fin copies) 2) Γ) :=
  (List.finRange m).flatMap fun j => (List.finRange copies).flatMap fun c =>
    doubleCommutatorBlock (.inl (H j).1) (.inl (H j).2) (.inr (j, c)) a v ++
    [powLetter (.inr (j, c)) u0⁻¹]

/-- Theorem 1.3(a), nilpotent Case 1: `k` pairs `(y, y')` per edge,
`[a^y, b^{x_u}] [a^y, b^{-x_v}] [a^{-y'}, b^{x_u}] [a^{-y'}, b^{-x_v}]`. -/
def wallOneWord {n m : ℕ} (H : EdgeList n m) (k : ℕ) (a b : Γ) :
    List (Letter (Fin n ⊕ (Fin m × Fin k × Bool))
      (twoThen (Fin n) (Fin m × Fin k × Bool) 2) Γ) :=
  (List.finRange m).flatMap fun j => (List.finRange k).flatMap fun c =>
    commLetters (.inr (j, c, false)) (.inl (H j).1) a b ++
    commLetters (.inr (j, c, false)) (.inl (H j).2) a b⁻¹ ++
    commLetters (.inr (j, c, true)) (.inl (H j).1) a⁻¹ b ++
    commLetters (.inr (j, c, true)) (.inl (H j).2) a⁻¹ b⁻¹

/-- Theorem 1.3(a), nilpotent Case 2: for each edge a midpoint `y` and `4k` pendants `p`:
`[a^y, b^{x_u}] [a^y, b^{x_v}] ∏_{t < 4k} [a^y, b^{p_t}] c^{p_t}`. -/
def wallTwoWord {n m : ℕ} (H : EdgeList n m) (k : ℕ) (a b c : Γ) :
    List (Letter (Fin n ⊕ (Fin m × Option (Fin (4 * k))))
      (twoThen (Fin n) (Fin m × Option (Fin (4 * k))) 2) Γ) :=
  (List.finRange m).flatMap fun j =>
    commLetters (.inr (j, none)) (.inl (H j).1) a b ++
    commLetters (.inr (j, none)) (.inl (H j).2) a b ++
    (List.finRange (4 * k)).flatMap fun t =>
      commLetters (.inr (j, none)) (.inr (j, some t)) a b ++ [powLetter (.inr (j, some t)) c]

/-- Theorem 1.3(a), nilpotent Case 3: `[[a^{y}, b^{x_u}], c^{x_v}]`, written out in ten letters. -/
def wallThreeWord {n m : ℕ} (H : EdgeList n m) (a b c : Γ) :
    List (Letter (Fin n ⊕ Fin m) (twoThen (Fin n) (Fin m) 2) Γ) :=
  (List.finRange m).flatMap fun j =>
    commLetters (.inr j) (.inl (H j).1) a b ++ [powLetter (.inl (H j).2) c] ++
    commLetters (.inl (H j).1) (.inr j) b a ++ [powLetter (.inl (H j).2) c⁻¹]

/-- Theorem 1.3(c): `k` copies of `O_10` per edge. The four private edges of `M_1` carry
`a, a^{-1}, a, a^{-1}`, interleaved with `b^{x_u}, b^{-x_u}, b^{x_v}, b^{-x_v}`. -/
def o10Word {n m : ℕ} (H : EdgeList n m) (k : ℕ) (a b : Γ) :
    List (Letter (Fin n ⊕ (Fin m × Fin k)) (twoThen (Fin n) (Fin m × Fin k) 3) Γ) :=
  (List.finRange m).flatMap fun j => (List.finRange k).flatMap fun c =>
    [onMatching (.inr (j, c)) 1 a, powLetter (.inl (H j).1) b,
     onMatching (.inr (j, c)) 1 a⁻¹, powLetter (.inl (H j).1) b⁻¹,
     onMatching (.inr (j, c)) 1 a, powLetter (.inl (H j).2) b,
     onMatching (.inr (j, c)) 1 a⁻¹, powLetter (.inl (H j).2) b⁻¹]

/-! ### Counting by classes of values -/

/-- `N_r`: the number of assignments whose word value lies in `P` and has `ψ`-value `r`. -/
noncomputable def classCount {ι : Type} {n : ι → ℕ} [Fintype ι] [Finite Γ]
    (W : List (Letter ι n Γ)) (P : Subgroup Γ) {p : ℕ} (psi : P →* Multiplicative (ZMod p))
    (r : ZMod p) : ℕ := by
  classical
  haveI : Fintype P := Fintype.ofFinite P
  exact ∑ g : P, if (psi g).toAdd = r then wordCount W (g : Γ) else 0

/-- `ψ(a^k u a^{-k})`, for a normal subgroup `P` and `u ∈ P`. -/
def conjValue (P : Subgroup Γ) [P.Normal] {p : ℕ} (psi : P →* Multiplicative (ZMod p))
    (a : Γ) (u : P) (k : ℤ) : ZMod p :=
  (psi ⟨a ^ k * (u : Γ) * (a ^ k)⁻¹,
    (inferInstance : P.Normal).conj_mem (u : Γ) u.2 (a ^ k)⟩).toAdd

end GroupMatching
