/-
Circuits of NOT and AND gates and their translation into positive 1-in-3 clauses (Lemma 3.1).
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GroupMatching

/-- A gate that reads wires among the first `k`. -/
inductive Gate (k : ℕ) where
  | not (a : Fin k)
  | and (a b : Fin k)

/-- Is it an AND gate? -/
def Gate.isAnd {k : ℕ} : Gate k → Bool
  | .not _ => false
  | .and _ _ => true

/-- `n` input wires `0..n-1`, then `g` gates; gate `i` defines wire `n+i` from earlier wires. -/
structure Circuit (n g : ℕ) where
  /-- The gates. -/
  gate : (i : Fin g) → Gate (n + i.val)
  /-- The output wire. -/
  output : Fin (n + g)

namespace Circuit

variable {n g : ℕ} (C : Circuit n g)

/-- The value of wire `w` (`false` for a number that is no wire) on the input `x`. -/
def value (x : Fin n → Bool) (w : ℕ) : Bool :=
  if hw : w < n then x ⟨w, hw⟩
  else if hg : w - n < g then
    match C.gate ⟨w - n, hg⟩ with
    | .not a => !(value x a.val)
    | .and a b => value x a.val && value x b.val
  else false
termination_by w
decreasing_by
  all_goals
    refine lt_of_lt_of_le (Fin.isLt _) ?_
    show n + (w - n) ≤ w
    omega

/-- The number of inputs on which the output is true. -/
def satCount : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool => C.value x C.output.val = true).card

/-- Variables of the translation: `z_0, z_0', z_0'', z_1`; one per wire; one per negated wire;
`s_00, s_01, s_10` for every AND gate (`s_11` is the output wire of the gate). -/
abbrev Var := Fin 4 ⊕ Fin (n + g) ⊕ Fin (n + g) ⊕ ({i : Fin g // (C.gate i).isAnd} × Fin 3)

/-- The wire that gate `i` reads, as a wire of the whole circuit. -/
def wireOf (i : Fin g) (a : Fin (n + i.val)) : Fin (n + g) :=
  ⟨a.val, by have := a.isLt; have := i.isLt; omega⟩

/-- The clauses that translate gate `i`. -/
def gateClauses (i : Fin g) : List (C.Var × C.Var × C.Var) :=
  let wire : Fin (n + g) → C.Var := fun w => .inr (.inl w)
  let neg : Fin (n + g) → C.Var := fun w => .inr (.inr (.inl w))
  let out : Fin (n + g) := ⟨n + i.val, by have := i.isLt; omega⟩
  match h : C.gate i with
  | .not a => [(wire out, wire (wireOf i a), .inl 0)]
  | .and a b =>
      let s : Fin 3 → C.Var := fun t => .inr (.inr (.inr (⟨i, by rw [h]; rfl⟩, t)))
      [(wire (wireOf i a), s 0, s 1), (wire (wireOf i b), s 0, s 2),
       (neg (wireOf i a), s 2, wire out), (neg (wireOf i b), s 1, wire out)]

/-- All clauses of the translation. -/
def clauses : List (C.Var × C.Var × C.Var) :=
  let z : Fin 4 → C.Var := .inl
  [(z 0, z 1, z 3), (z 1, z 2, z 3), (z 2, z 0, z 3)] ++
  ((List.finRange (n + g)).map fun w => (.inr (.inl w), .inr (.inr (.inl w)), z 0)) ++
  ((List.finRange g).flatMap fun i => C.gateClauses i) ++
  [(.inr (.inl C.output), z 0, z 1)]

/-- The number of assignments that make exactly one variable of every clause true. -/
def clauseSatCount : ℕ :=
  (Finset.univ.filter fun v : C.Var → Bool =>
    ∀ c ∈ C.clauses, (v c.1).toNat + (v c.2.1).toNat + (v c.2.2).toNat = 1).card

end Circuit

end GroupMatching
