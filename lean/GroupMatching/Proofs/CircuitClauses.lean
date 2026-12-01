/-
Lemma 3.1, first half: the translation of a circuit into positive 1-in-3 clauses preserves the
number of solutions.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Circuit
public import Mathlib

@[expose] public section

namespace GroupMatching

namespace Circuit

variable {n g : ℕ} (C : Circuit n g)

/-- The output of one gate, given the values of the wires. -/
def gateValue {k : ℕ} (wires : ℕ → Bool) : Gate k → Bool
  | .not a => !(wires a.val)
  | .and a b => wires a.val && wires b.val

lemma value_input (x : Fin n → Bool) (i : Fin n) : C.value x i.val = x i := by
  rw [value, dite_eq_left i.isLt]

lemma value_gate (x : Fin n → Bool) (i : Fin g) :
    C.value x (n + i.val) = gateValue (C.value x) (C.gate i) := by
  have h1 : ¬n + i.val < n := by omega
  have h2 : n + i.val - n < g := by
    have := i.isLt
    omega
  have index : ∀ j : Fin g, j = i → gateValue (C.value x) (C.gate j)
      = gateValue (C.value x) (C.gate i) := fun j h => by rw [h]
  rw [← index ⟨n + i.val - n, h2⟩ (Fin.ext (by simp)), value, dite_eq_right h1, dite_eq_left h2]
  rcases C.gate ⟨n + i.val - n, h2⟩ with a | ⟨a, b⟩ <;> rfl

/-- The wire that gate `i` defines. -/
def outWire (i : Fin g) : Fin (n + g) := ⟨n + i.val, by have := i.isLt; omega⟩

lemma gateClauses_not (i : Fin g) (a : Fin (n + i.val)) (h : C.gate i = .not a) :
    C.gateClauses i = [(.inr (.inl (outWire i)), .inr (.inl (wireOf i a)), .inl 0)] := by
  unfold gateClauses
  split
  · rename_i a' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i a' b' h'
    rw [h] at h'
    cases h'

lemma isAnd_of_eq (i : Fin g) (a b : Fin (n + i.val)) (h : C.gate i = .and a b) :
    (C.gate i).isAnd = true := by
  rw [h]
  rfl

lemma gateClauses_and (i : Fin g) (a b : Fin (n + i.val)) (h : C.gate i = .and a b) :
    let s : Fin 3 → C.Var := fun t => .inr (.inr (.inr (⟨i, C.isAnd_of_eq i a b h⟩, t)))
    C.gateClauses i =
      [(.inr (.inl (wireOf i a)), s 0, s 1), (.inr (.inl (wireOf i b)), s 0, s 2),
        (.inr (.inr (.inl (wireOf i a))), s 2, .inr (.inl (outWire i))),
        (.inr (.inr (.inl (wireOf i b))), s 1, .inr (.inl (outWire i)))] := by
  intro s
  unfold gateClauses
  split
  · rename_i a' h'
    rw [h] at h'
    cases h'
  · rename_i a' b' h'
    rw [h] at h'
    cases h'
    rfl

lemma gate_cases (i : Fin g) :
    (∃ a, C.gate i = .not a) ∨ ∃ a b, C.gate i = .and a b := by
  rcases C.gate i with a | ⟨a, b⟩
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨a, b, rfl⟩

lemma mem_clauses (c : C.Var × C.Var × C.Var) :
    c ∈ C.clauses ↔
      c = (.inl 0, .inl 1, .inl 3) ∨ c = (.inl 1, .inl 2, .inl 3) ∨ c = (.inl 2, .inl 0, .inl 3) ∨
      (∃ w, c = (.inr (.inl w), .inr (.inr (.inl w)), .inl 0)) ∨
      (∃ i, c ∈ C.gateClauses i) ∨ c = (.inr (.inl C.output), .inl 0, .inl 1) := by
  unfold clauses
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap, eq_comm (b := c), or_assoc]

end Circuit

theorem lem_3_1_clauses_distinct_proved {n g : ℕ} (C : Circuit n g) :
    ∀ c ∈ C.clauses, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 := by
  intro c hc
  rcases (C.mem_clauses c).mp hc with rfl | rfl | rfl | ⟨w, rfl⟩ | ⟨i, hi⟩ | rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · rcases C.gate_cases i with ⟨a, h⟩ | ⟨a, b, h⟩
    · rw [C.gateClauses_not i a h, List.mem_singleton] at hi
      subst hi
      have ne : Circuit.outWire (n := n) i ≠ Circuit.wireOf i a := by
        intro e
        have := congrArg Fin.val e
        change n + i.val = a.val at this
        have := a.isLt
        omega
      refine ⟨?_, ?_, ?_⟩ <;> simp [ne]
    · rw [C.gateClauses_and i a b h] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> simp

namespace Circuit

variable {n g : ℕ} (C : Circuit n g)

/-- The auxiliary variable `t` of the AND gate `i`: it is true for the pair of inputs number `t`. -/
def auxValue (x : Fin n → Bool) (i : Fin g) (t : Fin 3) : Bool :=
  match C.gate i with
  | .not _ => false
  | .and a b =>
      ![!C.value x a.val && !C.value x b.val, !C.value x a.val && C.value x b.val,
        C.value x a.val && !C.value x b.val] t

/-- The assignment of all variables that an input determines. -/
def canonical (x : Fin n → Bool) : C.Var → Bool
  | .inl z => decide (z = 3)
  | .inr (.inl w) => C.value x w.val
  | .inr (.inr (.inl w)) => !C.value x w.val
  | .inr (.inr (.inr s)) => C.auxValue x s.1.1 s.2

/-- A clause is satisfied: exactly one of its variables is true. -/
def Sat (v : C.Var → Bool) (c : C.Var × C.Var × C.Var) : Prop :=
  (v c.1).toNat + (v c.2.1).toNat + (v c.2.2).toNat = 1

lemma canonical_sat (x : Fin n → Bool) (hx : C.value x C.output.val = true) :
    ∀ c ∈ C.clauses, C.Sat (C.canonical x) c := by
  intro c hc
  unfold Sat
  rcases (C.mem_clauses c).mp hc with rfl | rfl | rfl | ⟨w, rfl⟩ | ⟨i, hi⟩ | rfl
  · rfl
  · rfl
  · rfl
  · change (C.value x w.val).toNat + (!C.value x w.val).toNat + 0 = 1
    cases C.value x w.val <;> rfl
  · rcases C.gate_cases i with ⟨a, h⟩ | ⟨a, b, h⟩
    · rw [C.gateClauses_not i a h, List.mem_singleton] at hi
      subst hi
      change (C.value x (n + i.val)).toNat + (C.value x a.val).toNat + 0 = 1
      rw [C.value_gate, h]
      change (!C.value x a.val).toNat + (C.value x a.val).toNat + 0 = 1
      cases C.value x a.val <;> rfl
    · have out : C.value x (n + i.val) = (C.value x a.val && C.value x b.val) := by
        rw [C.value_gate, h]
        rfl
      have aux : ∀ t, C.auxValue x i t
          = ![!C.value x a.val && !C.value x b.val, !C.value x a.val && C.value x b.val,
              C.value x a.val && !C.value x b.val] t := by
        intro t
        unfold auxValue
        rw [h]
      rw [C.gateClauses_and i a b h] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · change (C.value x a.val).toNat + (C.auxValue x i 0).toNat + (C.auxValue x i 1).toNat = 1
        rw [aux, aux]
        cases C.value x a.val <;> cases C.value x b.val <;> rfl
      · change (C.value x b.val).toNat + (C.auxValue x i 0).toNat + (C.auxValue x i 2).toNat = 1
        rw [aux, aux]
        cases C.value x a.val <;> cases C.value x b.val <;> rfl
      · change (!C.value x a.val).toNat + (C.auxValue x i 2).toNat
          + (C.value x (n + i.val)).toNat = 1
        rw [aux, out]
        cases C.value x a.val <;> cases C.value x b.val <;> rfl
      · change (!C.value x b.val).toNat + (C.auxValue x i 1).toNat
          + (C.value x (n + i.val)).toNat = 1
        rw [aux, out]
        cases C.value x a.val <;> cases C.value x b.val <;> rfl
  · change (C.value x C.output.val).toNat + 0 + 0 = 1
    rw [hx]
    rfl

/-- A satisfying assignment is the one determined by its inputs, and its output is true. -/
lemma sat_canonical (v : C.Var → Bool) (hv : ∀ c ∈ C.clauses, C.Sat v c) :
    let x : Fin n → Bool := fun i => v (.inr (.inl ⟨i.val, by have := i.isLt; omega⟩))
    v = C.canonical x ∧ C.value x C.output.val = true := by
  intro x
  have use : ∀ c, c ∈ C.clauses → (v c.1).toNat + (v c.2.1).toNat + (v c.2.2).toNat = 1 := hv
  have z1 := use _ ((C.mem_clauses _).mpr (Or.inl rfl))
  have z2 := use _ ((C.mem_clauses _).mpr (Or.inr (Or.inl rfl)))
  have z3 := use _ ((C.mem_clauses _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have constants : ∀ a b c d : Bool, a.toNat + b.toNat + d.toNat = 1 →
      b.toNat + c.toNat + d.toNat = 1 → c.toNat + a.toNat + d.toNat = 1 →
      a = false ∧ b = false ∧ c = false ∧ d = true := by decide
  obtain ⟨c0, c1, c2, c3⟩ := constants _ _ _ _ z1 z2 z3
  have negation : ∀ w, v (.inr (.inr (.inl w))) = !v (.inr (.inl w)) := by
    intro w
    have h := use _ ((C.mem_clauses _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩)))))
    simp only [c0, Bool.toNat_false, add_zero] at h
    have two : ∀ a b : Bool, a.toNat + b.toNat = 1 → b = !a := by decide
    exact two _ _ h
  have inGate : ∀ (i : Fin g) (c), c ∈ C.gateClauses i → c ∈ C.clauses := fun i c h =>
    (C.mem_clauses _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h⟩)))))
  have andFacts : ∀ (i : Fin g) (a b : Fin (n + i.val)) (h : C.gate i = .and a b),
      v (.inr (.inl (outWire i)))
          = (v (.inr (.inl (wireOf i a))) && v (.inr (.inl (wireOf i b)))) ∧
        ∀ t, v (.inr (.inr (.inr (⟨i, C.isAnd_of_eq i a b h⟩, t))))
          = ![!v (.inr (.inl (wireOf i a))) && !v (.inr (.inl (wireOf i b))),
              !v (.inr (.inl (wireOf i a))) && v (.inr (.inl (wireOf i b))),
              v (.inr (.inl (wireOf i a))) && !v (.inr (.inl (wireOf i b)))] t := by
    intro i a b h
    have list := C.gateClauses_and i a b h
    have h1 := use _ (inGate i _ (by rw [list]; exact List.mem_cons_self))
    have h2 := use _ (inGate i _ (by rw [list]; exact List.mem_cons_of_mem _ List.mem_cons_self))
    have h3 := use _ (inGate i _ (by
      rw [list]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h4 := use _ (inGate i _ (by
      rw [list]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))
    rw [negation] at h3 h4
    have four : ∀ a b s0 s1 s2 o : Bool, a.toNat + s0.toNat + s1.toNat = 1 →
        b.toNat + s0.toNat + s2.toNat = 1 → (!a).toNat + s2.toNat + o.toNat = 1 →
        (!b).toNat + s1.toNat + o.toNat = 1 →
        o = (a && b) ∧ s0 = (!a && !b) ∧ s1 = (!a && b) ∧ s2 = (a && !b) := by
      intro a b s0 s1 s2 o
      cases a <;> cases b <;> cases s0 <;> cases s1 <;> cases s2 <;> cases o <;> simp
    obtain ⟨ho, e0, e1, e2⟩ := four _ _ _ _ _ _ h1 h2 h3 h4
    refine ⟨ho, fun t => ?_⟩
    fin_cases t
    · exact e0
    · exact e1
    · exact e2
  have wires : ∀ w (hw : w < n + g), v (.inr (.inl ⟨w, hw⟩)) = C.value x w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwn : w < n
      · exact (C.value_input x ⟨w, hwn⟩).symm
      obtain ⟨i, rfl⟩ : ∃ i : Fin g, w = n + i.val := ⟨⟨w - n, by omega⟩, by
        change w = n + (w - n)
        omega⟩
      have lower : ∀ a : Fin (n + i.val), v (.inr (.inl (wireOf i a))) = C.value x a.val :=
        fun a => ih a.val a.isLt _
      rw [C.value_gate]
      rcases C.gate_cases i with ⟨a, h⟩ | ⟨a, b, h⟩
      · rw [h]
        have h1 := use _ (inGate i _ (by
          rw [C.gateClauses_not i a h]
          exact List.mem_singleton_self _))
        simp only [c0, Bool.toNat_false, add_zero] at h1
        have two : ∀ o a : Bool, o.toNat + a.toNat = 1 → o = !a := by decide
        change v (.inr (.inl (outWire i))) = !C.value x a.val
        rw [← lower a]
        exact two _ _ h1
      · rw [h]
        change v (.inr (.inl (outWire i))) = (C.value x a.val && C.value x b.val)
        rw [← lower a, ← lower b]
        exact (andFacts i a b h).1
  constructor
  · funext s
    rcases s with z | w | w | ⟨⟨i, hi⟩, t⟩
    · change v (.inl z) = decide (z = 3)
      fin_cases z
      · exact c0
      · exact c1
      · exact c2
      · exact c3
    · exact wires w.val w.isLt
    · change v (.inr (.inr (.inl w))) = !C.value x w.val
      rw [negation, wires w.val w.isLt]
    · change v (.inr (.inr (.inr (⟨i, hi⟩, t)))) = C.auxValue x i t
      rcases C.gate_cases i with ⟨a, h⟩ | ⟨a, b, h⟩
      · rw [h] at hi
        exact absurd hi Bool.false_ne_true
      · have e := (andFacts i a b h).2 t
        have la : v (.inr (.inl (wireOf i a))) = C.value x a.val := wires _ _
        have lb : v (.inr (.inl (wireOf i b))) = C.value x b.val := wires _ _
        rw [la, lb] at e
        unfold auxValue
        rw [h]
        exact e
  · have h := use _ ((C.mem_clauses _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    simp only [c0, c1, Bool.toNat_false, add_zero] at h
    rw [← wires C.output.val C.output.isLt]
    have one : ∀ a : Bool, a.toNat = 1 → a = true := by decide
    exact one _ h

end Circuit

theorem lem_3_1_parsimonious_proved {n g : ℕ} (C : Circuit n g) :
    C.clauseSatCount = C.satCount := by
  unfold Circuit.clauseSatCount Circuit.satCount
  symm
  refine Finset.card_bij (fun x _ => C.canonical x) (fun x hx => ?_) (fun x _ y _ e => ?_)
    (fun v hv => ?_)
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, C.canonical_sat x (Finset.mem_filter.mp hx).2⟩
  · funext i
    have h := congrFun e (.inr (.inl ⟨i.val, by have := i.isLt; omega⟩))
    change C.value x i.val = C.value y i.val at h
    rwa [C.value_input, C.value_input] at h
  · obtain ⟨e, h⟩ := C.sat_canonical v (Finset.mem_filter.mp hv).2
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, e.symm⟩

end GroupMatching
