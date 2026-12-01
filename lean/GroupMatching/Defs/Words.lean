/-
Words in variables with finitely many values, gadgets, and the graph built from a word.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Matching

@[expose] public section

namespace GroupMatching

variable {ι : Type} {n : ι → ℕ} {Γ : Type}

/-- A letter of a word: a constant of `Γ`, or a function of the value of one variable.
The variable `j` takes the values `0, ..., n j - 1`. -/
inductive Letter (ι : Type) (n : ι → ℕ) (Γ : Type) where
  | const (g : Γ) : Letter ι n Γ
  | var (j : ι) (f : Fin (n j) → Γ) : Letter ι n Γ

namespace Letter

/-- The value of a letter under the assignment `y`. -/
def eval (y : ∀ j, Fin (n j)) : Letter ι n Γ → Γ
  | const g => g
  | var j f => f (y j)

/-- Is the letter a constant? -/
def IsConst : Letter ι n Γ → Prop
  | const _ => True
  | var _ _ => False

instance : DecidablePred (IsConst : Letter ι n Γ → Prop) := fun letter => by
  cases letter <;> unfold IsConst <;> infer_instance

/-- The constant of a constant letter (`1` for a variable letter). -/
def constValue [One Γ] : Letter ι n Γ → Γ
  | const g => g
  | var _ _ => 1

/-- The function of the letter, if it is a letter of the variable `j`. -/
def ofVar [DecidableEq ι] (j : ι) : Letter ι n Γ → Option (Fin (n j) → Γ)
  | const _ => none
  | var i f => if h : i = j then some (h ▸ f) else none

end Letter

/-- The value of the word `W`: the product of its letters from left to right. -/
def wordEval [Monoid Γ] (W : List (Letter ι n Γ)) (y : ∀ j, Fin (n j)) : Γ :=
  (W.map (Letter.eval y)).prod

open Classical in
/-- The number of assignments under which the word `W` has the value `g`. -/
noncomputable def wordCount [Monoid Γ] [Fintype ι] (W : List (Letter ι n Γ)) (g : Γ) : ℕ :=
  (Finset.univ.filter fun y : (∀ j, Fin (n j)) => wordEval W y = g).card

/-- The occurrences of the variable `j` in `W`, left to right: position and function. -/
def occurrences [DecidableEq ι] (W : List (Letter ι n Γ)) (j : ι) :
    List (ℕ × (Fin (n j) → Γ)) :=
  W.zipIdx.filterMap fun letterAndPos =>
    (letterAndPos.1.ofVar j).map fun f => (letterAndPos.2, f)

/-- A gadget for a variable with `count` values: a graph that has (in the intended use) `count`
perfect matchings, with `slot t k` the `t`-th edge that belongs to matching `k` alone. -/
structure Gadget (count : ℕ) where
  /-- Vertices. -/
  V : Type
  /-- Edges. -/
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  /-- The graph. -/
  graph : OEGraph V E
  /-- The `t`-th private edge of the matching number `k`, if there is one. -/
  slot : ℕ → Fin count → Option E

attribute [instance] Gadget.fintypeV Gadget.fintypeE Gadget.decEqE

/-- `matching` enumerates the perfect matchings of the gadget, and every slot edge lies in
exactly its own matching and serves one slot only. -/
structure Gadget.IsValid {count : ℕ} (gad : Gadget count)
    (matching : Fin count → Finset gad.E) : Prop where
  injective : Function.Injective matching
  complete : ∀ M : Finset gad.E, gad.graph.IsPerfectMatching M ↔ ∃ k, matching k = M
  slot_private : ∀ t k e, gad.slot t k = some e → ∀ k', e ∈ matching k' ↔ k' = k
  slot_unique : ∀ t t' k k' e, gad.slot t k = some e → gad.slot t' k' = some e → t = t' ∧ k = k'

namespace Compile

variable (G : ∀ j, Gadget (n j)) (W : List (Letter ι n Γ))

/-- The positions of the constant letters of `W`. -/
abbrev ConstPos := {i : Fin W.length // (W.get i).IsConst}

/-- Vertices of the built graph: one gadget per variable, two vertices per constant letter. -/
abbrev Vertex := (Σ j, (G j).V) ⊕ (ConstPos W × Fin 2)

/-- Edges of the built graph: the gadget edges, and one edge per constant letter. -/
abbrev Edge := (Σ j, (G j).E) ⊕ ConstPos W

/-- End points of the edges of the built graph. -/
def ends : Edge G W → Sym2 (Vertex G W)
  | .inl ⟨j, e⟩ => ((G j).graph.ends e).map fun v => .inl ⟨j, v⟩
  | .inr i => s(.inr (i, 0), .inr (i, 1))

variable [DecidableEq ι]

/-- For an edge of the gadget of `j`: the position in `W` and the label that the edge receives,
if it is the `t`-th private edge of matching `k` and `j` has a `t`-th occurrence. -/
def assigned (j : ι) (e : (G j).E) : Option (ℕ × Γ) :=
  (occurrences W j).zipIdx.findSome? fun occ =>
    (List.finRange (n j)).findSome? fun k =>
      if (G j).slot occ.2 k = some e then some (occ.1.1, occ.1.2 k) else none

/-- The label of an edge of the built graph (`1` for an edge that serves no letter). -/
def label [One Γ] : Edge G W → Γ
  | .inl ⟨j, e⟩ => (assigned G W j e).elim 1 Prod.snd
  | .inr i => (W.get i.1).constValue

/-- The position of an edge: the position of the letter it serves, else after all letters. -/
def position : Edge G W → ℕ
  | .inl ⟨j, e⟩ => (assigned G W j e).elim W.length Prod.fst
  | .inr i => i.1.val

variable [Fintype ι]

/-- The global edge order of the built graph: by position, ties broken by a fixed numbering. -/
@[reducible] noncomputable def edgeOrder : LinearOrder (Edge G W) :=
  LinearOrder.lift'
    (fun e => toLex (position G W e, Fintype.equivFin (Edge G W) e))
    (fun _ _ h => (Fintype.equivFin (Edge G W)).injective (congrArg (fun x => (ofLex x).2) h))

end Compile

/-- The graph built from the word `W` with the gadgets `G`. -/
def Compile.graph (G : ∀ j, Gadget (n j)) (W : List (Letter ι n Γ)) :
    OEGraph (Compile.Vertex G W) (Compile.Edge G W) where
  ends := Compile.ends G W
  ends_injective := by
    rintro (⟨j, e⟩ | i) (⟨j', e'⟩ | i') h
    · simp only [Compile.ends] at h
      have hmem : ∀ x ∈ ((G j).graph.ends e).map (fun v => (Sum.inl ⟨j, v⟩ : Compile.Vertex G W)),
          x ∈ ((G j').graph.ends e').map (fun v => (Sum.inl ⟨j', v⟩ : Compile.Vertex G W)) :=
        fun x hx => h ▸ hx
      have hj : j = j' := by
        obtain ⟨v, hv⟩ : ∃ v, v ∈ (G j).graph.ends e := ⟨_, Sym2.out_fst_mem _⟩
        have := hmem (.inl ⟨j, v⟩) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
        obtain ⟨v', _, hv'⟩ := Sym2.mem_map.mp this
        simp only [Sum.inl.injEq, Sigma.mk.injEq] at hv'
        exact hv'.1.symm
      subst hj
      have hinj : Function.Injective
          (fun v => (Sum.inl ⟨j, v⟩ : Compile.Vertex G W)) := by
        intro a b hab
        simpa using hab
      have := (G j).graph.ends_injective (Sym2.map.injective hinj h)
      subst this
      rfl
    · simp only [Compile.ends] at h
      have : (Sum.inr (i', (0 : Fin 2)) : Compile.Vertex G W) ∈
          ((G j).graph.ends e).map (fun v => (Sum.inl ⟨j, v⟩ : Compile.Vertex G W)) :=
        h ▸ Sym2.mem_mk_left _ _
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp this
      exact absurd hv (by simp)
    · simp only [Compile.ends] at h
      have : (Sum.inr (i, (0 : Fin 2)) : Compile.Vertex G W) ∈
          ((G j').graph.ends e').map (fun v => (Sum.inl ⟨j', v⟩ : Compile.Vertex G W)) :=
        h ▸ Sym2.mem_mk_left _ _
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp this
      exact absurd hv (by simp)
    · simp only [Compile.ends] at h
      have : (Sum.inr (i, (0 : Fin 2)) : Compile.Vertex G W) ∈
          s((Sum.inr (i', 0) : Compile.Vertex G W), Sum.inr (i', 1)) :=
        h ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp this with h0 | h1
      · simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h0
        rw [h0]
      · simp at h1
  ends_not_isDiag := by
    rintro (⟨j, e⟩ | i)
    · have hinj : Function.Injective
          (fun v => (Sum.inl ⟨j, v⟩ : Compile.Vertex G W)) := by
        intro a b hab
        simpa using hab
      simpa [Compile.ends, Sym2.isDiag_map hinj] using (G j).graph.ends_not_isDiag e
    · simp [Compile.ends]

end GroupMatching
