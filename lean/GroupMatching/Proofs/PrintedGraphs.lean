/-
Theorem 1.3(c) and Subcase II-B on the graphs of Lemma 3.2.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.Lemma32
public import GroupMatching.Proofs.BuiltGraph
public import GroupMatching.Defs.Reductions
public import Mathlib

@[expose] public section

namespace GroupMatching

/-! ### The occurrences of a copy variable -/

/-- The functions of the occurrences of a variable are those of its letters, in order. -/
lemma occurrences_map_snd {ι : Type} [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    (W : List (Letter ι n Γ)) (j : ι) :
    (occurrences W j).map Prod.snd = W.filterMap (Letter.ofVar j) := by
  unfold occurrences
  rw [List.map_filterMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 W, List.filterMap_map]
  refine List.filterMap_congr fun pair _ => ?_
  simp [Option.map_map, Function.comp_def]

lemma flatMap_ite_single {α β : Type*} [DecidableEq α] (L : List α) (nodup : L.Nodup) (x : α)
    (mem : x ∈ L) (s : List β) : (L.flatMap fun y => if y = x then s else []) = s := by
  induction L with
  | nil => simp at mem
  | cons head tail ih =>
    rw [List.nodup_cons] at nodup
    rw [List.flatMap_cons]
    by_cases h : head = x
    · have rest : (tail.flatMap fun y => if y = x then s else []) = [] := by
        refine List.flatMap_eq_nil_iff.mpr fun y hy => ite_eq_right ?_
        intro same
        exact nodup.1 (h ▸ same ▸ hy)
      rw [ite_eq_left h, rest, List.append_nil]
    · rw [ite_eq_right h, List.nil_append]
      exact ih nodup.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm h))

/-- In a word made of one block per edge and copy, only the block `(j, c)` mentions the copy
variable `(j, c)`. -/
lemma filterMap_two_blocks {n m k d : ℕ} {Γ : Type}
    (block : Fin m → Fin k →
      List (Letter (Fin n ⊕ (Fin m × Fin k)) (twoThen (Fin n) (Fin m × Fin k) d) Γ))
    (j : Fin m) (c : Fin k) (s : List (Fin d → Γ))
    (here : (block j c).filterMap (Letter.ofVar (.inr (j, c))) = s)
    (elsewhere : ∀ j' c', ¬(j' = j ∧ c' = c) →
      (block j' c').filterMap (Letter.ofVar (.inr (j, c))) = []) :
    ((List.finRange m).flatMap fun j' => (List.finRange k).flatMap fun c' =>
      block j' c').filterMap (Letter.ofVar (.inr (j, c))) = s := by
  have each : ∀ j', ((List.finRange k).flatMap fun c' => block j' c').filterMap
      (Letter.ofVar (.inr (j, c))) = if j' = j then s else [] := by
    intro j'
    rw [List.filterMap_flatMap]
    by_cases h : j' = j
    · rw [ite_eq_left h, h]
      have single : (fun c' => (block j c').filterMap (Letter.ofVar (.inr (j, c))))
          = fun c' => if c' = c then s else [] := by
        funext c'
        by_cases hc : c' = c
        · rw [ite_eq_left hc, hc]
          exact here
        · rw [ite_eq_right hc]
          exact elsewhere _ _ fun both => hc both.2
      rw [single]
      exact flatMap_ite_single _ (List.nodup_finRange k) c (List.mem_finRange c) s
    · rw [ite_eq_right h]
      exact List.flatMap_eq_nil_iff.mpr fun c' _ => elsewhere _ _ fun both => h both.1
  rw [List.filterMap_flatMap]
  simp only [each]
  exact flatMap_ite_single _ (List.nodup_finRange m) j (List.mem_finRange j) s

/-- The theta gadget with enough layers has a slot for every occurrence. -/
lemma theta_slot_ne_none {ι : Type} [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    (W : List (Letter ι n Γ)) (x : ι) (p t : ℕ) (occ : ℕ × (Fin (n x) → Γ))
    (h : (occurrences W x)[t]? = some occ) (k : Fin p) :
    (thetaGadget p (max 1 (occurrences W x).length) (le_max_left _ _)).slot t k ≠ none := by
  obtain ⟨ht, -⟩ := List.getElem?_eq_some_iff.mp h
  have hlt : 2 * t < 2 * max 1 (occurrences W x).length + 1 := by
    have := le_max_right 1 (occurrences W x).length
    omega
  change (if h : 2 * t < 2 * max 1 (occurrences W x).length + 1 then
    some ((k, ⟨2 * t, h⟩) : Theta.Edge p _) else none) ≠ none
  rw [dite_eq_left hlt]
  exact Option.some_ne_none _

/-! ### Degrees in the built graph -/

lemma built_degree_le {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    (G : ∀ j, Gadget (n j)) (W : List (Letter ι n Γ)) (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ j (u : (G j).V), {e : (G j).E | u ∈ (G j).graph.ends e}.ncard ≤ d)
    (v : Compile.Vertex G W) :
    {e : Compile.Edge G W | v ∈ (Compile.graph G W).ends e}.ncard ≤ d := by
  rcases v with ⟨j, u⟩ | ⟨c, side⟩
  · have image : {e : Compile.Edge G W |
          (Sum.inl ⟨j, u⟩ : Compile.Vertex G W) ∈ (Compile.graph G W).ends e}
        ⊆ (fun e => (Sum.inl ⟨j, e⟩ : Compile.Edge G W)) ''
          {e : (G j).E | u ∈ (G j).graph.ends e} := by
      rintro (⟨j', e⟩ | c) mem
      · change (Sum.inl ⟨j, u⟩ : Compile.Vertex G W)
          ∈ ((G j').graph.ends e).map (fun w => (Sum.inl ⟨j', w⟩ : Compile.Vertex G W)) at mem
        obtain ⟨w, hw, same⟩ := Sym2.mem_map.mp mem
        have h1 : j' = j := congrArg Sigma.fst (Sum.inl.inj same)
        subst h1
        have h2 : w = u := eq_of_heq (Sigma.mk.inj (Sum.inl.inj same)).2
        exact ⟨e, h2 ▸ hw, rfl⟩
      · exact absurd mem (Compile.inl_vertex_not_mem_const u c)
    refine (Set.ncard_le_ncard image (Set.toFinite _)).trans ?_
    exact (Set.ncard_image_le (Set.toFinite _)).trans (h j u)
  · have only : {e : Compile.Edge G W |
          (Sum.inr (c, side) : Compile.Vertex G W) ∈ (Compile.graph G W).ends e}
        = {Sum.inr c} := by
      ext e
      exact Compile.inr_vertex_mem_ends c side e
    rw [only, Set.ncard_singleton]
    exact hd

lemma o10_degree_le (u : Fin 10) : {e : Fin 11 | u ∈ O10.ends e}.ncard ≤ 3 := by
  have table : ∀ u : Fin 10,
      (Finset.univ.filter fun e : Fin 11 => u ∈ O10.ends e).card ≤ 3 := by decide +kernel
  have same : {e : Fin 11 | u ∈ O10.ends e}
      = ↑(Finset.univ.filter fun e : Fin 11 => u ∈ O10.ends e) := by
    ext e
    simp
  rw [same, Set.ncard_coe_finset]
  exact table u

/-! ### The two rows -/

theorem thm_1_3_c_graph_proved {Γ : Type} [Group Γ] (a b : Γ) {n m : ℕ} (H : EdgeList n m) (k : ℕ)
    (g : Γ) :
    let W := o10Word H k a b
    let G : ∀ j, Gadget (twoThen (Fin n) (Fin m × Fin k) 3 j) := fun
      | .inl v => thetaGadget 2 (max 1 (occurrences W (.inl v)).length) (le_max_left _ _)
      | .inr _ => o10Gadget
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g ∧
      (Compile.graph G W).IsBipartite ∧
      ∀ v : Compile.Vertex G W,
        {e : Compile.Edge G W | v ∈ (Compile.graph G W).ends e}.ncard ≤ 3 := by
  intro W G
  have letters : ∀ (j : Fin m) (c : Fin k), W.filterMap (Letter.ofVar (.inr (j, c))) =
      [fun v : Fin 3 => if v.val = 1 then a else 1, fun v : Fin 3 => if v.val = 1 then a⁻¹ else 1,
        fun v : Fin 3 => if v.val = 1 then a else 1,
        fun v : Fin 3 => if v.val = 1 then a⁻¹ else 1] := by
    intro j c
    change (o10Word H k a b).filterMap _ = _
    unfold o10Word
    refine filterMap_two_blocks _ j c _ ?_ fun j' c' ne => ?_
    · simp [onMatching, powLetter, Letter.ofVar]
    · simp [onMatching, powLetter, Letter.ofVar, ne]
  have slots : ∀ x t (occ : ℕ × (Fin (twoThen (Fin n) (Fin m × Fin k) 3 x) → Γ)),
      (occurrences W x)[t]? = some occ → ∀ v, occ.2 v ≠ 1 → (G x).slot t v ≠ none := by
    rintro (u | ⟨j, c⟩) t occ h v nontrivial
    · exact theta_slot_ne_none W (.inl u) 2 t occ h v
    · have funs : (W.filterMap (Letter.ofVar (.inr (j, c))))[t]? = some occ.2 := by
        rw [← occurrences_map_snd, List.getElem?_map, h]
        rfl
      rw [letters] at funs
      have supported : ∀ z : Γ, occ.2 = (fun v : Fin 3 => if v.val = 1 then z else 1) →
          v = 1 := by
        intro z shape
        rw [shape] at nontrivial
        by_contra ne
        exact nontrivial (ite_eq_right fun same => ne (Fin.ext same))
      have key : v = 1 ∧ t < 4 := by
        match t, funs with
        | 0, funs => exact ⟨supported a (Option.some.inj funs).symm, by omega⟩
        | 1, funs => exact ⟨supported a⁻¹ (Option.some.inj funs).symm, by omega⟩
        | 2, funs => exact ⟨supported a (Option.some.inj funs).symm, by omega⟩
        | 3, funs => exact ⟨supported a⁻¹ (Option.some.inj funs).symm, by omega⟩
        | _ + 4, funs => simp at funs
      obtain ⟨rfl, small⟩ := key
      change (if (1 : Fin 3) = 1 then O10.privateEdges[t]? else none) ≠ none
      rw [ite_eq_left rfl, Ne, List.getElem?_eq_none_iff, not_le]
      exact small
  let matching : ∀ x, Fin (twoThen (Fin n) (Fin m × Fin k) 3 x) → Finset (G x).E := fun
    | .inl _ => fun v => Theta.matching v
    | .inr _ => O10.matching
  have valid : ∀ x, (G x).IsValid (matching x) := fun
    | .inl _ => lem_3_2_b_proved _ _ _
    | .inr _ => thm_1_3_c_o10_proved
  refine ⟨lem_3_2_c_proved G matching valid W slots g, ?_, ?_⟩
  · refine lem_3_2_c_bipartite_proved G W fun
      | .inl _ => lem_3_2_b_bipartite_proved _ _ _
      | .inr _ => thm_1_3_c_o10_bipartite_proved
  · refine built_degree_le G W 3 (by omega) fun
      | .inl _ => fun u => (theta_two_degree _ _ u).le.trans (by omega)
      | .inr _ => fun u => o10_degree_le u

theorem subcase_II_B_odd_graph_proved {Γ : Type} [Group Γ] (a b : Γ) {n m : ℕ} (H : EdgeList n m)
    (copies ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g : Γ) :
    let W := nilpotentWord H copies ℓ (ℓ - 1) 1 a b
    let G : ∀ j, Gadget (twoThen (Fin n) (Fin m × Fin copies) ℓ j) := fun
      | .inl v => thetaGadget 2 (max 1 (occurrences W (.inl v)).length) (le_max_left _ _)
      | .inr _ => fanGadget ℓ (by omega)
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g ∧
      (Compile.graph G W).IsBipartite := by
  intro W G
  have letters : ∀ (j : Fin m) (c : Fin copies), W.filterMap (Letter.ofVar (.inr (j, c))) =
      [fun v : Fin ℓ => if v.val = 0 then a else 1, fun v : Fin ℓ => if v.val = 0 then a⁻¹ else 1,
        fun v : Fin ℓ => if v.val = ℓ - 1 then a else 1,
        fun v : Fin ℓ => if v.val = ℓ - 1 then a⁻¹ else 1] := by
    intro j c
    change (nilpotentWord H copies ℓ (ℓ - 1) 1 a b).filterMap _ = _
    unfold nilpotentWord
    refine filterMap_two_blocks _ j c _ ?_ fun j' c' ne => ?_
    · simp [onMatching, coPowLetter, Letter.ofVar]
    · simp [onMatching, coPowLetter, Letter.ofVar, ne]
  have slots : ∀ x t (occ : ℕ × (Fin (twoThen (Fin n) (Fin m × Fin copies) ℓ x) → Γ)),
      (occurrences W x)[t]? = some occ → ∀ v, occ.2 v ≠ 1 → (G x).slot t v ≠ none := by
    rintro (u | ⟨j, c⟩) t occ h v nontrivial
    · exact theta_slot_ne_none W (.inl u) 2 t occ h v
    · have funs : (W.filterMap (Letter.ofVar (.inr (j, c))))[t]? = some occ.2 := by
        rw [← occurrences_map_snd, List.getElem?_map, h]
        rfl
      rw [letters] at funs
      have supported : ∀ (target : ℕ) (z : Γ),
          occ.2 = (fun v : Fin ℓ => if v.val = target then z else 1) → v.val = target := by
        intro target z shape
        rw [shape] at nontrivial
        by_contra ne
        exact nontrivial (ite_eq_right ne)
      change (if v.val = 0 then [Fan.Edge.path false 0, Fan.Edge.path false 2][t]?
        else if v.val = ℓ - 1 then
          (if t = 2 then some (Fan.Edge.path true 0)
            else if t = 3 then some (Fan.Edge.path true 2) else none)
        else none) ≠ none
      have last : ℓ - 1 ≠ 0 := by omega
      match t, funs with
      | 0, funs =>
        rw [ite_eq_left (supported 0 a (Option.some.inj funs).symm)]
        exact Option.some_ne_none _
      | 1, funs =>
        rw [ite_eq_left (supported 0 a⁻¹ (Option.some.inj funs).symm)]
        exact Option.some_ne_none _
      | 2, funs =>
        have at_last := supported (ℓ - 1) a (Option.some.inj funs).symm
        rw [ite_eq_right (at_last ▸ last), ite_eq_left at_last, ite_eq_left rfl]
        exact Option.some_ne_none _
      | 3, funs =>
        have at_last := supported (ℓ - 1) a⁻¹ (Option.some.inj funs).symm
        rw [ite_eq_right (at_last ▸ last), ite_eq_left at_last,
          ite_eq_right (by omega : (3 : ℕ) ≠ 2), ite_eq_left rfl]
        exact Option.some_ne_none _
      | _ + 4, funs => simp at funs
  let matching : ∀ x, Fin (twoThen (Fin n) (Fin m × Fin copies) ℓ x) → Finset (G x).E := fun
    | .inl _ => fun v => Theta.matching v
    | .inr _ => fun v => Fan.matching v
  have valid : ∀ x, (G x).IsValid (matching x) := fun
    | .inl _ => lem_3_2_b_proved _ _ _
    | .inr _ => lem_3_2_a_proved ℓ hℓ
  refine ⟨lem_3_2_c_proved G matching valid W slots g, ?_⟩
  refine lem_3_2_c_bipartite_proved G W fun
    | .inl _ => lem_3_2_b_bipartite_proved _ _ _
    | .inr _ => lem_3_2_a_bipartite_proved ℓ (by omega)

end GroupMatching
