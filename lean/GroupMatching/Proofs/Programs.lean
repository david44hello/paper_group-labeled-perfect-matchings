/-
Programs over a monoid and labelled disjoint even cycles have the same counts.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Words
public import GroupMatching.Defs.Gadgets
public import GroupMatching.Defs.Algebra
public import GroupMatching.Proofs.Lemma32
public import GroupMatching.Proofs.BuiltGraph
public import GroupMatching.Proofs.CycleMatchings

@[expose] public section

namespace GroupMatching

namespace Programs

variable {E : Type} [Fintype E] [LinearOrder E] {k : ℕ} {Γ : Type} [Monoid Γ]
  (w : E → Γ) (var : E → Fin k) (par : E → ℕ)

/-- The instruction of the edge `e`: read the bit `var e`, give the label of `e` if the bit
equals the parity `par e`, else `1`. -/
def letter (e : E) : Letter (Fin k) (fun _ => 2) Γ :=
  .var (var e) fun value => if par e = value.val then w e else 1

/-- One instruction for each edge, in the order of the edges. -/
def program : List (Letter (Fin k) (fun _ => 2) Γ) :=
  (Finset.univ.sort (· ≤ ·)).map (letter w var par)

/-- The bit `true` is the value `1`. -/
def bits : (Fin k → Fin 2) ≃ (Fin k → Bool) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv

theorem program_not_const : ∀ l ∈ program w var par, ¬ l.IsConst := by
  intro l hl
  change l ∈ (Finset.univ.sort (· ≤ ·)).map (letter w var par) at hl
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hl
  exact fun h => h

theorem sort_filter (P : E → Prop) [DecidablePred P] :
    (Finset.univ.filter P).sort (· ≤ ·) =
      (Finset.univ.sort (· ≤ ·)).filter (fun e => decide (P e)) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
    ((Finset.sort_nodup _ _).filter _)).mpr fun e => ?_
  simp

omit [Fintype E] [LinearOrder E] in
theorem prod_filter (l : List E) (P : E → Prop) [DecidablePred P] :
    ((l.filter fun e => decide (P e)).map w).prod =
      (l.map fun e => if P e then w e else 1).prod := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    by_cases h : P head <;> simp [h, ih]

theorem bit_iff (y : Fin k → Fin 2) (j : Fin k) (parity : ℕ) :
    (parity = (if bits y j then 1 else 0)) ↔ parity = (y j).val := by
  have two : ∀ value : Fin 2, (if finTwoEquiv value then 1 else 0) = value.val := by decide
  have same : bits y j = finTwoEquiv (y j) := rfl
  rw [same, two]

theorem ordProd_chosen (y : Fin k → Fin 2) :
    ordProd w (Finset.univ.filter fun e => par e = if bits y (var e) then 1 else 0) =
      wordEval (program w var par) y := by
  unfold ordProd wordEval program
  rw [sort_filter, prod_filter w, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp, letter, Letter.eval]
  exact if_congr (bit_iff y (var e) (par e)) rfl rfl

end Programs

open Programs in
/-- A labelled, ordered disjoint union of even cycles has the counts of its program. -/
theorem cycles_matchCount_eq_program {k : ℕ} (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i)
    {Γ : Type} [Monoid Γ] [LinearOrder (Cycles.Index len)] (w : Cycles.Index len → Γ) (g : Γ) :
    matchCount (Cycles.graph len hlen) w g =
      wordCount (program w (fun e => e.1) (fun e => e.2.val % 2)) g := by
  classical
  have facts := sec_1_cycle_matchings_proved len hlen
  have value : ∀ y : Fin k → Fin 2, ordProd w (Cycles.matching len (bits y)) =
      wordEval (program w (fun e => e.1) (fun e => e.2.val % 2)) y := fun y => by
    rw [← ordProd_chosen]
    unfold Cycles.matching
    congr
  unfold matchCount wordCount
  symm
  refine Finset.card_bij (fun y _ => Cycles.matching len (bits y)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [OEGraph.perfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(facts.2 _).mpr ⟨_, rfl⟩, by rw [value]; exact hy⟩
  · intro y _ y' _ h
    exact bits.injective (facts.1 h)
  · intro M hM
    simp only [OEGraph.perfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨b, rfl⟩ := (facts.2 M).mp hM.1
    refine ⟨bits.symm b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← value]
    simpa using hM.2

theorem sec_1_programs_proved {Γ : Type} [Monoid Γ] :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : List (Letter ι (fun _ => 2) Γ)),
        (∀ letter ∈ W, ¬ letter.IsConst) →
        let G : ∀ _ : ι, Gadget 2 := fun j =>
          thetaGadget 2 (max 1 (occurrences W j).length) (le_max_left _ _)
        letI := Compile.edgeOrder G W
        (∀ v : Compile.Vertex G W,
            {e : Compile.Edge G W | v ∈ (Compile.graph G W).ends e}.ncard = 2) ∧
          (Compile.graph G W).IsBipartite ∧
          ∀ g : Γ, matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g) ∧
      ∀ (k : ℕ) (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) [LinearOrder (Cycles.Index len)]
        (w : Cycles.Index len → Γ),
        ∃ W : List (Letter (Fin k) (fun _ => 2) Γ), (∀ letter ∈ W, ¬ letter.IsConst) ∧
          W.length = Fintype.card (Cycles.Index len) ∧
          ∀ g : Γ, matchCount (Cycles.graph len hlen) w g = wordCount W g := by
  refine ⟨fun ι _ _ W hW => ?_, fun k len hlen _ w => ?_⟩
  · intro G
    exact ⟨lem_3_2_c_two_regular_proved W hW,
      lem_3_2_c_bipartite_proved G W
        (fun j => lem_3_2_b_bipartite_proved 2 _ (le_max_left _ _)),
      fun g => lem_3_2_c_theta_proved W g⟩
  · exact ⟨Programs.program w (fun e => e.1) (fun e => e.2.val % 2),
      Programs.program_not_const w _ _, by simp [Programs.program],
      cycles_matchCount_eq_program len hlen w⟩

end GroupMatching
