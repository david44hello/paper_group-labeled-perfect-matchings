/-
Theta graphs with one more step on every path, for Remark 1.7 of the expanded version.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Gadgets
public import GroupMatching.Proofs.Lemma32
public import GroupMatching.Proofs.BuiltGraph

@[expose] public section

namespace GroupMatching

/-- The longer theta graph has the matchings of the theta graph, and its private edges are
private. -/
theorem longThetaGadget_isValid (p d : ℕ) :
    (longThetaGadget p d).IsValid (fun k => Theta.matching k) := by
  have base := lem_3_2_b_proved p (d + 1) (Nat.le_add_left 1 d)
  refine ⟨base.injective, base.complete, ?_, ?_⟩
  · intro t k e he k'
    change (if h : t < d then some (k, (⟨2 * t + 2, by omega⟩ : Fin (2 * (d + 1) + 1)))
      else none) = some e at he
    split_ifs at he with ht
    obtain rfl := Option.some.inj he
    change (k, (⟨2 * t + 2, by omega⟩ : Fin (2 * (d + 1) + 1))) ∈
      (Theta.matching k' : Finset (Theta.Edge p (d + 1))) ↔ k' = k
    have even : (2 * t + 2) % 2 = 0 := by omega
    simp only [Theta.matching, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k = k'
    · simp [hk, even]
    · simp [hk, even, Ne.symm hk]
  · intro t t' k k' e he he'
    change (if h : t < d then some (k, (⟨2 * t + 2, by omega⟩ : Fin (2 * (d + 1) + 1)))
      else none) = some e at he
    change (if h : t' < d then some (k', (⟨2 * t' + 2, by omega⟩ : Fin (2 * (d + 1) + 1)))
      else none) = some e at he'
    split_ifs at he with ht
    split_ifs at he' with ht'
    have same := Option.some.inj (he.trans he'.symm)
    have first := congrArg Prod.fst same
    have second := congrArg (fun pair => pair.2.val) same
    simp only at first second
    exact ⟨by omega, first⟩

theorem rem_1_7_theta_proved {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    [Monoid Γ] (W : List (Letter ι n Γ)) :
    let G : ∀ j, Gadget (n j) := fun j => longThetaGadget (n j) (occurrences W j).length
    letI := Compile.edgeOrder G W
    (Compile.graph G W).IsBipartite ∧
      ∀ g : Γ, matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g := by
  intro G
  refine ⟨lem_3_2_c_bipartite_proved G W
    (fun j => lem_3_2_b_bipartite_proved (n j) _ (Nat.le_add_left 1 _)), fun g => ?_⟩
  refine lem_3_2_c_proved G (fun j k => Theta.matching k)
    (fun j => longThetaGadget_isValid (n j) _) W ?_ g
  intro j t occ hocc k _
  have bound : t < (occurrences W j).length := (List.getElem?_eq_some_iff.mp hocc).1
  change (if h : t < (occurrences W j).length then
    some (k, (⟨2 * t + 2, by omega⟩ : Fin (2 * ((occurrences W j).length + 1) + 1)))
    else none) ≠ none
  simp [bound]

end GroupMatching
