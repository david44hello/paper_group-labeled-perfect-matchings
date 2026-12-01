/-
Lemma 3.2: the gadgets and the compilation of words, and the facts on O_10.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.Compile
public import GroupMatching.Proofs.GadgetsValid

@[expose] public section

namespace GroupMatching

theorem lem_3_2_a_proved (l : ℕ) (hl : 3 ≤ l) :
    (fanGadget l (by omega)).IsValid (fun k => Fan.matching k) :=
  fanGadget_isValid l (by omega)

theorem lem_3_2_a_bipartite_proved (l : ℕ) (hl : 2 ≤ l) : (fanGraph l hl).IsBipartite := by
  refine ⟨fun
    | .u _ => true
    | .v _ => false
    | .p _ => false
    | .q _ => true, fun e a b h => ?_⟩
  change Fan.ends hl e = s(a, b) at h
  rcases e with i | i | c | ⟨side, step⟩
  · simp only [Fan.ends, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp only [Fan.ends, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp only [Fan.ends, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · fin_cases step <;> simp [Fan.ends] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem lem_3_2_b_proved (p d : ℕ) (hd : 1 ≤ d) :
    (thetaGadget p d hd).IsValid (fun k => Theta.matching k) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨fun a => a.elim0, fun M => ⟨fun hM => ?_, fun ⟨k, _⟩ => k.elim0⟩,
      fun _ k => k.elim0, fun _ _ k => k.elim0⟩
    obtain ⟨edge, -⟩ := hM (Sum.inl 0)
    exact (edge.1 : Fin 0).elim0
  · exact thetaGadget_isValid p d hd hp

theorem lem_3_2_b_bipartite_proved (p d : ℕ) (hd : 1 ≤ d) :
    (thetaGadget p d hd).graph.IsBipartite := by
  set colour : Theta.Vertex p d → Bool := fun
    | .inl side => decide (side = 1)
    | .inr (_, j) => decide ((j.val + 1) % 2 = 1) with hcolour
  have parity : ∀ (k : Fin p) (i : ℕ), i ≤ 2 * d + 1 →
      colour (Theta.node k i) = decide (i % 2 = 1) := by
    intro k i hi
    unfold Theta.node
    split_ifs with h0 h
    · subst h0; rfl
    · simp only [hcolour]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    · have : i = 2 * d + 1 := by omega
      subst this
      simp [hcolour, Nat.add_mod]
  refine ⟨colour, fun e a b h => ?_⟩
  change s(Theta.node e.1 e.2.val, Theta.node e.1 (e.2.val + 1)) = s(a, b) at h
  have hi := e.2.isLt
  have hne : colour (Theta.node e.1 e.2.val) ≠ colour (Theta.node e.1 (e.2.val + 1)) := by
    rw [parity _ _ (by omega), parity _ _ (by omega), Ne, decide_eq_decide]
    omega
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact hne.symm

theorem lem_3_2_c_proved {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type} [Monoid Γ]
    (G : ∀ j, Gadget (n j)) (matching : ∀ j, Fin (n j) → Finset (G j).E)
    (hvalid : ∀ j, (G j).IsValid (matching j)) (W : List (Letter ι n Γ))
    (hslot : ∀ j t (occ : ℕ × (Fin (n j) → Γ)), (occurrences W j)[t]? = some occ →
      ∀ k, occ.2 k ≠ 1 → (G j).slot t k ≠ none) (g : Γ) :
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g :=
  Compile.matchCount_eq_wordCount hvalid hslot g

theorem lem_3_2_c_theta_proved {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    [Monoid Γ] (W : List (Letter ι n Γ)) (g : Γ) :
    let G : ∀ j, Gadget (n j) := fun j =>
      thetaGadget (n j) (max 1 (occurrences W j).length) (le_max_left _ _)
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g := by
  intro G
  refine lem_3_2_c_proved G (fun j k => Theta.matching k) (fun j => lem_3_2_b_proved _ _ _) W
    (fun j t occ h k _ => ?_) g
  obtain ⟨ht, -⟩ := List.getElem?_eq_some_iff.mp h
  have hlt : 2 * t < 2 * max 1 (occurrences W j).length + 1 := by
    have := le_max_right 1 (occurrences W j).length
    omega
  change (if h : 2 * t < 2 * max 1 (occurrences W j).length + 1 then
    some ((k, ⟨2 * t, h⟩) : Theta.Edge (n j) _) else none) ≠ none
  rw [dite_eq_left hlt]
  exact Option.some_ne_none _

theorem thm_1_3_c_o10_proved : o10Gadget.IsValid O10.matching := o10Gadget_isValid

theorem thm_1_3_c_o10_bipartite_proved : o10Gadget.graph.IsBipartite := by
  refine ⟨fun v : Fin 10 => decide (v.val % 2 = 1), fun e a b h => ?_⟩
  have table : ∀ (e : Fin 11) (a b : Fin 10), O10.ends e = s(a, b) →
      decide (a.val % 2 = 1) ≠ decide (b.val % 2 = 1) := by decide +kernel
  exact table e a b h

end GroupMatching
