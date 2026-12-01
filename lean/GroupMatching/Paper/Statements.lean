/-
One theorem per claim of the paper "Exact and Modular Counting Dichotomies for Group-Labeled
Perfect Matchings". The names give the paper's numbering. Statements about running time or
hardness of computation are not formalized: Lean's library has no computational complexity;
what is stated here is the mathematics under them.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Words
public import GroupMatching.Defs.Gadgets
public import GroupMatching.Defs.Algebra
public import GroupMatching.Defs.Reductions
public import GroupMatching.Defs.Groups
public import GroupMatching.Defs.Circuit
public import GroupMatching.Defs.Pfaffian
public import GroupMatching.Defs.Examples
public import GroupMatching.Defs.ClauseGraph
public import GroupMatching.Defs.GraphSum
public import GroupMatching.Defs.CycleProgram
public import GroupMatching.Proofs.Algorithm
public import GroupMatching.Proofs.Sections
public import GroupMatching.Proofs.Lemma32
public import GroupMatching.Proofs.Classes
public import GroupMatching.Proofs.Gauss
public import GroupMatching.Proofs.WordSums
public import GroupMatching.Proofs.Cyclotomic
public import GroupMatching.Proofs.Counting
public import GroupMatching.Proofs.CircuitClauses
public import GroupMatching.Proofs.CycleMatchings
public import GroupMatching.Proofs.BuiltGraph
public import GroupMatching.Proofs.ClassTwo
public import GroupMatching.Proofs.Elements
public import GroupMatching.Proofs.Separation
public import GroupMatching.Proofs.ClauseGraphCount
public import GroupMatching.Proofs.AbelianFormula
public import GroupMatching.Proofs.ExampleGroups
public import GroupMatching.Proofs.SmallGroups
public import GroupMatching.Proofs.SmallGroupsExamples
public import GroupMatching.Proofs.AbelianFormulaCharacters
public import GroupMatching.Proofs.ExampleGroupsHeisenberg
public import GroupMatching.Proofs.ExampleGroupsMatrices
public import GroupMatching.Proofs.Identities
public import GroupMatching.Proofs.Walls
public import GroupMatching.Proofs.TwoSections
public import GroupMatching.Proofs.SmallGroupsProducts
public import GroupMatching.Proofs.SmallGroupsDihedral
public import GroupMatching.Proofs.ExampleGroupsExtraspecial
public import GroupMatching.Proofs.ExampleGroupsSymmetric
public import GroupMatching.Proofs.ExampleGroupsProducts
public import GroupMatching.Proofs.ExampleGroupsNilpotent
public import GroupMatching.Proofs.ExampleGroupsAction
public import GroupMatching.Proofs.ExampleGroupsOrder
public import GroupMatching.Proofs.SmallGroupsMinimum
public import GroupMatching.Proofs.SmallGroupsOrder
public import GroupMatching.Proofs.SmallGroupsLinear
public import GroupMatching.Proofs.SmallGroupsRadical
public import GroupMatching.Proofs.AbelianFormulaPfaffian
public import GroupMatching.Proofs.AbelianFormulaDegreeTwo
public import GroupMatching.Proofs.PrintedGraphs
public import GroupMatching.Proofs.AppendedGraph
public import GroupMatching.Proofs.CountProgram
public import GroupMatching.Proofs.Complements
public import GroupMatching.Proofs.ThirdGroup
public import GroupMatching.Proofs.Programs
public import GroupMatching.Proofs.LongTheta

@[expose] public section

set_option backward.proofsInPublic true

namespace GroupMatching

-- `⁅g, h⁆ = g h g⁻¹ h⁻¹`, the paper's commutator.
open scoped commutatorElement

/-! ## Section 1: the group classes -/

section Classes

variable (Γ : Type) [Group Γ] [Finite Γ]

/-- Section 1.1: `Γ ∈ C_p` exactly when `Γ` is a semidirect product of a normal `p`-group `P`
and an abelian group `A` of order prime to `p`. -/
theorem sec_1_cp_semidirect (p : ℕ) (hp : p.Prime) :
    InCp Γ p ↔ ∃ P A : Subgroup Γ, P.Normal ∧ IsPGroup p P ∧ IsAbelianGroup A ∧
      ¬ p ∣ Nat.card A ∧ Subgroup.IsComplement' P A := by
  apply sec_1_cp_semidirect_proved
  assumption

/-- Section 1.1: `C_p` contains all finite abelian groups. -/
theorem sec_1_abelian_mem_cp (h : IsAbelianGroup Γ) (p : ℕ) (hp : p.Prime) : InCp Γ p := by
  apply sec_1_abelian_mem_cp_proved <;> assumption

/-- Section 1.1: `C_p` contains all finite `p`-groups. -/
theorem sec_1_pgroup_mem_cp (p : ℕ) (hp : p.Prime) (h : IsPGroup p Γ) : InCp Γ p := by
  apply sec_1_pgroup_mem_cp_proved <;> assumption

/-- Section 1.1: a non-abelian group of the union of the `C_p` lies in `C_p` for one prime only. -/
theorem sec_1_unique_prime (h : ¬ IsAbelianGroup Γ) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hGp : InCp Γ p) (hGq : InCp Γ q) : p = q := by
  exact sec_1_unique_prime_proved Γ h p q hp hq hGp hGq

/-- Section 1.1: a group in `Q_4` has a derived subgroup of exponent at most 2. -/
theorem sec_1_q4_commutators (h : InQ4 Γ) : ∀ z ∈ commutator Γ, z ^ 2 = 1 := by
  apply sec_1_q4_commutators_proved
  assumption

/-- Figure 4: `Q_4` lies in `C_2`. -/
theorem fig_4_q4_mem_c2 (h : InQ4 Γ) : InCp Γ 2 := by
  apply fig_4_q4_mem_c2_proved
  assumption

/-- Figure 4: a group of `C_p` is nilpotent-by-abelian. -/
theorem fig_4_cp_nilpotent_by_abelian (p : ℕ) (hp : p.Prime) (h : InCp Γ p) :
    ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N := by
  apply fig_4_cp_nilpotent_by_abelian_proved <;> assumption

/-- Proof of Theorem 1.1(III): a group outside every `C_p` is not abelian and is not a
`p`-group. -/
theorem thm_1_1_III_not_pgroup (h : OutsideAllCp Γ) :
    ¬ IsAbelianGroup Γ ∧ ∀ p : ℕ, p.Prime → ¬ IsPGroup p Γ := by
  apply thm_1_1_III_not_pgroup_proved
  assumption

/-- Theorem 1.1: every finite group lies in exactly one of the classes (I) abelian,
(II) non-abelian in some `C_p`, (III) in no `C_p`. -/
theorem thm_1_1_three_classes :
    let one := IsAbelianGroup Γ
    let two := ¬ IsAbelianGroup Γ ∧ ∃ p : ℕ, p.Prime ∧ InCp Γ p
    let three := OutsideAllCp Γ
    (one ∨ two ∨ three) ∧ ¬ (one ∧ two) ∧ ¬ (one ∧ three) ∧ ¬ (two ∧ three) := by
  apply thm_1_1_three_classes_proved

/-- Lemma 3.3 (two active primes). -/
theorem lem_3_3 (h : OutsideAllCp Γ) :
    ∃ p q : ℕ, p ≠ q ∧ IsActivePrime Γ p ∧ IsActivePrime Γ q := by
  apply lem_3_3_proved
  assumption

/-- Proof of Theorem 1.1(III): for every prime `ℓ` there is an active prime other than `ℓ`. -/
theorem thm_1_1_III_active_prime (h : OutsideAllCp Γ) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ p : ℕ, p ≠ ℓ ∧ IsActivePrime Γ p := by
  apply thm_1_1_III_active_prime_proved <;> assumption

/-- Section 3.2, the case split: a nilpotent non-abelian group of `C_p` is a direct
product of a non-abelian `p`-group `P` and an abelian group `A` of order prime to `p`. -/
theorem sec_3_2_nilpotent_case (p : ℕ) (hp : p.Prime) (h : InCp Γ p) (hna : ¬ IsAbelianGroup Γ)
    (hnil : Group.IsNilpotent Γ) :
    ∃ P A : Subgroup Γ, P.Normal ∧ A.Normal ∧ IsPGroup p P ∧ ¬ IsAbelianGroup P ∧
      IsAbelianGroup A ∧ ¬ p ∣ Nat.card A ∧ Subgroup.IsComplement' P A := by
  apply sec_3_2_nilpotent_case_proved <;> assumption

/-- Subcase II-B: a non-abelian `p`-group has `a, b` with `[a,b]` central of order `p`. -/
theorem subcase_II_B_commutator (p : ℕ) (hp : p.Prime) (h : IsPGroup p Γ)
    (hna : ¬ IsAbelianGroup Γ) :
    ∃ a b : Γ, ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = p := by
  apply subcase_II_B_commutator_proved <;> assumption

/-- Section 4: if `Q` is nilpotent of class 2 with a centre of order 2, then every square is
central (so `Q` modulo its centre is elementary abelian). -/
theorem sec_4_squares_central (h2 : IsPGroup 2 Γ) (hcl : commutator Γ ≤ Subgroup.center Γ)
    (hz : Nat.card (Subgroup.center Γ) = 2) (x : Γ) : x ^ 2 ∈ Subgroup.center Γ := by
  apply sec_4_squares_central_proved <;> assumption

/-- Theorem 1.2 (group part): `Γ = P ⋊ Q` with `p` odd lies in no `C_r` when `P` is non-abelian
or `Q` acts non-trivially on `P`. -/
theorem thm_1_2_class_III (p : ℕ) (hp : p.Prime) (hodd : Odd p) (P Q : Subgroup Γ) [P.Normal]
    (hP : IsPGroup p P) (hQ : IsPGroup 2 Q) (hQna : ¬ IsAbelianGroup Q)
    (hcompl : Subgroup.IsComplement' P Q)
    (h : ¬ IsAbelianGroup P ∨ ∃ q ∈ Q, ∃ x ∈ P, q * x * q⁻¹ ≠ x) : OutsideAllCp Γ := by
  exact thm_1_2_class_III_proved Γ p hp hodd P Q hP hQ hQna hcompl h

end Classes

/-! ## Lemma 5.1: subquotients -/

/-- Lemma 5.1 (subquotient closure): labels in `S ⧸ H`, lifted arbitrarily to `S`. -/
theorem lem_5_1 {Γ V E : Type} [Group Γ] [Finite Γ] [Fintype E] [LinearOrder E]
    (S : Subgroup Γ) (H : Subgroup S) [H.Normal] (G : OEGraph V E) (w : E → S ⧸ H)
    (lift : E → S) (hlift : ∀ e, (QuotientGroup.mk (lift e) : S ⧸ H) = w e) (gbar : S ⧸ H) :
    matchCount G w gbar =
      ∑ᶠ g : {g : S // (QuotientGroup.mk g : S ⧸ H) = gbar},
        matchCount G (fun e => (lift e : Γ)) ((g.1 : S) : Γ) := by
  apply lem_5_1_proved
  assumption

/-! ## Section 2: the prime-power algorithm -/

/-- Section 2.2: the augmentation ideal of a finite `p`-group is nilpotent in characteristic
`p^e`: `I^(e |P|) = 0`. -/
theorem sec_2_augmentation_nilpotent (p e : ℕ) (hp : p.Prime) (R P : Type) [CommRing R]
    [Group P] [Finite P] (hP : IsPGroup p P) (hR : (p : R) ^ e = 0) :
    augIdeal R P ^ (e * Nat.card P) = ⊥ := by
  apply sec_2_augmentation_nilpotent_proved <;> assumption

open Classical in
/-- Section 2.2: if `I^(n+1) = 0` in `F_p[P]`, then `I^(e(n+1)) = 0` in `R[P]` whenever
`p^e = 0` in `R`. -/
theorem sec_2_augmentation_index (p e n : ℕ) (hp : p.Prime) (R P : Type) [CommRing R]
    [Group P] [Finite P] (hR : (p : R) ^ e = 0) (hn : augIdeal (ZMod p) P ^ (n + 1) = ⊥) :
    augIdeal R P ^ (e * (n + 1)) = ⊥ := by
  apply sec_2_augmentation_index_proved <;> assumption

open Classical in
/-- Lemma 2.1. The ring `R`, the numbers `s`, `ν` and the constant `C` depend on `Γ`, `p`, `e`
only. `R` is local of characteristic `p^e` with maximal ideal `pR` and `p^(es)` elements.
`ν + 1 ≤ e (n + 1)` for every `n` with `I_P^(n+1) = 0` over `F_p`, and `ν + 1 ≤ e |P|`
(`ordProj[p] |Γ|` is the order `|P|` of the Sylow `p`-subgroup). For every ordered edge set
`E`, labels `w` and target `g`, the indicator of `w_ord(M) = g` is a sum of at most
`C (|E|+1)^ν` products of unary factors. -/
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
  apply lem_2_1_proved <;> assumption

open Classical in
/-- Proof of Theorem 1.1(II)(a): the sum over all perfect matchings of one product of unary
factors is `0` if the forced edges are not a matching, else the Hafnian with the forced
weights. -/
theorem thm_1_1_IIa_hafnian {V E R : Type} [Fintype E] [CommRing R] (G : OEGraph V E)
    (forced : Finset E) (v : E → Bool → R) (hv : ∀ r, v r false = if r ∈ forced then 0 else 1) :
    ∑ M ∈ G.perfectMatchings, ∏ r, v r (decide (r ∈ M)) =
      if IsMatchingSet G forced then haf G (forcedWeight G forced fun r => v r true) else 0 := by
  apply thm_1_1_IIa_hafnian_proved
  assumption

open Classical in
/-- Proof of Theorem 1.1(II)(a), the formula: given the expansion of the indicator, the count in
`R` is `∑_τ c_τ` times a Hafnian with the forced weights (`0` if the forced edges are no
matching). -/
theorem thm_1_1_IIa_formula {Γ V E R T : Type} [Monoid Γ] [Fintype E] [LinearOrder E]
    [Fintype T] [CommRing R] (G : OEGraph V E) (w : E → Γ) (g : Γ) (c : T → R)
    (S : T → Finset E) (v : T → E → Bool → R)
    (hv : ∀ τ r, v τ r false = if r ∈ S τ then 0 else 1)
    (hind : ∀ M : Finset E,
      (if ordProd w M = g then (1 : R) else 0) = ∑ τ, c τ * ∏ r, v τ r (decide (r ∈ M))) :
    (matchCount G w g : R) =
      ∑ τ, c τ * if IsMatchingSet G (S τ) then
        haf G (forcedWeight G (S τ) fun r => v τ r true) else 0 := by
  apply thm_1_1_IIa_formula_proved <;> assumption

/-- Section 2.2, genus case with `p = 2`: from `2^g a = 2^g b` modulo `2^(e+g)` follows
`a = b` modulo `2^e`. -/
theorem sec_2_genus_lift (e g : ℕ) (a b : ℤ)
    (h : ((2 ^ g * a : ℤ) : ZMod (2 ^ (e + g))) = ((2 ^ g * b : ℤ) : ZMod (2 ^ (e + g)))) :
    (a : ZMod (2 ^ e)) = (b : ZMod (2 ^ e)) := by
  apply sec_2_genus_lift_proved <;> assumption

/-! ## Section 3: reductions -/

open Classical in
/-- Lemma 3.1, second half. -/
theorem lem_3_1_independent_sets {n m : ℕ} (F : OneInThree n m) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((Finset.univ.filter fun I : Finset (Fin n ⊕ (Fin m × Fin (ℓ - 1))) =>
        ∀ u ∈ I, ∀ v ∈ I, ¬ (lemThreeOneGraph F ℓ).Adj u v).card : ZMod ℓ) =
      (F.satCount : ZMod ℓ) := by
  apply lem_3_1_independent_sets_proved
  assumption

/-- Lemma 3.2(a): the fan-cycle `H_l` has exactly the `l` matchings listed, with the private
edges of the first and the last. -/
theorem lem_3_2_a (l : ℕ) (hl : 3 ≤ l) :
    (fanGadget l (by omega)).IsValid (fun k => Fan.matching k) := by
  apply lem_3_2_a_proved
  assumption

/-- Lemma 3.2(a): `H_l` is bipartite. -/
theorem lem_3_2_a_bipartite (l : ℕ) (hl : 2 ≤ l) : (fanGraph l hl).IsBipartite := by
  apply lem_3_2_a_bipartite_proved

/-- Lemma 3.2(b): `B_{p,d}` has exactly the `p` matchings listed; matching `k` alone contains
the edges `0, 2, ..., 2d` of path `k`. -/
theorem lem_3_2_b (p d : ℕ) (hd : 1 ≤ d) :
    (thetaGadget p d hd).IsValid (fun k => Theta.matching k) := by
  apply lem_3_2_b_proved

/-- Lemma 3.2(b): `B_{p,d}` is bipartite. -/
theorem lem_3_2_b_bipartite (p d : ℕ) (hd : 1 ≤ d) : (thetaGadget p d hd).graph.IsBipartite := by
  apply lem_3_2_b_bipartite_proved

/-- Lemma 3.2(c), for any gadgets: the built graph has as many matchings of value `g` as the word
has assignments of value `g`, provided every letter that is not `1` on matching `k` has a private
edge there. -/
theorem lem_3_2_c {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type} [Monoid Γ]
    (G : ∀ j, Gadget (n j)) (matching : ∀ j, Fin (n j) → Finset (G j).E)
    (hvalid : ∀ j, (G j).IsValid (matching j)) (W : List (Letter ι n Γ))
    (hslot : ∀ j t (occ : ℕ × (Fin (n j) → Γ)), (occurrences W j)[t]? = some occ →
      ∀ k, occ.2 k ≠ 1 → (G j).slot t k ≠ none) (g : Γ) :
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g := by
  apply lem_3_2_c_proved <;> assumption

/-- Lemma 3.2(c) with theta gadgets, one for each variable, long enough for its occurrences. -/
theorem lem_3_2_c_theta {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type} [Monoid Γ]
    (W : List (Letter ι n Γ)) (g : Γ) :
    let G : ∀ j, Gadget (n j) := fun j =>
      thetaGadget (n j) (max 1 (occurrences W j).length) (le_max_left _ _)
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g := by
  apply lem_3_2_c_theta_proved

/-- Lemma 3.2(c), graph class: with bipartite gadgets the built graph is bipartite. -/
theorem lem_3_2_c_bipartite {ι : Type} {n : ι → ℕ} {Γ : Type} (G : ∀ j, Gadget (n j))
    (W : List (Letter ι n Γ)) (h : ∀ j, (G j).graph.IsBipartite) :
    (Compile.graph G W).IsBipartite := by
  apply lem_3_2_c_bipartite_proved
  assumption

/-- Lemma 3.2(c) and Theorem 1.3(b): for variables with two values and a word without constants,
the graph built with theta gadgets is 2-regular (a union of cycles). -/
theorem lem_3_2_c_two_regular {ι : Type} [DecidableEq ι] {Γ : Type}
    (W : List (Letter ι (fun _ => 2) Γ)) (hW : ∀ letter ∈ W, ¬ letter.IsConst) :
    let G : ∀ _ : ι, Gadget 2 := fun j =>
      thetaGadget 2 (max 1 (occurrences W j).length) (le_max_left _ _)
    ∀ v : Compile.Vertex G W, {e : Compile.Edge G W | v ∈ (Compile.graph G W).ends e}.ncard = 2 := by
  apply lem_3_2_c_two_regular_proved
  assumption

/-- Lemma 3.2(c) and Theorem 1.3(b): the built graph has a number of edges linear in the length
of the word and the number of variables. -/
theorem lem_3_2_c_size {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type}
    (W : List (Letter ι n Γ)) (N : ℕ) (hN : ∀ j, n j ≤ N) :
    let G : ∀ j, Gadget (n j) := fun j =>
      thetaGadget (n j) (max 1 (occurrences W j).length) (le_max_left _ _)
    Fintype.card (Compile.Edge G W) ≤ 3 * N * (W.length + Fintype.card ι) + W.length := by
  apply lem_3_2_c_size_proved
  assumption

/-- Subcase II-A: a non-nilpotent group of `C_2` has the elements and the functional of the two
cases of the proof. -/
theorem subcase_II_A_elements_two (Γ : Type) [Group Γ] [Finite Γ] (h : InCp Γ 2)
    (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ (P : Subgroup Γ) (_ : P.Normal) (psi : P →* Multiplicative (ZMod 2)) (a : Γ) (u : P),
      IsPGroup 2 P ∧
      ((conjValue P psi a u 0 = 0 ∧ conjValue P psi a u 1 ≠ 0 ∧ conjValue P psi a u (-1) ≠ 0 ∧
          conjValue P psi a u 2 ≠ 0) ∨
        (conjValue P psi a u 0 = 1 ∧ conjValue P psi a u (-1) = 0 ∧
          conjValue P psi a u (-2) = 0)) := by
  apply subcase_II_A_elements_two_proved <;> assumption

/-- Subcase II-A: the same for `p` odd: an eigenvector case or the three non-zero values. -/
theorem subcase_II_A_elements_odd (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (h : InCp Γ p) (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ (P : Subgroup Γ) (_ : P.Normal) (psi : P →* Multiplicative (ZMod p)) (a : Γ) (u : P),
      IsPGroup p P ∧
      ((∀ t : ℕ, ∃ hmem : ⁅a, (u : Γ) ^ t⁆ ∈ P, (psi ⟨⁅a, (u : Γ) ^ t⁆, hmem⟩).toAdd = t) ∨
        (conjValue P psi a u 0 = 0 ∧ conjValue P psi a u (-1) ≠ 0 ∧ conjValue P psi a u 1 ≠ 0 ∧
          conjValue P psi a u 2 ≠ 0)) := by
  apply subcase_II_A_elements_odd_proved <;> assumption

/-- Subcase II-A, the three-value case: `N_0 - N_1 = p^m · #1-in-3-SAT`, and all `N_r` with
`r ≠ 0` are equal. -/
theorem subcase_II_A_conjugates {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (P : Subgroup Γ) [P.Normal] (psi : P →* Multiplicative (ZMod p)) (a : Γ) (u : P)
    (h0 : conjValue P psi a u 0 = 0) (h1 : conjValue P psi a u 1 ≠ 0)
    (hm1 : conjValue P psi a u (-1) ≠ 0) (h2 : conjValue P psi a u 2 ≠ 0)
    {n m : ℕ} (F : OneInThree n m) :
    (classCount (conjWord F p a u) P psi 0 : ℤ) - classCount (conjWord F p a u) P psi 1 =
        (p : ℤ) ^ m * F.satCount ∧
      ∀ r s : ZMod p, r ≠ 0 → s ≠ 0 →
        classCount (conjWord F p a u) P psi r = classCount (conjWord F p a u) P psi s := by
  apply subcase_II_A_conjugates_proved <;> assumption

/-- Subcase II-A, `p = 2`, second case: `N_0 - N_1 = 2^m · #IS(H)`. -/
theorem subcase_II_A_two_independent {Γ : Type} [Group Γ] [Finite Γ] (P : Subgroup Γ) [P.Normal]
    (psi : P →* Multiplicative (ZMod 2)) (a : Γ) (u : P) (h0 : conjValue P psi a u 0 = 1)
    (hm1 : conjValue P psi a u (-1) = 0) (hm2 : conjValue P psi a u (-2) = 0)
    {n m : ℕ} (H : EdgeList n m) :
    (classCount (edgeConjWord H a u) P psi 0 : ℤ) - classCount (edgeConjWord H a u) P psi 1 =
      2 ^ m * indepCount H := by
  apply subcase_II_A_two_independent_proved <;> assumption

/-- Subcase II-A, `p` odd, eigenvector case: `N_0 - N_1 = p^m · #1-in-3-SAT`. -/
theorem subcase_II_A_commutators {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p)
    (P : Subgroup Γ) [P.Normal] (psi : P →* Multiplicative (ZMod p)) (a : Γ) (u : P)
    (heig : ∀ t : ℕ, ∃ hmem : ⁅a, (u : Γ) ^ t⁆ ∈ P, (psi ⟨⁅a, (u : Γ) ^ t⁆, hmem⟩).toAdd = t)
    {n m : ℕ} (F : OneInThree n m) :
    (classCount (commutatorWord F p a u) P psi 0 : ℤ) -
          classCount (commutatorWord F p a u) P psi 1 = (p : ℤ) ^ m * F.satCount ∧
      ∀ r s : ZMod p, r ≠ 0 → s ≠ 0 →
        classCount (commutatorWord F p a u) P psi r =
          classCount (commutatorWord F p a u) P psi s := by
  apply subcase_II_A_commutators_proved <;> assumption

/-- Subcase II-B, `ℓ` odd: with a number `μ` of fan gadgets per edge that depends on `p` and `ℓ`
only, `#IS(H) ≡ #M_1 - #M_{z^{p-1}} (mod ℓ)`. -/
theorem subcase_II_B_odd (p ℓ : ℕ) (hp : p.Prime) (hℓ : ℓ.Prime) (hodd : Odd ℓ) (hne : ℓ ≠ p) :
    ∃ copies : ℕ, 1 ≤ copies ∧
      ∀ (Γ : Type) [Group Γ] [Finite Γ] (a b : Γ), ⁅a, b⁆ ∈ Subgroup.center Γ →
        orderOf ⁅a, b⁆ = p → ∀ {n m : ℕ} (H : EdgeList n m),
          (indepCount H : ZMod ℓ) =
            (wordCount (nilpotentWord H copies ℓ (ℓ - 1) 1 a b) 1 : ZMod ℓ) -
              wordCount (nilpotentWord H copies ℓ (ℓ - 1) 1 a b) (⁅a, b⁆ ^ (p - 1)) := by
  apply subcase_II_B_odd_proved <;> assumption

/-- Subcase II-B, `ℓ` odd, on the printed graphs: one fan-cycle `H_ℓ` per copy variable and one even
cycle per vertex variable. The built graph is bipartite and counts the word. -/
theorem subcase_II_B_odd_graph {Γ : Type} [Group Γ] (a b : Γ) {n m : ℕ} (H : EdgeList n m)
    (copies ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g : Γ) :
    let W := nilpotentWord H copies ℓ (ℓ - 1) 1 a b
    let G : ∀ j, Gadget (twoThen (Fin n) (Fin m × Fin copies) ℓ j) := fun
      | .inl v => thetaGadget 2 (max 1 (occurrences W (.inl v)).length) (le_max_left _ _)
      | .inr _ => fanGadget ℓ (by omega)
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g ∧
      (Compile.graph G W).IsBipartite := by
  apply subcase_II_B_odd_graph_proved
  assumption

/-- Subcase II-B, `ℓ = 2` and `p` odd, with two-matching gadgets. -/
theorem subcase_II_B_two (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ copies : ℕ, 1 ≤ copies ∧
      ∀ (Γ : Type) [Group Γ] [Finite Γ] (a b : Γ), ⁅a, b⁆ ∈ Subgroup.center Γ →
        orderOf ⁅a, b⁆ = p → ∀ {n m : ℕ} (H : EdgeList n m),
          (indepCount H : ZMod 2) =
            (wordCount (nilpotentWord H copies 2 1 2 a b) 1 : ZMod 2) -
              wordCount (nilpotentWord H copies 2 1 2 a b) (⁅a, b⁆ ^ (p - 1)) := by
  apply subcase_II_B_two_proved <;> assumption

/-! ## Section 4: the order-72 separation -/

/-- Section 4, step 3: the quadratic Gauss sum over `F_2` vanishes when `Q + Q(0)` is non-zero on
the radical `R` of the alternating form. Otherwise there is a symplectic basis of a complement of
`R`, and for every such basis `(e_j, f_j)`, `j < r`, the sum is
`(-1)^(Q(0) + ∑_j a_j b_j) 2^(k - r)` with `a_j = Q(e_j) + Q(0)`, `b_j = Q(f_j) + Q(0)`. -/
theorem sec_4_dickson {k : ℕ} (q : Quad2 k) (R : Submodule (ZMod 2) (Fin k → ZMod 2))
    (hR : ∀ u, u ∈ R ↔ ∀ v, q.polar u v = 0) :
    ((∃ v ∈ R, q.eval v ≠ q.eval 0) → q.gaussSum = 0) ∧
      ((∀ v ∈ R, q.eval v = q.eval 0) →
        (∃ (r : ℕ) (e f : Fin r → (Fin k → ZMod 2)), q.IsSymplecticComplement R r e f) ∧
          ∀ (r : ℕ) (e f : Fin r → (Fin k → ZMod 2)), q.IsSymplecticComplement R r e f →
            q.gaussSum = (-1) ^ (q.eval 0 +
              ∑ j, (q.eval (e j) + q.eval 0) * (q.eval (f j) + q.eval 0)).val * 2 ^ (k - r)) := by
  apply sec_4_dickson_proved
  assumption

open Classical in
/-- Theorem 1.2(b), the formula (steps 1 and 2 of the proof): on disjoint even cycles the
indicator of `w_ord(M(y)) = g`, in a finite field of characteristic `p`, is a sum of at most
`C (|E|+1)^ν` terms: a coefficient, at most `ν` pinned cycle bits, and a sign `(-1)^{Q(y)}` with
`Q` of degree at most 2. -/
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
  apply thm_1_2_b_formula_proved <;> assumption

/-- Section 4, step 2: the normal form of a product in a group of class 2. `z` is a central
element with `z^2 = 1`, the `g_α` have `g_α^2 = z^(κ_α)` and `g_β g_α = z^(μ_{βα}) g_α g_β`.
A product of factors `z^(w_s) g_1^(a_{s1}) ... g_r^(a_{sr})` is `z^Φ g_1^(A_1) ... g_r^(A_r)`
with `A_α = ∑_s a_{sα}` modulo 2 and the quadratic `Φ` of the paper. -/
theorem sec_4_normal_form {Q : Type} [Group Q] {r t : ℕ} (z : Q) (hz : z ^ 2 = 1)
    (hcentral : ∀ x : Q, x * z = z * x) (g : Fin r → Q) (kappa : Fin r → ZMod 2)
    (mu : Fin r → Fin r → ZMod 2) (hsq : ∀ α, g α ^ 2 = z ^ (kappa α).val)
    (hcomm : ∀ α β, α < β → g β * g α = z ^ (mu β α).val * (g α * g β))
    (w : Fin t → ZMod 2) (a : Fin t → Fin r → ZMod 2) :
    let monomial : (Fin r → ZMod 2) → Q := fun e =>
      ((List.finRange r).map fun α => g α ^ (e α).val).prod
    ((List.finRange t).map fun s => z ^ (w s).val * monomial (a s)).prod =
      z ^ ((∑ s, w s) +
          (∑ s1, ∑ s2, if s1 < s2 then
              ∑ α, ∑ β, if α < β then mu β α * a s1 β * a s2 α else 0 else 0) +
          ∑ α, kappa α * ∑ s1, ∑ s2, if s1 < s2 then a s1 α * a s2 α else 0).val *
        monomial (fun α => ∑ s, a s α) := by
  apply sec_4_normal_form_proved <;> assumption

/-- Section 4 and Theorem 1.3: the perfect matchings of disjoint even cycles are given by one
free bit per cycle. -/
theorem sec_1_cycle_matchings {k : ℕ} (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) :
    Function.Injective (Cycles.matching len) ∧
      ∀ M, (Cycles.graph len hlen).IsPerfectMatching M ↔ ∃ y, Cycles.matching len y = M := by
  apply sec_1_cycle_matchings_proved

/-! ## Section 5: exact counting on outerplanar graphs -/

/-- Lemma 5.2, case 1: elimination of a variable with an odd linear coefficient. -/
theorem lem_5_2_case_odd {V : Type} [Fintype V] [DecidableEq V] (M : V → V → ZMod 2)
    (a : V → ZMod 4) (hsymm : ∀ u v, M u v = M v u) (hdiag : ∀ u, M u u = 0) (u : V)
    (hu : a u = 1 ∨ a u = 3) :
    z4Sum M a = (1 + Complex.I ^ (a u).val) *
      z4Sum (V := {v : V // v ≠ u})
        (fun v w => M v.1 w.1 + if v ≠ w then M u v.1 * M u w.1 else 0)
        (fun v => a v.1 + if M u v.1 = 1 then a u + 2 else 0) := by
  apply lem_5_2_case_odd_proved <;> assumption

/-- Lemma 5.2, case 2: all linear coefficients even, elimination of an edge `uv` of `M`. -/
theorem lem_5_2_case_edge {V : Type} [Fintype V] [DecidableEq V] (M : V → V → ZMod 2)
    (b : V → ZMod 2) (hsymm : ∀ u v, M u v = M v u) (hdiag : ∀ u, M u u = 0) (u v : V)
    (huv : M u v = 1) :
    z4Sum M (fun w => 2 * ((b w).val : ZMod 4)) = 2 * (-1) ^ (b u * b v).val *
      z4Sum (V := {w : V // w ≠ u ∧ w ≠ v})
        (fun w x => M w.1 x.1 +
          if w ≠ x then M u w.1 * M v x.1 + M u x.1 * M v w.1 else 0)
        (fun w => 2 * ((b w.1 + b u * M v w.1 + b v * M u w.1 + M u w.1 * M v w.1).val :
          ZMod 4)) := by
  apply lem_5_2_case_edge_proved <;> assumption

/-- Lemma 5.2, case 3: no quadratic part and all linear coefficients even. -/
theorem lem_5_2_case_linear {V : Type} [Fintype V] [DecidableEq V] (a : V → ZMod 4)
    (heven : ∀ v, a v = 0 ∨ a v = 2) :
    z4Sum (fun _ _ => 0) a = if ∃ v, a v = 2 then 0 else 2 ^ Fintype.card V := by
  apply lem_5_2_case_linear_proved
  assumption

/-- Lemma 5.2, proof: every sum `S(M, a)` has absolute value at most `2^|V|`, so the integers in it
have `O(|V|)` bits. -/
theorem lem_5_2_bound {V : Type} [Fintype V] [DecidableEq V] (M : V → V → ZMod 2)
    (a : V → ZMod 4) : ‖z4Sum M a‖ ≤ 2 ^ Fintype.card V := by
  apply lem_5_2_bound_proved

open Classical in
/-- Theorem 1.3(a), the formula for `Q ∈ Q_4`: on disjoint even cycles the indicator of
`w_ord(M(y)) = g`, times a constant `D`, is a sum of a bounded number of terms
`c · i^{(Z_4-quadratic form in y)}` with `c` a Gaussian integer. -/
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
  apply thm_1_3_a_formula_proved
  assumption

/-- Theorem 1.3(a), abelian labels: with `g_{i,b}` the product of the labels of matching `b` of
cycle `i`, the count-vector program over the cycles returns the count, and every entry of the
vector after `k` steps is at most `2^k`. -/
theorem thm_1_3_a_abelian_program {Γ : Type} [CommGroup Γ] [DecidableEq Γ] {k : ℕ}
    (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) [LinearOrder (Cycles.Index len)]
    (w : Cycles.Index len → Γ) (g : Γ) :
    let value : Fin k → Bool → Γ := fun i bit =>
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * len i) => j.val % 2 = if bit then 1 else 0),
        w ⟨i, j⟩
    matchCount (Cycles.graph len hlen) w g =
        cycleProgram (List.ofFn fun i => (value i false, value i true)) g ∧
      ∀ (steps : List (Γ × Γ)) (h : Γ), cycleProgram steps h ≤ 2 ^ steps.length := by
  apply thm_1_3_a_abelian_program_proved

/-- Proof of Proposition 5.3(a): a finite non-nilpotent group has a fixed-point-free section. -/
theorem prop_5_3_section (Γ : Type) [Group Γ] [Finite Γ] (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ p : ℕ, p.Prime ∧ HasFixedPointFreeSection Γ p := by
  apply prop_5_3_section_proved
  assumption

/-- Proof of Proposition 5.3(b): a finite non-solvable group has a fixed-point-free section for
an odd prime. -/
theorem prop_5_3_odd_section (Γ : Type) [Group Γ] [Finite Γ] (h : ¬ Group.IsSolvable Γ) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ HasFixedPointFreeSection Γ p := by
  apply prop_5_3_odd_section_proved
  assumption

/-- Proof of Proposition 5.3(b): given the odd order theorem, a finite non-solvable group also
has a fixed-point-free section for the prime 2. -/
theorem prop_5_3_even_section (hFT : FeitThompson) (Γ : Type) [Group Γ] [Finite Γ]
    (h : ¬ Group.IsSolvable Γ) : HasFixedPointFreeSection Γ 2 := by
  apply prop_5_3_even_section_proved <;> assumption

/-- Proof of Proposition 5.3: the ten letters give `u_0^{y x_u x_v}`, `u_0 = [a,[a,v]]`. -/
theorem prop_5_3_block {Γ : Type} [Group Γ] (V : Subgroup Γ) (a v : Γ) (hv : v ∈ V)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (xu xv y : Fin 2) :
    ⁅a ^ xv.val, ⁅a ^ xu.val, v ^ y.val⁆⁆ = ⁅a, ⁅a, v⁆⁆ ^ (y.val * xu.val * xv.val) := by
  apply prop_5_3_block_proved <;> assumption

/-- Proposition 5.3: in a fixed-point-free section, `u_0 = [a,[a,v]]` lies in `V` and is not `1`
when `v ≠ 1`. -/
theorem prop_5_3_u0 {Γ : Type} [Group Γ] (V : Subgroup Γ) (a v : Γ) (hv : v ∈ V) (hv1 : v ≠ 1)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (hfree : ∀ x ∈ V, a * x * a⁻¹ = x → x = 1) : ⁅a, ⁅a, v⁆⁆ ∈ V ∧ ⁅a, ⁅a, v⁆⁆ ≠ 1 := by
  apply prop_5_3_u0_proved <;> assumption

/-- Proposition 5.3: the characters that the identities use exist. -/
theorem prop_5_3_characters {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (V : Subgroup Γ) (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hexp : ∀ x ∈ V, x ^ p = 1)
    (u0 : V) (hu0 : u0 ≠ 1) :
    (∃ chi : V →* ℂˣ, ((chi u0 : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p)) ∧
      (p = 2 → ∃ chi : V →* ℤˣ, chi u0 = -1) ∧
      ∃ c : V →* Multiplicative (ZMod p), (c u0).toAdd = 1 := by
  apply prop_5_3_characters_proved <;> assumption

/-- Proposition 5.3, `p = 2`: for a character `χ` of `V` with `χ(u_0) = -1`,
`∑_{g ∈ V} χ(g) #M_g = 2^{m_H} #IS(H)`. -/
theorem prop_5_3_two {Γ : Type} [Group Γ] [Finite Γ] (V : Subgroup Γ) [Fintype V] (a v : Γ)
    (hv : v ∈ V) (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V) (chi : V →* ℤˣ) (hu0 : ⁅a, ⁅a, v⁆⁆ ∈ V)
    (hchi : chi ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ = -1) {n m : ℕ} (H : EdgeList n m) :
    ∑ g : V, ((chi g : ℤˣ) : ℤ) * (wordCount (doubleCommutatorWord H a v) (g : Γ) : ℤ) =
      2 ^ m * indepCount H := by
  apply prop_5_3_two_proved <;> assumption

/-- Proposition 5.3, `p` odd, exact counting: the weighted sum is `4^{k m} P_H(λ_k)` with
`λ_k = cos^{2k}(π/p)` and `P_H(λ) = ∑_x λ^{(edges inside x)}`. -/
theorem prop_5_3_odd_exact {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (V : Subgroup Γ) [Fintype V] (a v : Γ) (hv : v ∈ V)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hnorm : ∀ x ∈ V, a * x * a⁻¹ ∈ V)
    (chi : V →* ℂˣ) (hu0 : ⁅a, ⁅a, v⁆⁆ ∈ V)
    (hchi : ((chi ⟨⁅a, ⁅a, v⁆⁆, hu0⟩ : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p))
    {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    ∑ g : V, ((chi g : ℂˣ) : ℂ) * (wordCount (pairedWord H k a v) (g : Γ) : ℂ) =
      4 ^ (k * m) *
        ∑ x : Fin n → Bool, ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k)) ^ insideCount H x := by
  apply prop_5_3_odd_exact_proved <;> assumption

/-- Proposition 5.3: the points `λ_k` are distinct, and `P_H(0) = #IS(H)`. -/
theorem prop_5_3_points (p : ℕ) (hp : 3 ≤ p) :
    Function.Injective (fun k : ℕ => Real.cos (Real.pi / p) ^ (2 * k)) ∧
      ∀ {n m : ℕ} (H : EdgeList n m),
        ∑ x : Fin n → Bool, (0 : ℂ) ^ insideCount H x = indepCount H := by
  apply prop_5_3_points_proved
  assumption

/-- Proposition 5.3, `p` odd, modulo 2: with a number of midpoints per edge that depends on `p`
only, `#IS(H) ≡ N_0 - N_{p-1} (mod 2)`, where `N_r` counts the values `g ∈ V` with `c(g) = r`
and `c(u_0) = 1`. -/
theorem prop_5_3_parity (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ copies : ℕ, 1 ≤ copies ∧
      ∀ (Γ : Type) [Group Γ] [Finite Γ] (V : Subgroup Γ) (a v : Γ), v ∈ V →
        (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) → (∀ x ∈ V, a * x * a⁻¹ ∈ V) →
        ∀ (c : V →* Multiplicative (ZMod p)) (hu0 : ⁅a, ⁅a, v⁆⁆ ∈ V),
          (c ⟨⁅a, ⁅a, v⁆⁆, hu0⟩).toAdd = 1 → ∀ {n m : ℕ} (H : EdgeList n m),
            (indepCount H : ZMod 2) =
              (classCount (parityWord H copies a v ⁅a, ⁅a, v⁆⁆) V c 0 : ZMod 2) -
                classCount (parityWord H copies a v ⁅a, ⁅a, v⁆⁆) V c ((p - 1 : ℕ) : ZMod p) := by
  apply prop_5_3_parity_proved <;> assumption

/-- Theorem 1.3(a), the three nilpotent cases are exhaustive among nilpotent groups outside `Ab ∪ Q_4`. -/
theorem thm_1_3_walls_exhaustive (Γ : Type) [Group Γ] [Finite Γ] (hnil : Group.IsNilpotent Γ)
    (hna : ¬ IsAbelianGroup Γ) (hq : ¬ InQ4 Γ) :
    (∃ (p : ℕ) (a b : Γ), p.Prime ∧ Odd p ∧ ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = p) ∨
    (∃ a b c : Γ, ⁅a, b⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅a, b⁆ = 2 ∧
      (orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c))) ∨
    (∃ a b c : Γ, ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ ∧ orderOf ⁅⁅a, b⁆, c⁆ = 2) := by
  apply thm_1_3_walls_exhaustive_proved <;> assumption

/-- Theorem 1.3(a), Case 1: the weighted sum over `⟨z⟩` is the Ising sum at `β_k = cos^{-2k}(π/p)`, written
without division. -/
theorem wall_one {Γ : Type} [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (a b : Γ) (hz : ⁅a, b⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅a, b⁆ = p)
    [Fintype (Subgroup.zpowers ⁅a, b⁆)] (chi : Subgroup.zpowers ⁅a, b⁆ →* ℂˣ)
    (hchi : ((chi ⟨⁅a, b⁆, Subgroup.mem_zpowers _⟩ : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / p)) {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    ∑ g : Subgroup.zpowers ⁅a, b⁆,
        ((chi g : ℂˣ) : ℂ) * (wordCount (wallOneWord H k a b) (g : Γ) : ℂ) =
      4 ^ (k * m) * ∑ x : Fin n → Bool,
        ((Real.cos (Real.pi / p) : ℂ) ^ (2 * k)) ^ (m - monoCount H x) := by
  apply wall_one_proved <;> assumption

/-- Theorem 1.3(a), Case 2: with `z = [a,b]` central of order 2, `c` of order `order ∈ {8} ∪ {odd primes}` and a
character `χ` of `⟨z, c⟩` with `χ(z) = -1`, `χ(c) = ω`. -/
theorem wall_two {Γ : Type} [Group Γ] [Finite Γ] (a b c : Γ) (hz : ⁅a, b⁆ ∈ Subgroup.center Γ)
    (hord : orderOf ⁅a, b⁆ = 2) (A : Subgroup Γ) [Fintype A]
    (hA : A = Subgroup.closure {⁅a, b⁆, c}) (chi : A →* ℂˣ) (hzA : ⁅a, b⁆ ∈ A) (hcA : c ∈ A)
    (hchiz : ((chi ⟨⁅a, b⁆, hzA⟩ : ℂˣ) : ℂ) = -1) (ω : ℂ)
    (hchic : ((chi ⟨c, hcA⟩ : ℂˣ) : ℂ) = ω) {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    ∑ g : A, ((chi g : ℂˣ) : ℂ) * (wordCount (wallTwoWord H k a b c) (g : Γ) : ℂ) =
      ∑ x : Fin n → Bool, ∏ j : Fin m,
        ((1 + ω) ^ (4 * k) +
          (-1) ^ ((x (H j).1).toNat + (x (H j).2).toNat) * (1 - ω) ^ (4 * k)) := by
  apply wall_two_proved <;> assumption

/-- Theorem 1.3(a), Case 2: with `ω = e^{2πi/m}`, `m = 8` or an odd prime, the two weights do not vanish and the
points `β_k` of the interpolation are real and distinct for `k ≥ 1`. -/
theorem wall_two_points (m : ℕ) (hm : m = 8 ∨ m.Prime ∧ Odd m) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    let plus : ℕ → ℂ := fun k => (1 + ω) ^ (4 * k) + (1 - ω) ^ (4 * k)
    let minus : ℕ → ℂ := fun k => (1 + ω) ^ (4 * k) - (1 - ω) ^ (4 * k)
    (∀ k : ℕ, 1 ≤ k → minus k ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → (plus k / minus k).im = 0) ∧
      Set.InjOn (fun k => plus k / minus k) {k : ℕ | 1 ≤ k} := by
  apply wall_two_points_proved
  assumption

/-- Theorem 1.3(a), Case 2: the character exists. -/
theorem wall_two_character {Γ : Type} [Group Γ] [Finite Γ] (a b c : Γ)
    (hz : ⁅a, b⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅a, b⁆ = 2)
    (hc : orderOf c = 8 ∨ (orderOf c).Prime ∧ Odd (orderOf c)) :
    ∃ chi : Subgroup.closure ({⁅a, b⁆, c} : Set Γ) →* ℂˣ,
      ((chi ⟨⁅a, b⁆, Subgroup.subset_closure (Set.mem_insert _ _)⟩ : ℂˣ) : ℂ) = -1 ∧
      ((chi ⟨c, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ : ℂˣ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / orderOf c) := by
  apply wall_two_character_proved <;> assumption

/-- Theorem 1.3(a), Case 3: `#M_1 - #M_z = 2^{m_H} #IS(H)`. -/
theorem wall_three {Γ : Type} [Group Γ] [Finite Γ] (a b c : Γ)
    (hz : ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅⁅a, b⁆, c⁆ = 2)
    {n m : ℕ} (H : EdgeList n m) :
    (wordCount (wallThreeWord H a b c) 1 : ℤ) -
        wordCount (wallThreeWord H a b c) ⁅⁅a, b⁆, c⁆ = 2 ^ m * indepCount H := by
  apply wall_three_proved <;> assumption

/-- Theorem 1.3(c): `O_10` has exactly the three matchings, and four edges lie in `M_1` alone. -/
theorem thm_1_3_c_o10 : o10Gadget.IsValid O10.matching := by
  apply thm_1_3_c_o10_proved

/-- Theorem 1.3(c): `O_10` is bipartite. -/
theorem thm_1_3_c_o10_bipartite : o10Gadget.graph.IsBipartite := by
  apply thm_1_3_c_o10_bipartite_proved

/-- Theorem 1.3(c), the reduction: `#M_1 - #M_z` is the Ising sum at `3^k`. -/
theorem thm_1_3_c_ising {Γ : Type} [Group Γ] [Finite Γ] (a b : Γ)
    (hz : ⁅a, b⁆ ∈ Subgroup.center Γ) (hord : orderOf ⁅a, b⁆ = 2)
    {n m : ℕ} (H : EdgeList n m) (k : ℕ) :
    (wordCount (o10Word H k a b) 1 : ℤ) - wordCount (o10Word H k a b) ⁅a, b⁆ =
      ∑ x : Fin n → Bool, ((3 : ℤ) ^ k) ^ monoCount H x := by
  apply thm_1_3_c_ising_proved <;> assumption

/-- Theorem 1.3(c): the reduction on the printed graph: one copy of `O_10` per copy variable and one
even cycle per vertex variable. The built graph is bipartite, of maximum degree 3, and counts the
word. -/
theorem thm_1_3_c_graph {Γ : Type} [Group Γ] (a b : Γ) {n m : ℕ} (H : EdgeList n m) (k : ℕ)
    (g : Γ) :
    let W := o10Word H k a b
    let G : ∀ j, Gadget (twoThen (Fin n) (Fin m × Fin k) 3 j) := fun
      | .inl v => thetaGadget 2 (max 1 (occurrences W (.inl v)).length) (le_max_left _ _)
      | .inr _ => o10Gadget
    letI := Compile.edgeOrder G W
    matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g ∧
      (Compile.graph G W).IsBipartite ∧
      ∀ v : Compile.Vertex G W, {e : Compile.Edge G W | v ∈ (Compile.graph G W).ends e}.ncard ≤ 3 := by
  apply thm_1_3_c_graph_proved

/-- Theorem 1.3(c): appending a disjoint copy of `O_10` with all labels `1` multiplies every count
by 3. -/
theorem thm_1_3_c_append_o10 {V E Γ : Type} [Fintype E] [LinearOrder E] [Monoid Γ]
    (G : OEGraph V E) (w : E → Γ) (g : Γ) [LinearOrder (E ⊕ o10Gadget.E)]
    (horder : ∀ e f : E, (Sum.inl e : E ⊕ o10Gadget.E) < Sum.inl f ↔ e < f) :
    matchCount (G.disjointSum o10Gadget.graph) (Sum.elim w fun _ => 1) g =
      3 * matchCount G w g := by
  apply thm_1_3_c_append_o10_proved
  assumption

/-! ## Section 2: abelian groups and the Pfaffian formula -/

/-- Section 2.1: for an abelian group the ordered product does not depend on the edge order. -/
theorem sec_2_1_abelian_product {Γ E : Type} [CommGroup Γ] [LinearOrder E] (w : E → Γ)
    (M : Finset E) : ordProd w M = ∏ e ∈ M, w e := by
  apply sec_2_1_abelian_product_proved

/-- Section 2.1: the character formula, over any field that has enough roots of unity and in
which `|Γ|` is not zero. -/
theorem sec_2_1_characters {Γ V E F : Type} [CommGroup Γ] [Fintype Γ] [Fintype E]
    [LinearOrder E] [Field F] [HasEnoughRootsOfUnity F (Monoid.exponent Γ)]
    (hF : (Fintype.card Γ : F) ≠ 0) [Fintype (Γ →* Fˣ)] (G : OEGraph V E) (w : E → Γ) (g : Γ) :
    (Fintype.card Γ : F) * (matchCount G w g : F) =
      ∑ chi : Γ →* Fˣ, ((chi g⁻¹ : Fˣ) : F) * haf G (fun e => ((chi (w e) : Fˣ) : F)) := by
  apply sec_2_1_characters_proved
  assumption

/-- Sections 2.1 and 2.2, given a Pfaffian orientation: `Pf(K(G; w)) = ε Haf(G; w)` over every
commutative ring. -/
theorem sec_2_pfaffian {k : ℕ} {E R : Type} [Fintype E] [CommRing R]
    (G : OEGraph (Fin (2 * k)) E) (orient : E → ℤˣ) (ε : ℤˣ)
    (h : IsPfaffianOrientationFor G orient ε) (w : E → R) :
    pfaffian (signedMatrix G orient w) = (((ε : ℤˣ) : ℤ) : R) * haf G w := by
  apply sec_2_pfaffian_proved
  assumption

/-! ## Lemma 3.1, first half -/

/-- Lemma 3.1: every clause of the translation has three different variables. -/
theorem lem_3_1_clauses_distinct {n g : ℕ} (C : Circuit n g) :
    ∀ c ∈ C.clauses, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 := by
  apply lem_3_1_clauses_distinct_proved

/-- Lemma 3.1: the translation preserves the number of solutions. -/
theorem lem_3_1_parsimonious {n g : ℕ} (C : Circuit n g) :
    C.clauseSatCount = C.satCount := by
  apply lem_3_1_parsimonious_proved

/-! ## Degree at most 2 -/

/-- Section 5.1: in a graph of maximum degree at most 2 there is no perfect matching, or the
perfect matchings are a fixed set of forced edges together with one free choice on each of some
disjoint even cycles. -/
theorem sec_5_1_degree_two {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : OEGraph V E) (hdeg : ∀ v : V, {e : E | v ∈ G.ends e}.ncard ≤ 2) :
    (∀ M, ¬ G.IsPerfectMatching M) ∨
      ∃ (forced : Finset E) (k : ℕ) (len : Fin k → ℕ) (_ : ∀ i, 2 ≤ len i)
        (emb : Cycles.Index len ↪ E), (∀ e ∈ forced, e ∉ Set.range emb) ∧
        ∀ M, G.IsPerfectMatching M ↔
          ∃ y, M = forced ∪ (Cycles.matching len y).map emb := by
  apply sec_5_1_degree_two_proved
  assumption

/-! ## The example groups -/

/-- Section 1.1 and Table 1: `S_3 ∈ C_3`, not abelian, not nilpotent. -/
theorem ex_s3 : InCp (Equiv.Perm (Fin 3)) 3 ∧ ¬ IsAbelianGroup (Equiv.Perm (Fin 3)) ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  apply ex_s3_proved

/-- Section 1.1 and Table 1: `A_4 ∈ C_2`, not abelian, not nilpotent. -/
theorem ex_a4 : InCp (alternatingGroup (Fin 4)) 2 ∧
    ¬ IsAbelianGroup (alternatingGroup (Fin 4)) ∧
    ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := by
  apply ex_a4_proved

/-- Section 1.1 and Table 1: `SL(2,3) ∈ C_2`, not abelian, not nilpotent. -/
theorem ex_sl23 : InCp (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) 2 ∧
    ¬ IsAbelianGroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    ¬ Group.IsNilpotent (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  apply ex_sl23_proved

/-- Figure 4, strictness: `S_3 × A_4` is nilpotent-by-abelian (it is in no `C_p`), `S_4` is
solvable but not nilpotent-by-abelian, `A_5` is not solvable. -/
theorem fig_4_strict :
    (∃ N : Subgroup (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)), N.Normal ∧
        Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      (Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
        ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), N.Normal ∧ Group.IsNilpotent N ∧
          commutator _ ≤ N) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  apply fig_4_strict_proved

/-- A witness that the hypothesis of the Pfaffian formula can be met: a single edge. -/
theorem sec_2_pfaffian_witness :
    let edge : OEGraph (Fin (2 * 1)) Unit :=
      { ends := fun _ => s(0, 1)
        ends_injective := fun _ _ _ => rfl
        ends_not_isDiag := fun _ => by decide }
    IsPfaffianOrientationFor edge (fun _ => 1) 1 := by
  apply sec_2_pfaffian_witness_proved

/-- Section 1.1: `D_{2 p^a} ∈ C_p` for `p` odd. -/
theorem ex_dihedral_odd (p a : ℕ) (hp : p.Prime) (hodd : Odd p) :
    InCp (DihedralGroup (p ^ a)) p := by
  apply ex_dihedral_odd_proved <;> assumption

/-- Table 1: `D_8` and `Q_8` are in `Q_4`, not abelian. -/
theorem ex_d8_q8 :
    (InQ4 (DihedralGroup 4) ∧ ¬ IsAbelianGroup (DihedralGroup 4)) ∧
      (InQ4 (QuaternionGroup 2) ∧ ¬ IsAbelianGroup (QuaternionGroup 2)) := by
  apply ex_d8_q8_proved

/-- Table 1: `S_4`, `S_3 × A_4` and `Q_8 × S_3` are in Class III. -/
theorem ex_class_III :
    OutsideAllCp (Equiv.Perm (Fin 4)) ∧
      OutsideAllCp (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) ∧
      OutsideAllCp (QuaternionGroup 2 × Equiv.Perm (Fin 3)) := by
  apply ex_class_III_proved

/-- Table 1 and Figure 4: every non-solvable finite group is in Class III. -/
theorem ex_nonsolvable (Γ : Type) [Group Γ] [Finite Γ] (h : ¬ Group.IsSolvable Γ) :
    OutsideAllCp Γ := by
  apply ex_nonsolvable_proved
  assumption

/-! ## Introduction: further facts -/

/-- Introduction: `F_p[Γ]` modulo its radical is commutative exactly when `Γ ∈ C_p`. -/
theorem sec_1_cp_radical (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) :
    InCp Γ p ↔ ∀ x y : MonoidAlgebra (ZMod p) Γ,
      x * y - y * x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) Γ) := by
  apply sec_1_cp_radical_proved
  assumption

/-- Theorem 1.2: `D_24` and `Dic_6` are in Class III. -/
theorem ex_order_24_class_III :
    OutsideAllCp (DihedralGroup 12) ∧ OutsideAllCp (QuaternionGroup 6) := by
  apply ex_order_24_class_III_proved

/-- Theorem 1.2: `D_24` and `Dic_6` belong to its family with `p = 3`. -/
theorem ex_order_24_family :
    (∀ (Γ : Type) [Group Γ], (Nonempty (Γ ≃* DihedralGroup 12) ∨
        Nonempty (Γ ≃* QuaternionGroup 6)) →
      ∃ P Q : Subgroup Γ, P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 Q ∧ ¬ IsAbelianGroup Q ∧
        commutator Q ≤ Subgroup.center Q ∧ Nat.card (Subgroup.center Q) = 2 ∧
        Subgroup.IsComplement' P Q) := by
  apply ex_order_24_family_proved

/-- Theorem 1.1: 24 is the smallest order of a group in Class III. -/
theorem ex_min_order_class_III (Γ : Type) [Group Γ] [Finite Γ] (h : Nat.card Γ < 24) :
    ¬ OutsideAllCp Γ := by
  apply ex_min_order_class_III_proved
  assumption

/-! ## Table 1 and Theorem 1.2: further example groups -/

/-- Section 1.1 and Table 1: `H_3(F_p)` consists of the unitriangular matrices, has order `p^3`,
is a non-abelian `p`-group and lies in `C_p`. -/
theorem ex_heisenberg (p : ℕ) (hp : p.Prime) :
    (∀ g, g ∈ heisenberg p ↔ g ∈ unitriangular3 (ZMod p)) ∧ Nat.card (heisenberg p) = p ^ 3 ∧
      IsPGroup p (heisenberg p) ∧ ¬ IsAbelianGroup (heisenberg p) ∧ InCp (heisenberg p) p := by
  apply ex_heisenberg_proved
  assumption

/-- Table 1: for `p` odd, `H_3(F_p)` is not in `Q_4`. -/
theorem ex_heisenberg_not_q4 (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ¬ InQ4 (heisenberg p) := by
  apply ex_heisenberg_not_q4_proved <;> assumption

/-- Section 1.1: every extraspecial 2-group is in `Q_4`. -/
theorem ex_extraspecial (Γ : Type) [Group Γ] (h : IsExtraspecialTwo Γ) : InQ4 Γ := by
  apply ex_extraspecial_proved
  assumption

/-- Section 1.1: `Q_8` and `D_8` are extraspecial 2-groups. -/
theorem ex_extraspecial_witness :
    IsExtraspecialTwo (QuaternionGroup 2) ∧ IsExtraspecialTwo (DihedralGroup 4) := by
  apply ex_extraspecial_witness_proved

/-- Section 1.1: every central product of copies of `Q_8`, `D_8` and `Z_4` is in `Q_4`. A central
product is a quotient of the direct product, and every quotient is covered. -/
theorem ex_central_products (ι : Type) [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    (h : ∀ i, Nonempty (G i ≃* QuaternionGroup 2) ∨ Nonempty (G i ≃* DihedralGroup 4) ∨
      Nonempty (G i ≃* Multiplicative (ZMod 4)))
    (N : Subgroup (∀ i, G i)) [N.Normal] : InQ4 ((∀ i, G i) ⧸ N) := by
  apply ex_central_products_proved
  assumption

/-- Theorem 1.2: `Q_8` and `D_8` are subgroups of `GL(2,3)`. -/
theorem ex_q8_d8_gl23 :
    (∃ f : QuaternionGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        Function.Injective f) ∧
      ∃ f : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        Function.Injective f := by
  apply ex_q8_d8_gl23_proved

/-- Theorem 1.2 and Table 1: the groups `Z_3^2 ⋊ Q_8` and `Z_3^2 ⋊ D_8` of order 72, for every
faithful action: they are in Class III, belong to the theorem's family with `p = 3`, have Fitting
length 2 and are not nilpotent-by-abelian. -/
theorem ex_order_72 (Q : Type) [Group Q]
    (hQ : Nonempty (Q ≃* QuaternionGroup 2) ∨ Nonempty (Q ≃* DihedralGroup 4)) :
    (∃ φ : Q →* MulAut Z3Square, Function.Injective φ) ∧
      ∀ φ : Q →* MulAut Z3Square, Function.Injective φ →
        Nat.card (Z3Square ⋊[φ] Q) = 72 ∧ OutsideAllCp (Z3Square ⋊[φ] Q) ∧
        (∃ P R : Subgroup (Z3Square ⋊[φ] Q), P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 R ∧
          ¬ IsAbelianGroup R ∧ commutator R ≤ Subgroup.center R ∧
          Nat.card (Subgroup.center R) = 2 ∧ Subgroup.IsComplement' P R) ∧
        ¬ Group.IsNilpotent (Z3Square ⋊[φ] Q) ∧
        (∃ N : Subgroup (Z3Square ⋊[φ] Q), ∃ _ : N.Normal,
          Group.IsNilpotent N ∧ Group.IsNilpotent ((Z3Square ⋊[φ] Q) ⧸ N)) ∧
        ¬ ∃ N : Subgroup (Z3Square ⋊[φ] Q), N.Normal ∧ Group.IsNilpotent N ∧
          commutator (Z3Square ⋊[φ] Q) ≤ N := by
  apply ex_order_72_proved
  assumption

/-- Theorem 1.2: a group of the theorem's family in which `Q` acts faithfully on `P`, or which is
not nilpotent-by-abelian, has order at least 72. -/
theorem ex_order_72_smallest (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (P Q : Subgroup Γ) (hPn : P.Normal) (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hQna : ¬ IsAbelianGroup Q) (hQc : commutator Q ≤ Subgroup.center Q)
    (hZ : Nat.card (Subgroup.center Q) = 2) (hPQ : Subgroup.IsComplement' P Q)
    (h : (∀ q ∈ Q, (∀ x ∈ P, q * x * q⁻¹ = x) → q = 1) ∨
      ¬ ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N) :
    72 ≤ Nat.card Γ := by
  apply ex_order_72_smallest_proved <;> assumption

/-- Theorem 1.2: in the theorem's family, `Q` acts faithfully on `P` exactly when the group is not
nilpotent-by-abelian. -/
theorem ex_order_72_faithful_iff (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (P Q : Subgroup Γ) (hPn : P.Normal) (hP : IsPGroup p P) (hQ : IsPGroup 2 Q)
    (hQna : ¬ IsAbelianGroup Q) (hQc : commutator Q ≤ Subgroup.center Q)
    (hZ : Nat.card (Subgroup.center Q) = 2) (hPQ : Subgroup.IsComplement' P Q) :
    (∀ q ∈ Q, (∀ x ∈ P, q * x * q⁻¹ = x) → q = 1) ↔
      ¬ ∃ N : Subgroup Γ, N.Normal ∧ Group.IsNilpotent N ∧ commutator Γ ≤ N := by
  apply ex_order_72_faithful_iff_proved <;> assumption

/-- Table 1: `D_24`, `Dic_6` and `Q_8 × S_3` are nilpotent-by-abelian. -/
theorem ex_nilpotent_by_abelian :
    (∃ N : Subgroup (DihedralGroup 12), N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      (∃ N : Subgroup (QuaternionGroup 6), N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      ∃ N : Subgroup (QuaternionGroup 2 × Equiv.Perm (Fin 3)),
        N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N := by
  apply ex_nilpotent_by_abelian_proved

/-- Table 1: `S_4` has Fitting length 3: it has a normal series with three nilpotent factors and
none with two. -/
theorem ex_fitting_s4 :
    (∃ N M : Subgroup (Equiv.Perm (Fin 4)), ∃ _ : N.Normal, ∃ _ : M.Normal, N ≤ M ∧
        Group.IsNilpotent N ∧ Group.IsNilpotent (M ⧸ N.subgroupOf M) ∧
        Group.IsNilpotent (Equiv.Perm (Fin 4) ⧸ M)) ∧
      ¬ ∃ N : Subgroup (Equiv.Perm (Fin 4)), ∃ _ : N.Normal,
        Group.IsNilpotent N ∧ Group.IsNilpotent (Equiv.Perm (Fin 4) ⧸ N) := by
  apply ex_fitting_s4_proved

/-- Table 1 and Figure 4: `PSL(2,F)` for a finite field with at least four elements is not
solvable and is in Class III. -/
theorem ex_psl2 (F : Type) [Field F] [Finite F] (hF : 4 ≤ Nat.card F) :
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∧
      OutsideAllCp (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  apply ex_psl2_proved
  assumption

/-- Figure 4: `PSL(3,3)` is not solvable and is in Class III. -/
theorem ex_psl33 :
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) ∧
      OutsideAllCp (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 3)) := by
  apply ex_psl33_proved

/-! ## Section 6 -/

/-- Section 6: `S_4` and `S_3 × A_4` have the sections of Proposition 5.3 both at the prime 2 and
at an odd prime (here 3). -/
theorem sec_6_two_sections :
    (HasFixedPointFreeSection (Equiv.Perm (Fin 4)) 2 ∧
        HasFixedPointFreeSection (Equiv.Perm (Fin 4)) 3) ∧
      HasFixedPointFreeSection (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) 2 ∧
      HasFixedPointFreeSection (Equiv.Perm (Fin 3) × alternatingGroup (Fin 4)) 3 := by
  apply sec_6_two_sections_proved

/-- Section 6: the 5-bit word map onto `S_4`. -/
theorem sec_6_s4_surjective :
    Function.Surjective (fun bits : Fin 5 → Bool =>
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ^ (bits 0).toNat *
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) ^ (bits 1).toNat *
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ (bits 2).toNat *
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ (bits 3).toNat *
      (Equiv.swap (0 : Fin 4) 1) ^ (bits 4).toNat) := by
  apply sec_6_s4_surjective_proved

/-! ## Theorem 1.2: the two groups of order 24 -/

/-- Theorem 1.2: `D_24` is a semidirect product of `Z_3` by `D_8`, and `Dic_6` one of `Z_3` by
`Q_8`; neither action is faithful. (`DihedralGroup 12` has order 24 and `DihedralGroup 4` order 8;
`QuaternionGroup 6` is `Dic_6` and `QuaternionGroup 2` is `Q_8`.) -/
theorem thm_1_2_order_24_complements :
    (∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)), ¬ Function.Injective φ ∧
        Nonempty (DihedralGroup 12 ≃* Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4)) ∧
      ∃ ψ : QuaternionGroup 2 →* MulAut (Multiplicative (ZMod 3)), ¬ Function.Injective ψ ∧
        Nonempty (QuaternionGroup 6 ≃* Multiplicative (ZMod 3) ⋊[ψ] QuaternionGroup 2) := by
  apply thm_1_2_order_24_complements_proved

/-- Theorem 1.2: in the semidirect product description of `D_24` the kernel of the action of `D_8`
is `Z_4`. -/
theorem thm_1_2_order_24_kernel :
    ∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)),
      Nonempty (φ.ker ≃* Multiplicative (ZMod 4)) ∧
      Nonempty (DihedralGroup 12 ≃* Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4) := by
  apply thm_1_2_order_24_kernel_proved

/-- Theorem 1.2: the third group. There is an action of `D_8` on `Z_3` with kernel `Z_2^2` whose
semidirect product is also a semidirect product of `Z_6 × Z_2` by `Z_2`. That group is in Class III,
is nilpotent-by-abelian, belongs to the family of the theorem with `p = 3`, and is isomorphic to
neither `D_24` nor `Dic_6`, which are not isomorphic to each other. -/
theorem thm_1_2_order_24_third :
    (∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)),
      Nonempty (φ.ker ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      (∃ θ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 6 × ZMod 2)),
        Nonempty (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4 ≃*
          Multiplicative (ZMod 6 × ZMod 2) ⋊[θ] Multiplicative (ZMod 2))) ∧
      OutsideAllCp (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4) ∧
      (∃ N : Subgroup (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4),
        N.Normal ∧ Group.IsNilpotent N ∧ commutator _ ≤ N) ∧
      (∀ (Γ : Type) [Group Γ], Nonempty (Γ ≃* Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4) →
        ∃ P Q : Subgroup Γ, P.Normal ∧ IsPGroup 3 P ∧ IsPGroup 2 Q ∧ ¬ IsAbelianGroup Q ∧
          commutator Q ≤ Subgroup.center Q ∧ Nat.card (Subgroup.center Q) = 2 ∧
          Subgroup.IsComplement' P Q) ∧
      ¬ Nonempty (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4 ≃* DihedralGroup 12) ∧
      ¬ Nonempty (Multiplicative (ZMod 3) ⋊[φ] DihedralGroup 4 ≃* QuaternionGroup 6)) ∧
    ¬ Nonempty (DihedralGroup 12 ≃* QuaternionGroup 6) := by
  apply thm_1_2_order_24_third_proved

/-! ## Programs and disjoint even cycles -/

/-- Introduction and Discussion: on disjoint unions of even cycles the model is that of programs
over `Γ`, words whose letters each read one Boolean variable. First half: every program has a
2-regular bipartite graph with the same counts. Second half: every labelled disjoint union of even
cycles, under every order of its edges, has a program with the same counts and one letter for each
edge. -/
theorem sec_1_programs {Γ : Type} [Monoid Γ] :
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
  apply sec_1_programs_proved

/-! ## Remark 1.7 of the expanded version -/

/-- Remark 1.7 (expanded version): a word compiles onto theta graphs whose paths have length
`2d+3`, `d` the number of occurrences of the variable; the `t`-th occurrence sits on edge `2t+2`
of the chosen path. The built graph is bipartite and has the same counts as the word. -/
theorem rem_1_7_theta {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Γ : Type} [Monoid Γ]
    (W : List (Letter ι n Γ)) :
    let G : ∀ j, Gadget (n j) := fun j => longThetaGadget (n j) (occurrences W j).length
    letI := Compile.edgeOrder G W
    (Compile.graph G W).IsBipartite ∧
      ∀ g : Γ, matchCount (Compile.graph G W) (Compile.label G W) g = wordCount W g := by
  apply rem_1_7_theta_proved

end GroupMatching
