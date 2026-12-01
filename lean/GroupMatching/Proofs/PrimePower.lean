/-
The identity behind the prime-power algorithm: the number of perfect matchings with a given ordered
product, over a ring of characteristic `p^e`, is a combination of weighted matching sums of the
unchanged graph.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Matching
public import GroupMatching.Proofs.Indicator

@[expose] public section

namespace GroupMatching

variable {V E : Type} [Fintype E] [LinearOrder E]

omit [Fintype E] in
/-- The product over a sorted set, written along the increasing enumeration of all edges. -/
lemma ordProd_eq_wordProd {Γ : Type*} [Monoid Γ] {m : ℕ} (num : Fin m ≃o E) (w : E → Γ)
    (M : Finset E) :
    ordProd w M = wordProd (fun t => w (num t)) (fun t => decide (num t ∈ M)) := by
  have hsort : M.sort (· ≤ ·) = (List.ofFn num).filter (fun e => decide (e ∈ M)) := by
    have hlt : (List.ofFn num).Pairwise (· < ·) := by
      rw [List.pairwise_ofFn]; exact fun i j h => num.strictMono h
    have hf : ((List.ofFn num).filter (fun e => decide (e ∈ M))).Pairwise (· < ·) := hlt.filter _
    have hset : ((List.ofFn num).filter (fun e => decide (e ∈ M))).toFinset = M := by
      ext e
      rw [List.mem_toFinset, List.mem_filter, List.mem_ofFn, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨⟨num.symm e, num.apply_symm_apply e⟩, h⟩⟩
    conv_lhs => rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) (hf.imp ne_of_lt)).mpr (hf.imp le_of_lt)
  have filt : ∀ L : List E, ((L.filter (fun e => decide (e ∈ M))).map w).prod
      = (L.map fun e => if decide (e ∈ M) then w e else 1).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases ha : a ∈ M
      · simp [ha, ih]
      · simpa [ha] using ih
  unfold ordProd wordProd
  rw [hsort, filt, List.map_ofFn]
  rfl

variable [DecidableEq V]

section Forced

variable {R : Type*} [CommRing R] (G : OEGraph V E)

omit [LinearOrder E] [DecidableEq V] in
/-- Summing the one-variable factors over the perfect matchings gives a weighted matching sum of
the same graph (and zero if the forced edges are not a matching). -/
lemma sum_factors_eq_haf [DecidableEq E] (forced : Finset E) (value : E → R)
    [Decidable (IsMatchingSet G forced)] :
    ∑ M ∈ G.perfectMatchings, ∏ e, (if e ∈ M then value e else if e ∈ forced then 0 else 1)
      = if IsMatchingSet G forced then haf G (forcedWeight G forced value) else 0 := by
  have perf : ∀ M ∈ G.perfectMatchings, G.IsPerfectMatching M := by
    intro M hM
    unfold OEGraph.perfectMatchings at hM
    classical
    exact (Finset.mem_filter.mp hM).2
  have term : ∀ M : Finset E,
      ∏ e, (if e ∈ M then value e else if e ∈ forced then 0 else 1)
        = if forced ⊆ M then ∏ e ∈ M, value e else 0 := by
    intro M
    split_ifs with h
    · rw [← Finset.prod_subset (Finset.subset_univ M)]
      · exact Finset.prod_congr rfl fun e he => ite_eq_left he
      · intro e _ he
        rw [ite_eq_right he, ite_eq_right fun hf => he (h hf)]
    · obtain ⟨f, hf, hfM⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ f) (by rw [ite_eq_right hfM, ite_eq_left hf])
  simp only [term]
  split_ifs with hmatch
  · unfold haf
    refine Finset.sum_congr rfl fun M hM => ?_
    have hperf := perf M hM
    split_ifs with hsub
    · refine Finset.prod_congr rfl fun e he => ?_
      unfold forcedWeight
      rw [ite_eq_right]
      rintro ⟨hnf, f, hf, v, hve, hvf⟩
      have : e = f := (hperf v).unique ⟨he, hve⟩ ⟨hsub hf, hvf⟩
      exact hnf (this ▸ hf)
    · obtain ⟨f, hf, hfM⟩ := Finset.not_subset.mp hsub
      obtain ⟨v, hvf⟩ : ∃ v, v ∈ G.ends f := ⟨_, Sym2.out_fst_mem _⟩
      obtain ⟨e, ⟨he, hve⟩, -⟩ := hperf v
      have hef : e ∉ forced := fun h => hfM (hmatch e h f hf v hve hvf ▸ he)
      refine (Finset.prod_eq_zero he ?_).symm
      unfold forcedWeight
      exact ite_eq_left ⟨hef, f, hf, v, hve, hvf⟩
  · refine Finset.sum_eq_zero fun M hM => ?_
    rw [ite_eq_right]
    intro hsub
    refine hmatch fun e he f hf v hve hvf => ?_
    exact (perf M hM v).unique ⟨hsub he, hve⟩ ⟨hsub hf, hvf⟩

end Forced

section Identity

variable {P A : Type} [Group P] [CommGroup A] (φ : A →* MulAut P) [DecidableEq P]
variable {R : Type} [CommRing R] [Fintype A] [DecidableEq A] [Fintype (A →* Rˣ)]
variable (cs : CharSystem A R) (G : OEGraph V E) {m : ℕ} (num : Fin m ≃o E)
variable (w : E → P ⋊[φ] A) (target : P ⋊[φ] A)

/-- The forced edges of the term `τ`. -/
def forcedEdges (τ : Fin m → Option (A →* Rˣ)) : Finset E :=
  (Finset.univ.filter fun t => (τ t).isSome).image num

/-- The value of the factor of edge `e` when `e` lies in the matching. -/
def edgeValue (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (e : E) : R :=
  termFactor φ (fun t => w (num t)) χ₀ τ (num.symm e) true

omit [Fintype E] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype (A →* Rˣ)] in
lemma isUnit_edgeValue (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (e : E) :
    IsUnit (edgeValue φ num w χ₀ τ e) :=
  isUnit_termFactor_true _ _ _ _ _

open Classical in
omit [DecidableEq V] in
/-- **Prime-power counting identity.** -/
theorem natCast_matchCount_eq_sum_haf :
    (matchCount G w target : R)
      = ∑ χ₀ : A →* Rˣ, ∑ τ : Fin m → Option (A →* Rˣ),
          termCoeff φ cs (fun t => w (num t)) target χ₀ τ *
            if IsMatchingSet G (forcedEdges num τ) then
              haf G (forcedWeight G (forcedEdges num τ) (edgeValue φ num w χ₀ τ))
            else 0 := by
  have hcount : (matchCount G w target : R)
      = ∑ M ∈ G.perfectMatchings, if ordProd w M = target then (1 : R) else 0 := by
    unfold matchCount
    rw [Finset.sum_boole]
    congr
  have hterm : ∀ (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ)) (M : Finset E),
      ∏ r, termFactor φ (fun t => w (num t)) χ₀ τ r (decide (num r ∈ M))
        = ∏ e, (if e ∈ M then edgeValue φ num w χ₀ τ e
            else if e ∈ forcedEdges num τ then 0 else 1) := by
    intro χ₀ τ M
    refine Fintype.prod_equiv num.toEquiv _ _ fun r => ?_
    change _ = if num r ∈ M then edgeValue φ num w χ₀ τ (num r)
      else if num r ∈ forcedEdges num τ then 0 else 1
    have hf : num r ∈ forcedEdges num τ ↔ (τ r).isSome := by
      simp [forcedEdges]
    unfold edgeValue
    rw [OrderIso.symm_apply_apply]
    by_cases h : num r ∈ M
    · rw [ite_eq_left h, decide_eq_true h]
    · rw [ite_eq_right h, decide_eq_false h]
      simp only [hf, termFactor, Bool.false_eq_true, ite_false]
  have hexp : ∀ M : Finset E, (if ordProd w M = target then (1 : R) else 0)
      = ∑ χ₀ : A →* Rˣ, ∑ τ : Fin m → Option (A →* Rˣ),
          termCoeff φ cs (fun t => w (num t)) target χ₀ τ *
            ∏ e, (if e ∈ M then edgeValue φ num w χ₀ τ e
              else if e ∈ forcedEdges num τ then 0 else 1) := by
    intro M
    simp only [← hterm]
    rw [← indicator_eq_sum φ cs (fun t => w (num t)) target, ← ordProd_eq_wordProd num w M]
  rw [hcount]
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum, sum_factors_eq_haf]

omit [Fintype E] [DecidableEq P] in
/-- Terms with `e * |P|` or more forced edges vanish. -/
theorem termCoeff_eq_zero_of_card_forced [Finite P] {p e : ℕ} (hp : p.Prime) (he : (p : R) ^ e = 0)
    (hP : IsPGroup p P) (χ₀ : A →* Rˣ) (τ : Fin m → Option (A →* Rˣ))
    (hτ : e * Nat.card P ≤ (forcedEdges num τ).card) :
    termCoeff φ cs (fun t => w (num t)) target χ₀ τ = 0 := by
  refine termCoeff_eq_zero φ cs _ _ hp he hP χ₀ τ (hτ.trans_eq ?_)
  exact Finset.card_image_of_injective _ num.injective

end Identity

end GroupMatching
