/-
The Pfaffian expansion for a graph with a Pfaffian orientation.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.AbelianFormulaPairings

@[expose] public section

namespace GroupMatching
namespace PairingCount



variable {k : ℕ} {E : Type} {G : OEGraph (Fin (2*k)) E} {m : OrderedPairing k}

private def Valid (G : OEGraph (Fin (2*k)) E) (m : OrderedPairing k) :=
  ∀ i, ∃ e, G.ends e = s(left m i, right m i)

private noncomputable def rowEdge (h : Valid G m) (i : Fin k) := (h i).choose

private lemma row_spec (h : Valid G m) (i : Fin k) :
    G.ends (rowEdge h i) = s(left m i,right m i) := (h i).choose_spec

private lemma row_injective (h : Valid G m) : Function.Injective (rowEdge h) := by
  intro i j he
  have ha := (end_eq (left_lt m i) (row_spec h i)).1
  have hb := (end_eq (left_lt m j) (row_spec h j)).1
  rw [he] at ha
  exact (left_mono m).injective (ha.symm.trans hb)

open Classical in
private noncomputable def rowSet (h : Valid G m) := Finset.univ.image (rowEdge h)

open Classical in
private lemma row_covers (h : Valid G m) : Covers G m (rowSet h) :=
  fun i => ⟨rowEdge h i, Finset.mem_image_of_mem _ (Finset.mem_univ _), row_spec h i⟩

private lemma row_perfect (h : Valid G m) : G.IsPerfectMatching (rowSet h) := by
  classical
  intro v
  obtain ⟨i,hi,hu⟩ := unique_row m v
  refine ⟨rowEdge h i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (row_spec h i).symm ▸ hi⟩, ?_⟩
  rintro e ⟨he,hv⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  rw [row_spec] at hv
  exact congrArg (rowEdge h) (hu j hv)

private lemma row_eq {M : Finset E} (hM : G.IsPerfectMatching M)
    (hm : Covers G m M) (h : Valid G m) : rowSet h = M := by
  classical
  have sub : rowSet h ⊆ M := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f,hf,hs⟩ := hm i
    exact G.ends_injective ((row_spec h i).trans hs.symm) ▸ hf
  apply Finset.Subset.antisymm sub
  intro e he
  let v := (ends G e).lo
  obtain ⟨f,⟨hf,hv⟩,_⟩ := row_perfect h v
  have heq := matched_edge_unique hM he (vertex_mem G e 0) (sub hf) hv
  exact heq.symm ▸ hf

private lemma matrix_entry {R : Type} [Fintype E] [CommRing R] (orient : E → ℤˣ) (w : E → R)
    (h : Valid G m) (i : Fin k) :
    signedMatrix G orient w (left m i) (right m i) =
      (((orient (rowEdge h i) : ℤˣ) : ℤ) : R) * w (rowEdge h i) := by
  classical
  unfold signedMatrix
  rw [Finset.sum_eq_single (rowEdge h i)]
  · rw [if_pos (row_spec h i), if_pos (left_lt m i), one_mul]
  · intro b _ hb
    have hne : G.ends b ≠ s(left m i,right m i) := fun he =>
      hb (G.ends_injective (he.trans (row_spec h i).symm))
    simp only [if_neg hne]
  · simp

open Classical in
theorem pfaffian_eq_haf {R : Type} [Fintype E] [CommRing R]
    (G : OEGraph (Fin (2*k)) E) (orient : E → ℤˣ) (ε : ℤˣ)
    (h : IsPfaffianOrientationFor G orient ε) (w : E → R) :
    pfaffian (signedMatrix G orient w) = (((ε : ℤˣ) : ℤ) : R) * haf G w := by
  let K := signedMatrix G orient w
  let term (m : OrderedPairing k) : R :=
    ((Equiv.Perm.sign m.perm : ℤ) : R) * ∏ i, K (left m i) (right m i)
  unfold pfaffian
  simp only [← left_applied, ← right_applied]
  change (∑ m, term m) = _
  let good := Finset.univ.filter (Valid G)
  have reduce : (∑ m ∈ good, term m) = ∑ m, term m := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    have bad : ¬ Valid G m := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    unfold Valid at bad
    push Not at bad
    obtain ⟨i,hi⟩ := bad
    have hz : K (left m i) (right m i) = 0 := by simp [K,signedMatrix,hi]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  rw [← reduce]
  unfold haf
  rw [Finset.mul_sum]
  let valid (m : OrderedPairing k) (hm : m ∈ good) : Valid G m := (Finset.mem_filter.mp hm).2
  refine Finset.sum_bij (fun m hm => rowSet (valid m hm)) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,row_perfect (valid m hm)⟩
  · intro m hm n hn he
    exact pairing_unique (row_perfect (valid n hn)) (he ▸ row_covers (valid m hm)) (row_covers _)
  · intro M hM
    have hperf := (Finset.mem_filter.mp hM).2
    obtain ⟨m,hm⟩ := pairing_exists hperf
    have hg : m ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => by
      obtain ⟨e,_,he⟩ := hm i
      exact ⟨e,he⟩⟩
    exact ⟨m,hg,row_eq hperf hm _⟩
  · intro m hm
    let hv := valid m hm
    let M := rowSet hv
    have weights (f : E → R) : (∏ e ∈ M, f e) = ∏ i, f (rowEdge hv i) :=
      Finset.prod_image (fun i _ j _ he => row_injective hv he)
    have signs := h M (row_perfect hv) m (by
      intro i
      obtain ⟨e,he,hs⟩ := row_covers hv i
      exact ⟨e,he,by simpa only [left_applied,right_applied] using hs⟩)
    have signR := congrArg (Int.castRingHom R) signs
    simp only [map_mul, map_prod] at signR
    change ((Equiv.Perm.sign m.perm : ℤ) : R) * (∏ e ∈ M, (((orient e : ℤˣ) : ℤ) : R)) = _ at signR
    rw [weights] at signR
    change term m = _ * ∏ e ∈ M, w e
    change ((Equiv.Perm.sign m.perm : ℤ) : R) * (∏ i, signedMatrix G orient w (left m i) (right m i)) = _
    simp_rw [matrix_entry orient w hv]
    rw [Finset.prod_mul_distrib, ← mul_assoc, signR, weights]
    rfl

end PairingCount

theorem sec_2_pfaffian_proved {k : ℕ} {E R : Type} [Fintype E] [CommRing R]
    (G : OEGraph (Fin (2 * k)) E) (orient : E → ℤˣ) (ε : ℤˣ)
    (h : IsPfaffianOrientationFor G orient ε) (w : E → R) :
    pfaffian (signedMatrix G orient w) = (((ε : ℤˣ) : ℤ) : R) * haf G w :=
  PairingCount.pfaffian_eq_haf G orient ε h w

end GroupMatching
