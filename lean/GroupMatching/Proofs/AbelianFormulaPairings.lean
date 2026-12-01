/-
Canonical ordered pairings for perfect matchings.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Pfaffian

@[expose] public section

namespace GroupMatching
namespace PairingCount

variable {V E : Type} [LinearOrder V]

/-- The endpoints in increasing order. -/
structure Ends (G : OEGraph V E) (e : E) where
  lo : V
  hi : V
  lt : lo < hi
  pair : G.ends e = s(lo,hi)

noncomputable def ends (G : OEGraph V E) (e : E) : Ends G e := Classical.choice (by
  have aux (s : Sym2 V) (h : ¬ s.IsDiag) : ∃ a b : V, a < b ∧ s = s(a,b) := by
    induction s using Sym2.inductionOn with
    | _ x y =>
      have hne : x ≠ y := by simpa using h
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨x,y,h,rfl⟩
      · exact ⟨y,x,h,Sym2.eq_swap⟩
  obtain ⟨a,b,h,hab⟩ := aux _ (G.ends_not_isDiag e)
  exact ⟨⟨a,b,h,hab⟩⟩)

theorem end_eq {G : OEGraph V E} {e : E} {a b : V} (h : a < b) (he : G.ends e = s(a,b)) :
    (ends G e).lo = a ∧ (ends G e).hi = b := by
  rcases Sym2.eq_iff.mp ((ends G e).pair.symm.trans he) with h' | ⟨h1,h2⟩
  · exact h'
  · have hh := (ends G e).lt
    rw [h1,h2] at hh
    exact False.elim (lt_asymm h hh)

noncomputable def vertex (G : OEGraph V E) (e : E) (j : Fin 2) : V :=
  if j = 0 then (ends G e).lo else (ends G e).hi

theorem vertex_mem (G : OEGraph V E) (e : E) (j : Fin 2) : vertex G e j ∈ G.ends e := by
  rw [(ends G e).pair, Sym2.mem_iff]
  unfold vertex
  split <;> simp_all

theorem vertex_surj (G : OEGraph V E) {v : V} {e : E} (hv : v ∈ G.ends e) :
    ∃ j, vertex G e j = v := by
  rw [(ends G e).pair, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact ⟨0,by simp [vertex]⟩
  · exact ⟨1,by simp [vertex]⟩

theorem vertex_inj (G : OEGraph V E) (e : E) : Function.Injective (vertex G e) := by
  intro i j h
  have hn := (ends G e).lt.ne
  fin_cases i <;> fin_cases j <;> simp_all [vertex]

theorem matched_edge_unique {G : OEGraph V E} {M : Finset E} (hM : G.IsPerfectMatching M)
    {v : V} {e f : E} (he : e ∈ M) (hv : v ∈ G.ends e) (hf : f ∈ M) (hw : v ∈ G.ends f) :
    e = f := (hM v).unique ⟨he,hv⟩ ⟨hf,hw⟩

noncomputable def matchedVertices {G : OEGraph V E} {M : Finset E} (hM : G.IsPerfectMatching M) :
    M × Fin 2 ≃ V := Equiv.ofBijective (fun t => vertex G t.1 t.2) (by
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ h
    change vertex G e i = vertex G f j at h
    have huv : (e : E) = f := matched_edge_unique hM e.2 (vertex_mem G e i) f.2
      (h.symm ▸ vertex_mem G f j)
    obtain rfl : e = f := Subtype.ext huv
    exact Prod.ext rfl (vertex_inj G e h)
  · intro v
    obtain ⟨e,⟨he,hv⟩,_⟩ := hM v
    obtain ⟨i,hi⟩ := vertex_surj G hv
    exact ⟨(⟨e,he⟩,i),hi⟩)

variable {k : ℕ}

def posEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

def pos (i : Fin k) (j : Fin 2) := posEquiv k (i,j)

@[simp] private theorem pos_zero (i : Fin k) : pos i 0 = ⟨2*i.val, by omega⟩ := by
  apply Fin.ext
  change 0 + 2*i.val = 2*i.val
  omega

@[simp] private theorem pos_one (i : Fin k) : pos i 1 = ⟨2*i.val+1, by omega⟩ := by
  apply Fin.ext
  change 1 + 2*i.val = 2*i.val+1
  omega

def left (m : OrderedPairing k) (i : Fin k) := m.perm (pos i 0)
def right (m : OrderedPairing k) (i : Fin k) := m.perm (pos i 1)

theorem left_lt (m : OrderedPairing k) (i : Fin k) : left m i < right m i := by
  simpa only [left,right,pos_zero,pos_one] using m.pair_lt i

theorem left_mono (m : OrderedPairing k) : StrictMono (left m) := by
  intro i j h
  simpa only [left,pos_zero] using m.fst_mono i j h

def Covers (G : OEGraph (Fin (2*k)) E) (m : OrderedPairing k) (M : Finset E) :=
  ∀ i, ∃ e ∈ M, G.ends e = s(left m i,right m i)

private lemma lower_inj {G : OEGraph (Fin (2*k)) E} {M : Finset E} (hM : G.IsPerfectMatching M) :
    Function.Injective (fun e : M => (ends G e.1).lo) := by
  intro e f h
  apply Subtype.ext
  apply matched_edge_unique hM e.2 (vertex_mem G e 0) f.2
  simpa [vertex, h, (ends G f.1).pair] using vertex_mem G f 0

private theorem matching_card {G : OEGraph (Fin (2*k)) E} {M : Finset E} (hM : G.IsPerfectMatching M) :
    M.card = k := by
  have h := Fintype.card_congr (matchedVertices hM)
  simp at h
  omega

theorem pairing_exists {G : OEGraph (Fin (2*k)) E} {M : Finset E} (hM : G.IsPerfectMatching M) :
    ∃ m : OrderedPairing k, Covers G m M := by
  classical
  let f (e : M) := (ends G e.1).lo
  letI : LinearOrder M := LinearOrder.lift' f (lower_inj hM)
  let sorted := monoEquivOfFin M (by simpa using matching_card hM : Fintype.card M = k)
  let perm := (posEquiv k).symm.trans
    ((sorted.toEquiv.prodCongr (Equiv.refl (Fin 2))).trans (matchedVertices hM))
  have hval (i : Fin k) (j : Fin 2) : perm (pos i j) = vertex G (sorted i) j := by
    change vertex G (sorted (((posEquiv k).symm (posEquiv k (i,j))).1))
      (((posEquiv k).symm (posEquiv k (i,j))).2) = _
    rw [Equiv.symm_apply_apply]
  have hlo (i : Fin k) : perm ⟨2*i.val, by omega⟩ = (ends G (sorted i).1).lo := by
    simpa [vertex] using hval i 0
  have hhi (i : Fin k) : perm ⟨2*i.val+1, by omega⟩ = (ends G (sorted i).1).hi := by
    simpa [vertex] using hval i 1
  let m : OrderedPairing k := ⟨perm, fun i => by rw [hlo,hhi]; exact (ends G _).lt,
    fun i j hij => by rw [hlo,hlo]; exact sorted.strictMono hij⟩
  refine ⟨m, fun i => ⟨sorted i, (sorted i).2, ?_⟩⟩
  change G.ends _ = s(perm (pos i 0), perm (pos i 1))
  rw [pos_zero,pos_one,hlo,hhi]
  exact (ends G _).pair

theorem pairing_unique {G : OEGraph (Fin (2*k)) E} {M : Finset E} (hM : G.IsPerfectMatching M)
    {m n : OrderedPairing k} (hm : Covers G m M) (hn : Covers G n M) : m = n := by
  classical
  let L := M.image (fun e => (ends G e).lo)
  have hcard : L.card = k := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => congrArg Subtype.val
      (lower_inj hM (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) hab)), matching_card hM]
  have sortleft (t : OrderedPairing k) (ht : Covers G t M) :
      left t = L.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique _ _ (left_mono t)
    intro i
    obtain ⟨e,he,hends⟩ := ht i
    exact Finset.mem_image.mpr ⟨e,he,(end_eq (left_lt t i) hends).1⟩
  have hl : left m = left n := (sortleft m hm).trans (sortleft n hn).symm
  have hr (i : Fin k) : right m i = right n i := by
    obtain ⟨e,he,hes⟩ := hm i
    obtain ⟨f,hf,hfs⟩ := hn i
    rw [hl] at hes
    have hef := matched_edge_unique hM he (hes ▸ Sym2.mem_mk_left _ _) hf (hfs ▸ Sym2.mem_mk_left _ _)
    subst f
    exact (end_eq (left_lt m i) (by simpa [hl] using hes)).2.symm.trans (end_eq (left_lt n i) hfs).2
  have hp : m.perm = n.perm := by
    apply Equiv.ext
    intro v
    obtain ⟨⟨i,j⟩,rfl⟩ := (posEquiv k).surjective v
    fin_cases j
    · exact congrFun hl i
    · exact hr i
  cases m; cases n; cases hp; rfl


/-- Each vertex occurs in exactly one row of an ordered pairing. -/
theorem unique_row (m : OrderedPairing k) (v : Fin (2*k)) :
    ∃! i, v ∈ s(left m i, right m i) := by
  obtain ⟨⟨i,j⟩, hj⟩ := ((posEquiv k).trans m.perm).surjective v
  change m.perm (pos i j) = v at hj
  refine ⟨i, ?_, ?_⟩
  · change v ∈ s(left m i, right m i)
    rw [Sym2.mem_iff, ← hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro t ht
    rcases Sym2.mem_iff.mp ht with ht | ht
    · exact (congrArg Prod.fst ((posEquiv k).injective (m.perm.injective (hj.trans ht)))).symm
    · exact (congrArg Prod.fst ((posEquiv k).injective (m.perm.injective (hj.trans ht)))).symm

theorem left_applied (m : OrderedPairing k) (i : Fin k) :
    left m i = m.perm ⟨2*i.val,by omega⟩ := by rw [left,pos_zero]

theorem right_applied (m : OrderedPairing k) (i : Fin k) :
    right m i = m.perm ⟨2*i.val+1,by omega⟩ := by rw [right,pos_one]

end PairingCount
end GroupMatching
