/-
The degree-two decomposition into forced edges and independent binary choices.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.AbelianFormulaComponents

@[expose] public section

namespace GroupMatching
namespace DegreeTwo

variable {V E : Type} {G : OEGraph V E} [Fintype V] [Fintype E] [DecidableEq E]
variable (deg : ∀ v : V, {e : E | v ∈ G.ends e}.ncard ≤ 2)

private def bit {n : ℕ} (j : Fin (2*n)) : Bool := decide (j.val % 2 = 1)
private def half {n : ℕ} (j : Fin (2*n)) : Fin n := ⟨j.val/2, by omega⟩
private def slot {n : ℕ} (u : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨2*u.val + (if b then 1 else 0),by cases b <;> simp <;> omega⟩

@[simp] private lemma half_slot {n : ℕ} (u : Fin n) (b : Bool) : half (slot u b) = u := by
  apply Fin.ext
  cases b <;> simp [half,slot] <;> omega

@[simp] private lemma bit_slot {n : ℕ} (u : Fin n) (b : Bool) : bit (slot u b) = b := by
  cases b <;> simp [bit,slot,Nat.add_mod]

private lemma index_ext {n : ℕ} {i j : Fin (2*n)} (hh : half i = half j) (hb : bit i = bit j) : i = j := by
  apply Fin.ext
  have he := congrArg Fin.val hh
  change i.val/2 = j.val/2 at he
  by_cases h : i.val%2 = 1 <;> simp [bit,h] at hb <;> omega

private lemma cycle_mem {k : ℕ} {len : Fin k → ℕ} (y : Fin k → Bool) (i : Fin k) (j : Fin (2*len i)) :
    (⟨i,j⟩ : Cycles.Index len) ∈ Cycles.matching len y ↔ bit j = y i := by
  cases h : y i <;> simp [Cycles.matching,bit,h] <;> omega

/-- Enumerate the two equal halves of each variable component in alternating slots. -/
private theorem enumeration {A : Finset E} (hA : G.IsPerfectMatching A) {k : ℕ}
    (cls : Fin k → Component G) (hinj : Function.Injective cls)
    (act : ∀ i, Active deg hA (cls i)) :
    let len := fun i => (part A (cls i) false).card
    ∃ emb : Cycles.Index len ↪ E,
      (∀ i j, component G (emb ⟨i,j⟩) = cls i ∧ (emb ⟨i,j⟩ ∈ A ↔ bit j = false)) ∧
      ∀ i e, component G e = cls i → ∃ j, emb ⟨i,j⟩ = e := by
  classical
  intro len
  let enum (i : Fin k) (b : Bool) : Fin (len i) ≃ (part A (cls i) b) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      cases b
      · rfl
      · exact part_cards deg hA (act i))).symm
  let value (i : Fin k) (b : Bool) (u : Fin (len i)) : E := enum i b u
  let f (s : Cycles.Index len) : E := value s.1 (bit s.2) (half s.2)
  have spec (i : Fin k) (j : Fin (2*len i)) :
      component G (f ⟨i,j⟩) = cls i ∧ (f ⟨i,j⟩ ∈ A ↔ bit j = false) := by
    have hm := (mem_part _ _ _ _).mp (enum i (bit j) (half j)).2
    refine ⟨hm.1,?_⟩
    have hh := hm.2
    change (if bit j then f ⟨i,j⟩ ∉ A else f ⟨i,j⟩ ∈ A) at hh
    cases hb : bit j <;> simp_all
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := hinj (((spec i x).1.symm.trans (congrArg (component G) he)).trans (spec j y).1)
    have hb : bit x = bit y := by
      have hx := (spec i x).2
      have hy := (spec i y).2
      rw [he] at hx
      have uniqueBit (a b : Bool) (h : a = false ↔ b = false) : a = b := by
        cases a <;> cases b <;> simp_all
      exact uniqueBit _ _ (hx.symm.trans hy)
    have hh : half x = half y := by
      apply (enum i (bit y)).injective
      apply Subtype.ext
      change (enum i (bit x) (half x) : E) = (enum i (bit y) (half y) : E) at he
      rwa [hb] at he
    exact congrArg (Sigma.mk i) (index_ext hh hb)
  refine ⟨⟨f,hf⟩,spec,?_⟩
  intro i e hc
  let b := decide (e ∉ A)
  have hm : e ∈ part A (cls i) b := by
    by_cases h : e ∈ A <;> simp [b,h,hc]
  let u := (enum i b).symm ⟨e,hm⟩
  refine ⟨slot u b,?_⟩
  change value i (bit (slot u b)) (half (slot u b)) = e
  rw [bit_slot,half_slot]
  exact congrArg Subtype.val ((enum i b).apply_symm_apply ⟨e,hm⟩)

include deg in
/-- A fixed matching gives one parity on each variable component. All choices
of the other parity are independent, since edges meeting at a vertex are in the
same component. -/
theorem decomposition {A : Finset E} (hA : G.IsPerfectMatching A) :
    ∃ (forced : Finset E) (k : ℕ) (len : Fin k → ℕ) (_ : ∀ i, 2 ≤ len i)
      (emb : Cycles.Index len ↪ E), (∀ e ∈ forced, e ∉ Set.range emb) ∧
      ∀ M, G.IsPerfectMatching M ↔ ∃ y, M = forced ∪ (Cycles.matching len y).map emb := by
  classical
  let C := {c : Component G // Active deg hA c}
  letI : Fintype C := Fintype.ofFinite _
  let k := Fintype.card C
  let index : Fin k ≃ C := (Fintype.equivFin C).symm
  let cls (i : Fin k) : Component G := (index i).val
  have inj : Function.Injective cls := Subtype.val_injective.comp index.injective
  have act (i : Fin k) : Active deg hA (cls i) := (index i).property
  let len (i : Fin k) := (part A (cls i) false).card
  obtain ⟨emb, spec, onto⟩ := enumeration deg hA cls inj act
  let forced := A.filter fun e => ¬ Active deg hA (component G e)
  let choice (y : Fin k → Bool) := forced ∪ (Cycles.matching len y).map emb
  have active_mem (y : Fin k → Bool) (i : Fin k) {e : E} (he : component G e = cls i) :
      e ∈ choice y ↔ (if y i then e ∉ A else e ∈ A) := by
    obtain ⟨j,rfl⟩ := onto i e he
    have hd := (spec i j).2
    have hforced : emb ⟨i,j⟩ ∉ forced := by simp [forced,(spec i j).1,act]
    rw [show choice y = forced ∪ (Cycles.matching len y).map emb from rfl,
      Finset.mem_union, or_iff_right hforced, Finset.mem_map', cycle_mem]
    cases hy : y i <;> cases hb : bit j <;> simp_all
  have fixed_mem (y : Fin k → Bool) {e : E} (ha : ¬ Active deg hA (component G e)) :
      e ∈ choice y ↔ e ∈ A := by
    have hno : e ∉ (Cycles.matching len y).map emb := by
      rintro he
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp he
      exact ha ((spec i j).1.symm ▸ act i)
    simp [choice,forced,ha,hno]
  refine ⟨forced,k,len,fun i => part_lower_bound deg hA (act i),emb,?_,?_⟩
  · rintro e he ⟨⟨i,j⟩,rfl⟩
    exact (Finset.mem_filter.mp he).2 ((spec i j).1.symm ▸ act i)
  intro M
  constructor
  · intro hM
    let y (i : Fin k) := decide (¬ Agree deg hA hM (cls i))
    refine ⟨y,?_⟩
    change M = choice y
    ext e
    by_cases ha : Active deg hA (component G e)
    · obtain ⟨i,hi⟩ := index.surjective (⟨_,ha⟩ : C)
      have he : component G e = cls i := (congrArg Subtype.val hi).symm
      rw [active_mem y i he]
      by_cases hag : Agree deg hA hM (cls i)
      · have hmem : e ∈ A ↔ e ∈ M := (agree_edge deg hA hM e).mp (he.symm ▸ hag)
        simp [y,hag,hmem]
      · simp [y,hag,complement_on deg hA hM hag he]
    · rw [fixed_mem y ha]
      have hag : Agree deg hA hM (component G e) := by
        by_contra hn
        exact ha ⟨M,hM,hn⟩
      exact ((agree_edge deg hA hM e).mp hag).symm
  · rintro ⟨y,rfl⟩
    change G.IsPerfectMatching (choice y)
    apply assemble hA
    intro c
    by_cases ha : Active deg hA c
    · obtain ⟨i,hi⟩ := index.surjective (⟨c,ha⟩ : C)
      have hc : c = cls i := (congrArg Subtype.val hi).symm
      cases hy : y i
      · refine ⟨A,hA,fun e he => ?_⟩
        simpa only [hy, Bool.false_eq_true, if_false] using active_mem y i (he.trans hc)
      · obtain ⟨B,hB,hd⟩ := ha
        refine ⟨B,hB,fun e he => ?_⟩
        rw [active_mem y i (he.trans hc),hy]
        exact (complement_on deg hA hB hd he).symm
    · exact ⟨A,hA,fun e he => fixed_mem y (he.symm ▸ ha)⟩

end DegreeTwo

theorem sec_5_1_degree_two_proved {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : OEGraph V E) (hdeg : ∀ v : V, {e : E | v ∈ G.ends e}.ncard ≤ 2) :
    (∀ M, ¬ G.IsPerfectMatching M) ∨
      ∃ (forced : Finset E) (k : ℕ) (len : Fin k → ℕ) (_ : ∀ i, 2 ≤ len i)
        (emb : Cycles.Index len ↪ E), (∀ e ∈ forced, e ∉ Set.range emb) ∧
        ∀ M, G.IsPerfectMatching M ↔
          ∃ y, M = forced ∪ (Cycles.matching len y).map emb := by
  classical
  by_cases h : ∃ A, G.IsPerfectMatching A
  · exact Or.inr (DegreeTwo.decomposition hdeg h.choose_spec)
  · exact Or.inl fun M hM => h ⟨M,hM⟩

end GroupMatching
