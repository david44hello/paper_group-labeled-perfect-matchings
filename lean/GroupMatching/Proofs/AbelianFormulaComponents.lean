/-
Componentwise choices of perfect matchings in graphs of degree at most two.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.AbelianFormulaPairings
public import GroupMatching.Defs.Algebra

@[expose] public section

namespace GroupMatching
namespace DegreeTwo

variable {V E : Type} (G : OEGraph V E)

/-- Components of edges under the relation of sharing an endpoint. -/
def Adj (a b : E) : Prop := ∃ v, v ∈ G.ends a ∧ v ∈ G.ends b

abbrev Component := Quot (Adj G)
def component (e : E) : Component G := Quot.mk _ e

instance [Finite E] : Finite (Component G) := Finite.of_surjective _ (Quot.mk_surjective (r := Adj G))

variable {G}

theorem same_component {a b : E} {v : V} (ha : v ∈ G.ends a) (hb : v ∈ G.ends b) :
    component G a = component G b := Quot.sound ⟨v,ha,hb⟩

variable [Fintype E] [DecidableEq E]
variable (deg : ∀ v : V, {e : E | v ∈ G.ends e}.ncard ≤ 2)

include deg in
private theorem other_edge {M : Finset E} (hM : G.IsPerfectMatching M)
    {a b : E} (hne : a ≠ b) {v : V} (ha : v ∈ G.ends a) (hb : v ∈ G.ends b) :
    a ∈ M ↔ b ∉ M := by
  obtain ⟨f,⟨hf,hv⟩,hu⟩ := hM v
  have cases : f = a ∨ f = b := by
    by_contra! hn
    exact (deg v).not_gt ((Set.two_lt_ncard_iff (Set.toFinite _)).mpr ⟨f,a,b,hv,ha,hb,hn.1,hn.2,hne⟩)
  constructor
  · intro h₁ h₂
    exact hne ((hu a ⟨h₁,ha⟩).trans (hu b ⟨h₂,hb⟩).symm)
  · intro h₂
    rcases cases with rfl | rfl
    · exact hf
    · exact False.elim (h₂ hf)

include deg in
/-- Two perfect matchings agree on a whole component or differ on every edge of it. -/
def Agree {A B : Finset E} (hA : G.IsPerfectMatching A) (hB : G.IsPerfectMatching B) :
    Component G → Prop := Quot.lift (fun e => e ∈ A ↔ e ∈ B) (by
  rintro a b ⟨v,ha,hb⟩
  by_cases he : a = b
  · rw [he]
  · apply propext
    rw [other_edge deg hA he ha hb, other_edge deg hB he ha hb]
    tauto)

@[simp] theorem agree_edge {A B : Finset E} (hA : G.IsPerfectMatching A) (hB : G.IsPerfectMatching B)
    (e : E) : Agree deg hA hB (component G e) ↔ (e ∈ A ↔ e ∈ B) := Iff.rfl

def Active {A : Finset E} (hA : G.IsPerfectMatching A) (c : Component G) :=
  ∃ B, ∃ hB : G.IsPerfectMatching B, ¬ Agree deg hA hB c

/-- A componentwise selection of complete matchings is itself complete. -/
theorem assemble {A : Finset E} (hA : G.IsPerfectMatching A) {M : Finset E}
    (h : ∀ c : Component G, ∃ B, G.IsPerfectMatching B ∧
      ∀ e, component G e = c → (e ∈ M ↔ e ∈ B)) : G.IsPerfectMatching M := by
  intro v
  obtain ⟨a,⟨_,ha⟩,_⟩ := hA v
  obtain ⟨B,hB,hc⟩ := h (component G a)
  obtain ⟨e,⟨he,hv⟩,hu⟩ := hB v
  refine ⟨e, ⟨(hc e (same_component hv ha)).2 he,hv⟩, ?_⟩
  intro f hf
  exact hu _ ⟨(hc f (same_component hf.2 ha)).1 hf.1,hf.2⟩

open Classical in
noncomputable def part (A : Finset E) (c : Component G) (b : Bool) : Finset E :=
  Finset.univ.filter fun e => component G e = c ∧ (if b then e ∉ A else e ∈ A)

@[simp] theorem mem_part (A : Finset E) (c : Component G) (b : Bool) (e : E) :
    e ∈ part A c b ↔ component G e = c ∧ (if b then e ∉ A else e ∈ A) := by
  classical
  simp [part]

theorem complement_on {A B : Finset E} (hA : G.IsPerfectMatching A) (hB : G.IsPerfectMatching B)
    {c : Component G} (hne : ¬ Agree deg hA hB c) {e : E} (he : component G e = c) :
    e ∈ B ↔ e ∉ A := by
  subst c
  rw [agree_edge] at hne
  tauto

variable [Fintype V]

private theorem equal_size {A B : Finset E} (hA : G.IsPerfectMatching A) (hB : G.IsPerfectMatching B) :
    A.card = B.card := by
  classical
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have ha := Fintype.card_congr (PairingCount.matchedVertices hA)
  have hb := Fintype.card_congr (PairingCount.matchedVertices hB)
  simp at ha hb
  omega

theorem part_cards {A : Finset E} (hA : G.IsPerfectMatching A) {c : Component G}
    (hc : Active deg hA c) : (part A c true).card = (part A c false).card := by
  classical
  obtain ⟨B,hB,hd⟩ := hc
  let outside := A.filter fun e => component G e ≠ c
  let changed := part A c true ∪ outside
  have hm : G.IsPerfectMatching changed := by
    apply assemble hA
    intro t
    by_cases ht : t = c
    · subst t
      refine ⟨B,hB,fun e he => ?_⟩
      simp [changed,outside,he,complement_on deg hA hB hd he]
    · refine ⟨A,hA,fun e he => ?_⟩
      simp [changed,outside,he,ht]
  have ds (b : Bool) : Disjoint (part A c b) outside := by
    apply Finset.disjoint_left.mpr
    intro e he hout
    exact (Finset.mem_filter.mp hout).2 ((mem_part _ _ _ _).mp he).1
  have old : A = part A c false ∪ outside := by
    ext e
    by_cases he : component G e = c <;> simp [outside,he]
  have card := equal_size hm hA
  change (part A c true ∪ outside).card = A.card at card
  have hsum := card.trans (congrArg Finset.card old)
  rw [Finset.card_union_of_disjoint (ds true), Finset.card_union_of_disjoint (ds false)] at hsum
  exact Nat.add_right_cancel hsum

theorem part_lower_bound {A : Finset E} (hA : G.IsPerfectMatching A) {c : Component G}
    (hc : Active deg hA c) : 2 ≤ (part A c false).card := by
  classical
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hcard := part_cards deg hA hc
  have nonempty : (part A c true).Nonempty := by
    obtain ⟨e,he⟩ := Quot.mk_surjective c
    change component G e = c at he
    by_cases hm : e ∈ A
    · have hh : e ∈ part A c false := by simp [he,hm]
      exact Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr ⟨e,hh⟩)
    · exact ⟨e,by simp [he,hm]⟩
  obtain ⟨f,hf⟩ := nonempty
  obtain ⟨hfc,hfa⟩ := (mem_part _ _ _ _).mp hf
  have hl : (PairingCount.ends G f).lo ∈ G.ends f := PairingCount.vertex_mem G f 0
  have hr : (PairingCount.ends G f).hi ∈ G.ends f := PairingCount.vertex_mem G f 1
  obtain ⟨a,⟨ha,hal⟩,_⟩ := hA (PairingCount.ends G f).lo
  obtain ⟨b,⟨hb,hbr⟩,_⟩ := hA (PairingCount.ends G f).hi
  have has : a ∈ part A c false := by simp [(same_component hal hl).trans hfc,ha]
  have hbs : b ∈ part A c false := by simp [(same_component hbr hr).trans hfc,hb]
  by_contra! hsmall
  have hab := (Finset.card_le_one_iff.mp (by omega : (part A c false).card ≤ 1)) has hbs
  subst b
  have hes := (Sym2.mem_and_mem_iff (PairingCount.ends G f).lt.ne).mp ⟨hal,hbr⟩
  exact hfa (G.ends_injective (hes.trans (PairingCount.ends G f).pair.symm) ▸ ha)

end DegreeTwo
end GroupMatching
