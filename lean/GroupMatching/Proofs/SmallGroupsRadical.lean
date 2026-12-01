/-
Small finite groups and the group classes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Proofs.Classes

@[expose] public section

namespace GroupMatching

open Subgroup
open scoped commutatorElement

private abbrev GroupRing (G : Type) [Group G] (p : ℕ) := MonoidAlgebra (ZMod p) G


private theorem inCp_of_commuting_image {G H : Type} [Group G] [Group H] {p : ℕ}
    (f : G →* H) (hk : IsPGroup p f.ker) (h : ∀ x y, Commute (f x) (f y)) : InCp G p := by
  obtain ⟨S, hs⟩ := hk.exists_le_sylow
  have hd : commutator G ≤ (S : Subgroup G) := by
    apply le_trans _ hs
    refine Subgroup.commutator_le.mpr fun x _ y _ => ?_
    change f ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (h x y)
  refine ⟨S, ⟨fun x hx g => ?_⟩, hd⟩
  change MulAut.conj g x ∈ (S : Subgroup G)
  rw [conj_eq_commutatorElement_mul]
  exact mul_mem (hd (commutator_mem_commutator (mem_top _) (mem_top _))) hx

private instance groupRing_finite {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] :
    Finite (GroupRing G p) :=
  Finite.of_injective (fun a : GroupRing G p => (a.coeff : G → ZMod p))
    (fun _ _ he => MonoidAlgebra.coeff_injective (DFunLike.coe_injective he))


/-- A group element congruent to one modulo a nilpotent ideal has prime-power order
in characteristic that prime. -/
private theorem power_of_nilpotent_difference {G R : Type} [Group G] [Ring R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (u : G →* R) (hu : Function.Injective u)
    (J : Ideal R) (hn : IsNilpotent J) (g : G) (hg : u g - 1 ∈ J) :
    ∃ n : ℕ, g ^ p ^ n = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hn
  have he := Ideal.pow_eq_zero_of_mem hn (show n ≤ p ^ n from (Nat.lt_pow_self hp.one_lt).le) hg
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at he
  exact ⟨n, hu (by rw [map_pow, map_one]; exact he)⟩

private theorem class_of_commutative_quotient {G R : Type} [Group G] [Ring R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (u : G →* R) (hu : Function.Injective u)
    (J : Ideal R) [J.IsTwoSided] (hn : IsNilpotent J)
    (h : ∀ x y : R, x * y - y * x ∈ J) : InCp G p := by
  let q := Ideal.Quotient.mk J
  let f := (q.toMonoidHom.comp u).toHomUnits
  apply inCp_of_commuting_image f
  · intro g
    have hg : q (u (g : G)) = 1 := congrArg Units.val g.2
    have hm : u (g : G) - 1 ∈ J := Ideal.Quotient.eq.mp (hg.trans (map_one q).symm)
    obtain ⟨n, he⟩ := power_of_nilpotent_difference hp u hu J hn (g : G) hm
    exact ⟨n, Subtype.ext he⟩
  · intro x y
    apply Units.ext
    change q (u x) * q (u y) = q (u y) * q (u x)
    rw [← map_mul q, ← map_mul q]
    exact Ideal.Quotient.eq.mpr (h (u x) (u y))

private theorem inCp_of_radical {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : ∀ x y : GroupRing G p, x * y - y * x ∈ Ring.jacobson (GroupRing G p)) : InCp G p := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsArtinianRing (GroupRing G p) := isArtinian_of_finite
  have : CharP (GroupRing G p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  exact class_of_commutative_quotient hp (MonoidAlgebra.of (ZMod p) G)
    MonoidAlgebra.of_injective _ IsSemiprimaryRing.isNilpotent h

private theorem fixes_simple_module {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Module (GroupRing G p) V]
    [IsScalarTower (ZMod p) (GroupRing G p) V] [IsSimpleModule (GroupRing G p) V]
    [Finite V] (g : P) (v : V) : MonoidAlgebra.of (ZMod p) G (g : G) • v = v := by
  classical
  let ρ : Representation (ZMod p) G V := Representation.ofModule' V
  let W := Representation.invariants (ρ.comp P.subtype)
  let U : Submodule (GroupRing G p) V := MonoidAlgebra.submoduleOfSMulMem W
    (fun a w hw => Representation.le_comap_invariants ρ P a hw)
  let : MulAction P V := MulAction.compHom V ((MonoidAlgebra.of (ZMod p) G).comp P.subtype)
  have : Nontrivial V := IsSimpleModule.nontrivial (GroupRing G p) V
  have hd : p ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ (Module.finrank_pos.ne')
  have hzero : (0 : V) ∈ MulAction.fixedPoints P V := fun a => smul_zero (MonoidAlgebra.of (ZMod p) G (a : G))
  obtain ⟨z, hz, hn⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd hzero
  have hU : U = ⊤ := (eq_bot_or_eq_top U).resolve_left fun he => by
    have hz' : z ∈ U := hz
    rw [he] at hz'
    exact hn (show z = 0 from hz').symm
  have hv : v ∈ U := hU ▸ Submodule.mem_top
  exact (show v ∈ W from hv) g

private theorem p_element_sub_one_mem {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (g : P) :
    MonoidAlgebra.of (ZMod p) G (g : G) - 1 ∈ Ring.jacobson (GroupRing G p) := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  apply Ideal.mem_sInf.mpr
  intro I hI
  let V := (GroupRing G p) ⧸ I
  have : IsSimpleModule (GroupRing G p) V := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI)
  have : Finite V := Finite.of_surjective _ (Submodule.Quotient.mk_surjective I)
  let v : V := Submodule.Quotient.mk (1 : GroupRing G p)
  have hv := fixes_simple_module P hP V g v
  apply (Submodule.Quotient.eq I).mp
  change Submodule.Quotient.mk ((MonoidAlgebra.of (ZMod p) G) (g : G)) = v
  rw [← hv]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk (_ * (1 : GroupRing G p))
  rw [mul_one]

private theorem radical_of_inCp {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hCp : InCp G p) :
    ∀ x y : GroupRing G p, x * y - y * x ∈ Ring.jacobson (GroupRing G p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hn, hc⟩ := hCp
  let J := Ring.jacobson (GroupRing G p)
  let u := MonoidAlgebra.of (ZMod p) G
  let f := ((Ideal.Quotient.mk J).toMonoidHom.comp u).toHomUnits
  have generators (a b : G) : u a * u b - u b * u a ∈ J := by
    have hw := hc (commutator_mem_commutator (mem_top a) (mem_top b))
    have hm := p_element_sub_one_mem (P : Subgroup G) P.isPGroup' (⟨⁅a,b⁆, hw⟩ : P)
    have h1 : f ⁅a,b⁆ = 1 := by
      apply Units.ext
      change Ideal.Quotient.mk J (u ⁅a,b⁆) = 1
      rw [← map_one (Ideal.Quotient.mk J)]
      exact Ideal.Quotient.eq.mpr hm
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    apply Ideal.Quotient.eq.mp
    rw [map_mul, map_mul]
    exact congrArg Units.val h1
  -- Extend from basis elements by linearity in each argument.
  have extend (y : GroupRing G p) (hy : ∀ a, u a * y - y * u a ∈ J) (x : GroupRing G p) :
      x * y - y * x ∈ J := by
    refine MonoidAlgebra.induction_on (motive := fun t => t * y - y * t ∈ J) x hy
      (fun a b ha hb => ?_) (fun r a ha => ?_)
    · convert J.add_mem ha hb using 1; noncomm_ring
    · simpa only [smul_mul_assoc, mul_smul_comm, smul_sub] using J.smul_of_tower_mem r ha
  intro x y
  apply extend
  intro a
  have h := extend (u a) (fun b => generators b a) y
  simpa only [neg_sub] using J.neg_mem h

theorem sec_1_cp_radical_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime) :
    InCp Γ p ↔ ∀ x y : MonoidAlgebra (ZMod p) Γ,
      x * y - y * x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) Γ) :=
  ⟨radical_of_inCp hp, inCp_of_radical hp⟩

end GroupMatching
