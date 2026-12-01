/-
The elements and the functional of Subcase II-A.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Groups
public import GroupMatching.Defs.Reductions
public import Mathlib

@[expose] public section

namespace GroupMatching

open scoped commutatorElement
open Subgroup

/-! ### The Frattini quotient of a `p`-group -/

section Frattini

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

/-- In a finite `p`-group the quotient by a maximal subgroup has order `p`. -/
lemma commutator_pow_mem_coatom (hP : IsPGroup p P) (M : Subgroup P) (hM : IsCoatom M) :
    (∀ x y : P, ⁅x, y⁆ ∈ M) ∧ ∀ x : P, x ^ p ∈ M := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have simple : ∀ H : Subgroup (P ⧸ M), H = ⊥ ∨ H = ⊤ := by
    intro H
    have le : M ≤ H.comap (QuotientGroup.mk' M) := fun x hx => by
      rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem H
    have surj := QuotientGroup.mk'_surjective M
    rcases le.eq_or_lt with h | h
    · left
      rw [← map_comap_eq_self_of_surjective surj H, ← h, QuotientGroup.map_mk'_self]
    · right
      rw [← map_comap_eq_self_of_surjective surj H, hM.2 _ h, map_top_of_surjective _ surj]
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  obtain ⟨g, hg⟩ := exists_ne (1 : P ⧸ M)
  have gen : zpowers g = ⊤ := (simple _).resolve_left (by simpa using hg)
  have hQ : IsPGroup p (P ⧸ M) := hP.to_quotient M
  have gp : g ^ p = 1 := by
    rcases simple (zpowers (g ^ p)) with h | h
    · simpa using h
    · exfalso
      obtain ⟨k, hk⟩ := hQ g
      have mem : g ∈ zpowers (g ^ p) := by rw [h]; trivial
      obtain ⟨t, ht⟩ := mem_zpowers_iff.mp mem
      have fix : ∀ j : ℕ, g ^ (((p : ℤ) * t) ^ j) = g := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', zpow_mul, zpow_mul, zpow_natCast, ht, ih]
      have kill : g ^ (((p : ℤ) * t) ^ k) = 1 := by
        rw [mul_pow, zpow_mul, ← Nat.cast_pow, zpow_natCast, hk, one_zpow]
      exact hg ((fix k).symm.trans kill)
  have all : ∀ x : P ⧸ M, x ∈ zpowers g := fun x => by rw [gen]; trivial
  constructor
  · intro x y
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (all x)
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (all y)
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' M ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, ← hi, ← hj]
    exact (Commute.refl g).zpow_zpow i j
  · intro x
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (all x)
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change (x : P ⧸ M) ^ p = 1
    rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, gp, one_zpow]

omit [Finite P] in
lemma mem_frattini_iff (x : P) : x ∈ frattini P ↔ ∀ M : Subgroup P, IsCoatom M → x ∈ M := by
  unfold frattini Order.radical
  simp only [Subgroup.mem_iInf, Set.mem_ofPred_eq]

lemma commutator_mem_frattini (hP : IsPGroup p P) (x y : P) : ⁅x, y⁆ ∈ frattini P :=
  (mem_frattini_iff _).mpr fun M hM => (commutator_pow_mem_coatom hP M hM).1 x y

lemma pow_mem_frattini (hP : IsPGroup p P) (x : P) : x ^ p ∈ frattini P :=
  (mem_frattini_iff _).mpr fun M hM => (commutator_pow_mem_coatom hP M hM).2 x

/-- An automorphism of order prime to `p` that is trivial on the Frattini quotient is trivial. -/
lemma coprime_action_trivial (hP : IsPGroup p P) (α : MulAut P) (hcop : (orderOf α).Coprime p)
    (h : ∀ x, α x * x⁻¹ ∈ frattini P) : α = 1 := by
  classical
  let S : Subgroup (MulAut P) :=
    { carrier := {β | ∀ x, β x * x⁻¹ ∈ frattini P}
      one_mem' := fun x => by simp
      mul_mem' := by
        intro β γ hβ hγ x
        have e : (β * γ) x * x⁻¹ = β (γ x * x⁻¹) * (β x * x⁻¹) := by
          rw [MulAut.mul_apply, map_mul, map_inv]
          group
        rw [e]
        have inside : β (γ x * x⁻¹) ∈ frattini P := by
          have char : (frattini P).map β.toMonoidHom = frattini P :=
            characteristic_iff_map_eq.mp inferInstance β
          have image : β (γ x * x⁻¹) ∈ (frattini P).map β.toMonoidHom := ⟨_, hγ x, rfl⟩
          rwa [char] at image
        exact mul_mem inside (hβ x)
      inv_mem' := by
        intro β hβ x
        have h' := inv_mem (hβ (β⁻¹ x))
        rwa [mul_inv_rev, inv_inv, MulAut.apply_inv_self] at h' }
  have le : zpowers α ≤ S := zpowers_le.mpr h
  let T := {f : P → P // ∀ x, f x * x⁻¹ ∈ frattini P}
  have act : ∀ β : zpowers α, ∀ f : T, ∀ x, (β : MulAut P) (f.1 x) * x⁻¹ ∈ frattini P := by
    intro β f x
    have e : (β : MulAut P) (f.1 x) * x⁻¹
        = (β : MulAut P) (f.1 x * x⁻¹) * ((β : MulAut P) x * x⁻¹) := by
      rw [map_mul, map_inv]
      group
    rw [e]
    have char : (frattini P).map (β : MulAut P).toMonoidHom = frattini P :=
      characteristic_iff_map_eq.mp inferInstance (β : MulAut P)
    refine mul_mem ?_ (le β.2 x)
    have image : (β : MulAut P) (f.1 x * x⁻¹) ∈ (frattini P).map (β : MulAut P).toMonoidHom :=
      ⟨_, f.2 x, rfl⟩
    rwa [char] at image
  let : MulAction (zpowers α) T :=
    { smul := fun β f => ⟨fun x => (β : MulAut P) (f.1 x), act β f⟩
      one_smul := fun f => Subtype.ext rfl
      mul_smul := fun β γ f => Subtype.ext rfl }
  have free : ∀ f : T, MulAction.stabilizer (zpowers α) f = ⊥ := by
    intro f
    rw [eq_bot_iff]
    intro β hβ
    have fixed : ∀ x, (β : MulAut P) (f.1 x) = f.1 x := fun x =>
      congrFun (congrArg Subtype.val hβ) x
    have gen : closure (Set.range f.1) = ⊤ := by
      refine frattini_nongenerating (eq_top_iff.mpr fun x _ => ?_)
      have e : x = (f.1 x * x⁻¹)⁻¹ * f.1 x := by group
      rw [e]
      exact mul_mem (mem_sup_right (inv_mem (f.2 x)))
        (mem_sup_left (subset_closure ⟨x, rfl⟩))
    rw [mem_bot]
    apply Subtype.ext
    have same : (β : MulAut P).toMonoidHom = MonoidHom.id P := by
      refine MonoidHom.eq_of_eqOn_dense gen ?_
      rintro _ ⟨x, rfl⟩
      exact fixed x
    exact MulEquiv.ext fun x => DFunLike.congr_fun same x
  have dvd : Nat.card (zpowers α) ∣ Nat.card T := by
    rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd free), Nat.card_prod]
    exact dvd_mul_left _ _
  have cardT : Nat.card T = Nat.card (frattini P) ^ Nat.card P := by
    have e : T ≃ (P → frattini P) :=
      { toFun := fun f x => ⟨f.1 x * x⁻¹, f.2 x⟩
        invFun := fun g => ⟨fun x => (g x : P) * x, fun x => by simp⟩
        left_inv := fun f => Subtype.ext (funext fun x => by simp)
        right_inv := fun g => funext fun x => Subtype.ext (by simp) }
    rw [Nat.card_congr e, Nat.card_fun]
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (frattini P))
  rw [Nat.card_zpowers, cardT, hk, ← pow_mul] at dvd
  have one : orderOf α = 1 := Nat.Coprime.eq_one_of_dvd (hcop.pow_right _) dvd
  exact orderOf_eq_one_iff.mp one

end Frattini

/-! ### Automorphisms of an elementary abelian group as linear maps -/

section Linear

variable (p : ℕ) (G : Type*) [CommGroup G] [Module (ZMod p) (Additive G)]

def mulAutToLinear (β : MulAut G) : Additive G ≃ₗ[ZMod p] Additive G :=
  { toFun := fun x => Additive.ofMul (β x.toMul)
    invFun := fun x => Additive.ofMul (β.symm x.toMul)
    left_inv := fun x => congrArg Additive.ofMul (β.symm_apply_apply x.toMul)
    right_inv := fun x => congrArg Additive.ofMul (β.apply_symm_apply x.toMul)
    map_add' := fun x y => congrArg Additive.ofMul (map_mul β x.toMul y.toMul)
    map_smul' := fun c x => ZMod.map_smul (MonoidHom.toAdditive β.toMonoidHom) c x }

def mulAutLinear : MulAut G →* (Additive G ≃ₗ[ZMod p] Additive G) where
  toFun := mulAutToLinear p G
  map_one' := by
    refine LinearEquiv.ext fun x => ?_
    rfl
  map_mul' β γ := by
    refine LinearEquiv.ext fun x => ?_
    rfl

lemma mulAutLinear_apply (β : MulAut G) (x : Additive G) :
    mulAutLinear p G β x = Additive.ofMul (β x.toMul) := rfl

lemma mulAutLinear_injective : Function.Injective (mulAutLinear p G) := by
  intro β γ e
  exact MulEquiv.ext fun x => congrArg Additive.toMul (LinearEquiv.congr_fun e (Additive.ofMul x))

lemma mulAutLinear_pow (β : MulAut G) (n : ℕ) (h : orderOf β = n) :
    (mulAutLinear p G β) ^ n = 1 := by
  rw [← h, ← map_pow, pow_orderOf_eq_one, map_one]

lemma mulAutLinear_ne_one (β : MulAut G) (h : β ≠ 1) : mulAutLinear p G β ≠ 1 := fun e =>
  h (mulAutLinear_injective p G (e.trans (map_one (mulAutLinear p G)).symm))

lemma mulAutLinear_zpow_apply (β : MulAut G) (k : ℤ) (x : Additive G) :
    ((mulAutLinear p G β) ^ k) x = Additive.ofMul ((β ^ k) x.toMul) := by
  rw [← map_zpow]
  rfl

end Linear

/-! ### A non-nilpotent group of `C_p` -/

/-- If `Γ ∈ C_p` has all elements of order prime to `p` centralising the normal Sylow subgroup,
then `Γ` is nilpotent. -/
lemma nilpotent_of_centralizes {Γ : Type} [Group Γ] [Finite Γ] {p : ℕ} (hp : p.Prime)
    (P : Sylow p Γ) [(P : Subgroup Γ).Normal] (hcomm : commutator Γ ≤ (P : Subgroup Γ))
    (h : ∀ g : Γ, (orderOf g).Coprime p → ∀ x ∈ (P : Subgroup Γ), g * x = x * g) :
    Group.IsNilpotent Γ := by
  have : Fact p.Prime := ⟨hp⟩
  refine ((Group.isNilpotent_of_finite_tfae (G := Γ)).out 1 4).mpr fun q hq Q => ?_
  have := hq
  by_cases hqp : q = p
  · subst hqp
    have : Finite (Sylow q Γ) := inferInstance
    have := Sylow.unique_of_normal P inferInstance
    rw [Subsingleton.elim Q P]
    infer_instance
  · refine ⟨fun x hx g => ?_⟩
    have hq' : q.Prime := hq.out
    have cop : (orderOf x).Coprime p := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp Q.isPGroup' ⟨x, hx⟩
      rw [Subgroup.orderOf_mk] at hk
      rw [hk]
      exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hq' hp).mpr hqp)
    set c := ⁅g, x⁆ with hc
    have cP : c ∈ (P : Subgroup Γ) :=
      hcomm (commutator_mem_commutator (mem_top g) (mem_top x))
    have commute : Commute c x := (h x cop c cP).symm
    have conj : g * x * g⁻¹ = c * x := by
      rw [hc, commutatorElement_def]
      group
    have kill : c ^ orderOf x = 1 := by
      have e : (c * x) ^ orderOf x = 1 := by
        rw [← conj, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
      rwa [commute.mul_pow, pow_orderOf_eq_one, mul_one] at e
    have one : c = 1 := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp P.isPGroup' ⟨c, cP⟩
      rw [Subgroup.orderOf_mk] at hk
      have d : orderOf c ∣ orderOf x := orderOf_dvd_of_pow_eq_one kill
      have : (orderOf c).Coprime (orderOf c) :=
        Nat.Coprime.coprime_dvd_left d (hk ▸ cop.pow_right k)
      exact orderOf_eq_one_iff.mp ((Nat.coprime_self _).mp this)
    rw [conj, one, one_mul]
    exact hx

/-- The Frattini quotient of the normal Sylow subgroup of a non-nilpotent group of `C_p`,
as a vector space with an element that acts on it with prime order different from `p`. -/
lemma exists_coprime_section (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (h : InCp Γ p) (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ (P : Subgroup Γ) (_ : P.Normal), IsPGroup p P ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : Finite V)
        (proj : P →* Multiplicative V) (a : Γ) (T : V ≃ₗ[ZMod p] V) (q : ℕ),
        Function.Surjective proj ∧
        (∀ (k : ℤ) (u : P), (proj ⟨a ^ k * (u : Γ) * (a ^ k)⁻¹,
          (inferInstance : P.Normal).conj_mem _ u.2 _⟩).toAdd = (T ^ k) (proj u).toAdd) ∧
        q.Prime ∧ q ≠ p ∧ T ^ q = 1 ∧ T ≠ 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hnorm, hcomm⟩ := h
  have := hnorm
  set P : Subgroup Γ := (S : Subgroup Γ) with hPdef
  have hP : IsPGroup p P := S.isPGroup'
  have : P.Normal := hnorm
  -- the quotient
  set Φ : Subgroup P := frattini P with hΦ
  have : Φ.Normal := inferInstance
  have comm : ∀ x y : P ⧸ Φ, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        rw [← commutatorElement_eq_one_iff_mul_comm]
        change QuotientGroup.mk' Φ ⁅x, y⁆ = 1
        exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_frattini hP x y)
  let : CommGroup (P ⧸ Φ) := { (inferInstance : Group (P ⧸ Φ)) with mul_comm := comm }
  have expo : ∀ x : Additive (P ⧸ Φ), p • x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Φ x.toMul
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero, ← hy, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_frattini hP y)
  let : Module (ZMod p) (Additive (P ⧸ Φ)) := AddCommGroup.zmodModule expo
  -- the action
  have char : ∀ α : MulAut P, Φ.map α.toMonoidHom = Φ := fun α =>
    characteristic_iff_map_eq.mp inferInstance α
  let induced : MulAut P → MulAut (P ⧸ Φ) := fun α => QuotientGroup.congr Φ Φ α (char α)
  have induced_mk : ∀ (α : MulAut P) (x : P), induced α (x : P ⧸ Φ) = (α x : P ⧸ Φ) :=
    fun α x => rfl
  let ρ : Γ →* MulAut (P ⧸ Φ) :=
    { toFun := fun g => induced (MulAut.conjNormal g)
      map_one' := by
        refine MulEquiv.ext fun x => ?_
        induction x using QuotientGroup.induction_on with
        | H x => rw [induced_mk, map_one]; rfl
      map_mul' := by
        intro g g'
        refine MulEquiv.ext fun x => ?_
        induction x using QuotientGroup.induction_on with
        | H x => rw [induced_mk, map_mul]; rfl }
  have moved : ∃ g : Γ, (orderOf g).Coprime p ∧ ρ g ≠ 1 := by
    by_contra none
    push Not at none
    refine hnn (nilpotent_of_centralizes hp S hcomm fun g hg x hx => ?_)
    have order : (orderOf (MulAut.conjNormal g : MulAut P)).Coprime p :=
      Nat.Coprime.coprime_dvd_left (orderOf_map_dvd MulAut.conjNormal g) hg
    have trivial : (MulAut.conjNormal g : MulAut P) = 1 := by
      refine coprime_action_trivial hP _ order fun y => ?_
      have e : induced (MulAut.conjNormal g) (y : P ⧸ Φ) = (y : P ⧸ Φ) := by
        change ρ g (y : P ⧸ Φ) = _
        rw [none g hg]
        rfl
      rw [induced_mk] at e
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' Φ (MulAut.conjNormal g y * y⁻¹) = 1
      rw [map_mul, map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, e, mul_inv_cancel]
    have fix : g * x * g⁻¹ = x := by
      have := congrArg (fun α : MulAut P => (α ⟨x, hx⟩ : Γ)) trivial
      simpa [MulAut.conjNormal_apply] using this
    calc g * x = g * x * g⁻¹ * g := by group
      _ = x * g := by rw [fix]
  obtain ⟨g, hg, hρ⟩ := moved
  -- an element acting with prime order
  have dvd : orderOf (ρ g) ∣ orderOf g := orderOf_map_dvd ρ g
  have not_one : orderOf (ρ g) ≠ 1 := fun e => hρ (orderOf_eq_one_iff.mp e)
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd not_one
  have qne : q ≠ p := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_left (hqdvd.trans dvd) hg
    exact hq.one_lt.ne' ((Nat.coprime_self _).mp this)
  set a : Γ := g ^ (orderOf (ρ g) / q) with ha
  have order_a : orderOf (ρ a) = q := by
    rw [ha, map_pow]
    exact orderOf_pow_orderOf_div (orderOf_pos (ρ g)).ne' hqdvd
  -- as a linear map
  let proj : P →* Multiplicative (Additive (P ⧸ Φ)) :=
    { toFun := fun x => Multiplicative.ofAdd (Additive.ofMul (x : P ⧸ Φ))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have nontrivial : ρ a ≠ 1 := fun e => by
    rw [e, orderOf_one] at order_a
    exact hq.one_lt.ne order_a
  refine ⟨P, inferInstance, hP, Additive (P ⧸ Φ), inferInstance, inferInstance, inferInstance,
    proj, a, mulAutLinear p (P ⧸ Φ) (ρ a), q, ?_, ?_, hq, qne,
    mulAutLinear_pow p (P ⧸ Φ) (ρ a) q order_a, mulAutLinear_ne_one p (P ⧸ Φ) (ρ a) nontrivial⟩
  · intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Φ x.toAdd.toMul
    refine ⟨y, ?_⟩
    change Multiplicative.ofAdd (Additive.ofMul (QuotientGroup.mk' Φ y)) = x
    rw [hy]
    rfl
  · intro k u
    rw [mulAutLinear_zpow_apply, ← map_zpow ρ]
    have e : (⟨a ^ k * (u : Γ) * (a ^ k)⁻¹,
        (inferInstance : P.Normal).conj_mem _ u.2 _⟩ : P) = MulAut.conjNormal (a ^ k) u := by
      apply Subtype.ext
      rw [MulAut.conjNormal_apply]
    rw [e]
    rfl

/-! ### Linear functionals over `ℤ/p` -/

section Functional

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- A functional that is `1` on a vector outside a subspace and zero on the subspace. -/
lemma exists_functional_one (S : Submodule (ZMod p) V) (x : V) (hx : x ∉ S) :
    ∃ f : V →ₗ[ZMod p] ZMod p, f x = 1 ∧ ∀ s ∈ S, f s = 0 := by
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(f x)⁻¹ • f, ?_, fun s hs => ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]
  · have : f s = 0 := by
      have mem : f s ∈ S.map f := ⟨s, hs, rfl⟩
      rwa [hS, Submodule.mem_bot] at mem
    rw [LinearMap.smul_apply, this, smul_zero]

/-- Three nonzero vectors are all seen by one functional when `p ≥ 3`. -/
lemma exists_functional_three [Finite V] (hp3 : 3 ≤ p) (w : Fin 3 → V) (hw : ∀ i, w i ≠ 0) :
    ∃ f : V →ₗ[ZMod p] ZMod p, ∀ i, f (w i) ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite (V →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun f => (f : V → ZMod p)) DFunLike.coe_injective
  let : Fintype (V →ₗ[ZMod p] ZMod p) := Fintype.ofFinite _
  let K : Fin 3 → Finset (V →ₗ[ZMod p] ZMod p) := fun i => Finset.univ.filter fun f => f (w i) = 0
  have size : ∀ i, (K i).card * p = Fintype.card (V →ₗ[ZMod p] ZMod p) := by
    intro i
    let ev : (V →ₗ[ZMod p] ZMod p) →+ ZMod p :=
      { toFun := fun f => f (w i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have surj : Function.Surjective ev := by
      intro c
      obtain ⟨f, hf, -⟩ := exists_functional_one (p := p) ⊥ (w i) (by simpa using hw i)
      refine ⟨c • f, ?_⟩
      change c * f (w i) = c
      rw [hf, mul_one]
    have h := AddSubgroup.card_mul_index ev.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj, AddSubgroup.card_top,
      Nat.card_zmod, Nat.card_eq_fintype_card (α := V →ₗ[ZMod p] ZMod p)] at h
    rw [← h]
    congr 1
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by
      simp [K, ev, AddMonoidHom.mem_ker])
  by_contra none
  push Not at none
  have cover : (Finset.univ : Finset (V →ₗ[ZMod p] ZMod p)) = K 0 ∪ K 1 ∪ K 2 := by
    refine (Finset.eq_univ_of_forall fun f => ?_).symm
    obtain ⟨i, hi⟩ := none f
    simp only [Finset.mem_union, K, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  have zero : ∀ i, (0 : V →ₗ[ZMod p] ZMod p) ∈ K i := fun i => by simp [K]
  have two : (K 0 ∪ K 1).card + 1 ≤ (K 0).card + (K 1).card := by
    rw [← Finset.card_union_add_card_inter]
    have : 0 < (K 0 ∩ K 1).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨zero 0, zero 1⟩⟩
    omega
  have three : (K 0 ∪ K 1 ∪ K 2).card + 1 ≤ (K 0 ∪ K 1).card + (K 2).card := by
    rw [← Finset.card_union_add_card_inter (K 0 ∪ K 1)]
    have : 0 < ((K 0 ∪ K 1) ∩ K 2).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (zero 0), zero 2⟩⟩
    omega
  rw [← cover, Finset.card_univ] at three
  have s0 := size 0
  have s1 := size 1
  have s2 := size 2
  have pos : 0 < (K 0).card := Finset.card_pos.mpr ⟨0, zero 0⟩
  have e1 : (K 1).card = (K 0).card := Nat.eq_of_mul_eq_mul_right hp.pos (s1.trans s0.symm)
  have e2 : (K 2).card = (K 0).card := Nat.eq_of_mul_eq_mul_right hp.pos (s2.trans s0.symm)
  have big : (K 0).card * 3 ≤ Fintype.card (V →ₗ[ZMod p] ZMod p) := by
    rw [← s0]
    exact Nat.mul_le_mul_left _ hp3
  omega

end Functional

/-! ### Subcase II-A -/

lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

lemma zmod_two_of_succ (c : ZMod 2) (h : c + 1 = 0) : c = 1 := by
  revert h
  revert c
  decide

theorem subcase_II_A_elements_two_proved (Γ : Type) [Group Γ] [Finite Γ] (h : InCp Γ 2)
    (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ (P : Subgroup Γ) (_ : P.Normal) (psi : P →* Multiplicative (ZMod 2)) (a : Γ) (u : P),
      IsPGroup 2 P ∧
      ((conjValue P psi a u 0 = 0 ∧ conjValue P psi a u 1 ≠ 0 ∧ conjValue P psi a u (-1) ≠ 0 ∧
          conjValue P psi a u 2 ≠ 0) ∨
        (conjValue P psi a u 0 = 1 ∧ conjValue P psi a u (-1) = 0 ∧
          conjValue P psi a u (-2) = 0)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hPn, hP, V, _, _, _, proj, a, T, q, surj, act, hq, hq2, hTq, hT⟩ :=
    exists_coprime_section Γ 2 Nat.prime_two h hnn
  obtain ⟨v0, hv0⟩ : ∃ v, T v ≠ v := by
    by_contra none
    push Not at none
    exact hT (LinearEquiv.ext fun v => none v)
  obtain ⟨u, hu⟩ := surj (Multiplicative.ofAdd v0)
  have value : ∀ (f : V →ₗ[ZMod 2] ZMod 2) (k : ℤ),
      conjValue P (f.toAddMonoidHom.toMultiplicative.comp proj) a u k = f ((T ^ k) v0) := by
    intro f k
    change f (proj ⟨a ^ k * (u : Γ) * (a ^ k)⁻¹, _⟩).toAdd = _
    rw [act, hu, toAdd_ofAdd]
  have double : ∀ v : V, v + v = 0 := by
    intro v
    rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have qodd : Odd q := hq.odd_of_ne_two hq2
  have ne0 : v0 ≠ 0 := fun e => hv0 (by rw [e, map_zero])
  have apply_inv : ∀ w : V, T ((T ^ (-1 : ℤ)) w) = w := by
    intro w
    change (T ^ (1 : ℤ) * T ^ (-1 : ℤ)) w = w
    rw [← zpow_add]
    rfl
  set w1 := (T ^ (-1 : ℤ)) v0 with hw1
  set w2 := (T ^ (-2 : ℤ)) v0 with hw2
  have Tw1 : T w1 = v0 := apply_inv v0
  have Tw2 : T w2 = w1 := by
    have e : w2 = (T ^ (-1 : ℤ)) w1 := by
      change (T ^ (-2 : ℤ)) v0 = (T ^ (-1 : ℤ) * T ^ (-1 : ℤ)) v0
      rw [← zpow_add]
      rfl
    rw [e, apply_inv]
  have two_fix : T (T v0) ≠ v0 := by
    intro e
    apply hv0
    have even : ∀ j : ℕ, (T ^ (2 * j)) v0 = v0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Nat.mul_succ, pow_add]
        change (T ^ (2 * j)) (T (T v0)) = v0
        rw [e, ih]
    obtain ⟨j, hj⟩ := qodd
    have h1 : (T ^ q) v0 = v0 := by rw [hTq]; rfl
    rw [hj, pow_succ'] at h1
    change T ((T ^ (2 * j)) v0) = v0 at h1
    rwa [even] at h1
  have n1 : w1 ≠ v0 := fun e => hv0 (by rw [← e, Tw1, e])
  have n2 : w2 ≠ v0 := by
    intro e
    apply two_fix
    have h1 : T (T w2) = v0 := by rw [Tw2, Tw1]
    rwa [e] at h1
  have n12 : w1 ≠ w2 := by
    intro e
    apply hv0
    have h1 : T (T w1) = T (T w2) := by rw [e]
    rwa [Tw1, Tw2, Tw1] at h1
  have span_one : ∀ x y : V, x ∈ Submodule.span (ZMod 2) {y} → x = 0 ∨ x = y := by
    intro x y hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rcases zmod_two_cases c with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  have Tinj : ∀ x : V, T x = 0 → x = 0 := fun x e => T.injective (by rw [e, map_zero])
  by_cases hsum : v0 + w1 + w2 = 0
  · have T_v0 : T v0 = w2 := by
      have h1 : T v0 + v0 + w1 = 0 := by
        have := congrArg T hsum
        rwa [map_add, map_add, Tw1, Tw2, map_zero] at this
      have h2 : T v0 + (v0 + w1) = w2 + (v0 + w1) := by
        rw [← add_assoc, h1, add_comm w2, hsum]
      exact add_right_cancel h2
    have T2 : (T ^ (2 : ℤ)) v0 = w1 := by
      change (T ^ (1 : ℤ) * T ^ (1 : ℤ)) v0 = w1
      change T (T v0) = w1
      rw [T_v0, Tw2]
    have notmem : T v0 ∉ Submodule.span (ZMod 2) {v0} := by
      intro hm
      rcases span_one _ _ hm with e | e
      · exact ne0 (Tinj _ e)
      · exact hv0 e
    obtain ⟨f, hf1, hfS⟩ := exists_functional_one _ _ notmem
    have f0 : f v0 = 0 := hfS _ (Submodule.mem_span_singleton_self _)
    have fw2 : f w2 = 1 := by rw [← T_v0]; exact hf1
    have fw1 : f w1 = 1 := by
      have := congrArg f hsum
      rw [map_add, map_add, f0, fw2, map_zero, zero_add] at this
      exact zmod_two_of_succ _ this
    refine ⟨P, hPn, f.toAddMonoidHom.toMultiplicative.comp proj, a, u, hP, Or.inl ?_⟩
    simp only [value]
    refine ⟨f0, ?_, ?_, ?_⟩
    · change f (T v0) ≠ 0
      rw [hf1]
      exact one_ne_zero
    · rw [← hw1, fw1]
      exact one_ne_zero
    · rw [T2, fw1]
      exact one_ne_zero
  · have notmem : v0 ∉ Submodule.span (ZMod 2) {w1, w2} := by
      intro hm
      obtain ⟨c, d, e⟩ := Submodule.mem_span_pair.mp hm
      rcases zmod_two_cases c with rfl | rfl <;> rcases zmod_two_cases d with rfl | rfl <;>
        simp only [zero_smul, one_smul, zero_add, add_zero] at e
      · exact ne0 e.symm
      · exact n2 e
      · exact n1 e
      · apply hsum
        rw [add_assoc, e, double]
    obtain ⟨f, hf1, hfS⟩ := exists_functional_one _ _ notmem
    refine ⟨P, hPn, f.toAddMonoidHom.toMultiplicative.comp proj, a, u, hP, Or.inr ?_⟩
    simp only [value]
    refine ⟨hf1, ?_, ?_⟩
    · rw [← hw1]
      exact hfS _ (Submodule.subset_span (by simp))
    · rw [← hw2]
      exact hfS _ (Submodule.subset_span (by simp))

theorem subcase_II_A_elements_odd_proved (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) (h : InCp Γ p) (hnn : ¬ Group.IsNilpotent Γ) :
    ∃ (P : Subgroup Γ) (_ : P.Normal) (psi : P →* Multiplicative (ZMod p)) (a : Γ) (u : P),
      IsPGroup p P ∧
      ((∀ t : ℕ, ∃ hmem : ⁅a, (u : Γ) ^ t⁆ ∈ P, (psi ⟨⁅a, (u : Γ) ^ t⁆, hmem⟩).toAdd = t) ∨
        (conjValue P psi a u 0 = 0 ∧ conjValue P psi a u (-1) ≠ 0 ∧ conjValue P psi a u 1 ≠ 0 ∧
          conjValue P psi a u 2 ≠ 0)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  obtain ⟨P, hPn, hP, V, _, _, _, proj, a, T, q, surj, act, hq, -, hTq, hT⟩ :=
    exists_coprime_section Γ p hp h hnn
  have value : ∀ (f : V →ₗ[ZMod p] ZMod p) (u : P) (k : ℤ),
      conjValue P (f.toAddMonoidHom.toMultiplicative.comp proj) a u k
        = f ((T ^ k) (proj u).toAdd) := by
    intro f u k
    change f (proj ⟨a ^ k * (u : Γ) * (a ^ k)⁻¹, _⟩).toAdd = _
    rw [act]
  by_cases heig : ∃ (v : V) (c : ZMod p), v ≠ 0 ∧ c ≠ 1 ∧ T v = c • v
  · obtain ⟨v, c, hv, hc, hTv⟩ := heig
    have c0 : c ≠ 0 := by
      intro e
      rw [e, zero_smul] at hTv
      exact hv (T.injective (by rw [hTv, map_zero]))
    obtain ⟨f, hf, -⟩ := exists_functional_one (p := p) ⊥ v (by simpa using hv)
    obtain ⟨u, hu⟩ := surj (Multiplicative.ofAdd ((c - 1)⁻¹ • v))
    refine ⟨P, hPn, f.toAddMonoidHom.toMultiplicative.comp proj, a, u, hP, Or.inl fun t => ?_⟩
    have conj_mem : a * (u : Γ) ^ t * a⁻¹ ∈ P := hPn.conj_mem _ (pow_mem u.2 t) a
    have hmem : ⁅a, (u : Γ) ^ t⁆ ∈ P := by
      rw [commutatorElement_def]
      exact mul_mem conj_mem (inv_mem (pow_mem u.2 t))
    refine ⟨hmem, ?_⟩
    have split : (⟨⁅a, (u : Γ) ^ t⁆, hmem⟩ : P)
        = ⟨a ^ (1 : ℤ) * ((u ^ t : P) : Γ) * (a ^ (1 : ℤ))⁻¹,
            hPn.conj_mem _ (u ^ t).2 _⟩ * (u ^ t)⁻¹ := by
      apply Subtype.ext
      simp [commutatorElement_def]
    change f (proj ⟨⁅a, (u : Γ) ^ t⁆, hmem⟩).toAdd = t
    rw [split, map_mul, map_inv, toAdd_mul, toAdd_inv, act, map_pow, toAdd_pow, hu, toAdd_ofAdd,
      zpow_one]
    have image : T (t • (c - 1)⁻¹ • v) = c • (t • (c - 1)⁻¹ • v) := by
      rw [map_nsmul, map_smul, hTv, smul_comm (c - 1)⁻¹ c v, smul_comm t c]
    have diff : c • (t • (c - 1)⁻¹ • v) + -(t • (c - 1)⁻¹ • v) = (t : ZMod p) • v := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p) t, smul_smul, smul_smul, smul_smul, ← neg_smul,
        ← add_smul]
      congr 1
      have : c - 1 ≠ 0 := sub_ne_zero.mpr hc
      field_simp
      ring
    rw [image, diff, map_smul, hf, smul_eq_mul, mul_one]
  · push Not at heig
    obtain ⟨v0, hv0⟩ : ∃ v, T v ≠ v := by
      by_contra none
      push Not at none
      exact hT (LinearEquiv.ext fun v => none v)
    have ne0 : v0 ≠ 0 := fun e => hv0 (by rw [e, map_zero])
    have neg_one : (-1 : ZMod p) ≠ 1 := by
      intro e
      have two : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination -e
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).mp two)
      omega
    have qodd : Odd q := by
      refine hq.odd_of_ne_two fun e => ?_
      have w_ne : T v0 - v0 ≠ 0 := sub_ne_zero.mpr hv0
      have TT : T (T v0) = v0 := by
        have h1 : (T ^ q) v0 = v0 := by rw [hTq]; rfl
        rw [e, pow_two] at h1
        exact h1
      refine heig (T v0 - v0) (-1) w_ne neg_one ?_
      rw [map_sub, TT, neg_smul, one_smul, neg_sub]
    have T_ne : ∀ x : V, x ≠ 0 → T x ≠ 0 := fun x hx e => hx (T.injective (by rw [e, map_zero]))
    have not_line : ∀ μ : ZMod p, T v0 ≠ μ • v0 := by
      intro μ e
      by_cases h1 : μ = 1
      · rw [h1, one_smul] at e
        exact hv0 e
      · exact heig v0 μ ne0 h1 e
    have apply_inv : T ((T ^ (-1 : ℤ)) v0) = v0 := by
      change (T ^ (1 : ℤ) * T ^ (-1 : ℤ)) v0 = v0
      rw [← zpow_add]
      rfl
    set S := Submodule.span (ZMod p) {v0} with hS
    have m1 : (T ^ (-1 : ℤ)) v0 ∉ S := by
      intro hm
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hm
      have e := apply_inv
      rw [← hμ, map_smul] at e
      have μ0 : μ ≠ 0 := by
        intro z
        rw [z, zero_smul] at e
        exact ne0 e.symm
      refine not_line μ⁻¹ ?_
      calc T v0 = μ⁻¹ • μ • T v0 := (inv_smul_smul₀ μ0 _).symm
        _ = μ⁻¹ • v0 := by rw [e]
    have p1 : T v0 ∉ S := by
      intro hm
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hm
      exact not_line μ hμ.symm
    have p2 : T (T v0) ∉ S := by
      intro hm
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hm
      have μ0 : μ ≠ 0 := by
        intro z
        rw [z, zero_smul] at hμ
        exact T_ne _ (T_ne _ ne0) hμ.symm
      have even : ∀ j : ℕ, (T ^ (2 * j)) v0 = μ ^ j • v0 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.mul_succ, pow_add]
          change (T ^ (2 * j)) (T (T v0)) = _
          rw [← hμ, map_smul, ih, smul_smul, pow_succ']
      obtain ⟨j, hj⟩ := qodd
      have h1 : (T ^ q) v0 = v0 := by rw [hTq]; rfl
      rw [hj, pow_succ'] at h1
      change T ((T ^ (2 * j)) v0) = v0 at h1
      rw [even, map_smul] at h1
      refine not_line (μ ^ j)⁻¹ ?_
      calc T v0 = (μ ^ j)⁻¹ • μ ^ j • T v0 := (inv_smul_smul₀ (pow_ne_zero _ μ0) _).symm
        _ = (μ ^ j)⁻¹ • v0 := by rw [h1]
    have : Finite (V ⧸ S) := Finite.of_surjective _ (Submodule.mkQ_surjective S)
    have nonzero : ∀ x : V, x ∉ S → S.mkQ x ≠ 0 := fun x hx e =>
      hx ((Submodule.Quotient.mk_eq_zero S).mp e)
    obtain ⟨g, hg⟩ := exists_functional_three (p := p) hp3
      ![S.mkQ ((T ^ (-1 : ℤ)) v0), S.mkQ (T v0), S.mkQ (T (T v0))] (by
        intro i
        fin_cases i
        · exact nonzero _ m1
        · exact nonzero _ p1
        · exact nonzero _ p2)
    obtain ⟨u, hu⟩ := surj (Multiplicative.ofAdd v0)
    refine ⟨P, hPn, (g.comp S.mkQ).toAddMonoidHom.toMultiplicative.comp proj, a, u, hP,
      Or.inr ?_⟩
    simp only [value, hu, toAdd_ofAdd]
    have zero : S.mkQ v0 = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.mem_span_singleton_self _)
    refine ⟨?_, hg 0, hg 1, ?_⟩
    · change g (S.mkQ v0) = 0
      rw [zero, map_zero]
    · exact hg 2

end GroupMatching
