/-
The group classes of the paper: abelian groups, the classes C_p, the class Q_4, active primes.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GroupMatching

variable (Γ : Type*) [Group Γ]

/-- `Γ` is abelian. -/
def IsAbelianGroup : Prop := ∀ a b : Γ, a * b = b * a

/-- The class `C_p`: `Γ` has a normal Sylow `p`-subgroup `P` with abelian quotient `Γ ⧸ P`
(that is, `P` contains the derived subgroup). -/
def InCp (p : ℕ) : Prop :=
  ∃ P : Sylow p Γ, (P : Subgroup Γ).Normal ∧ commutator Γ ≤ (P : Subgroup Γ)

/-- `Γ` lies in none of the classes `C_p`, `p` prime (Class III of the trichotomy). -/
def OutsideAllCp : Prop := ∀ p : ℕ, p.Prime → ¬ InCp Γ p

/-- The class `Q_4`: 2-groups of nilpotency class at most 2 and exponent at most 4. -/
def InQ4 : Prop :=
  IsPGroup 2 Γ ∧ commutator Γ ≤ Subgroup.center Γ ∧ ∀ x : Γ, x ^ 4 = 1

/-- A prime `p` is active in `Γ` if `Γ` contains a non-abelian subgroup that lies in `C_p`. -/
def IsActivePrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ H : Subgroup Γ, InCp H p ∧ ¬ IsAbelianGroup H

end GroupMatching
