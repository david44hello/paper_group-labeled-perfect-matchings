/-
The count-vector program of Theorem 1.3(a) for abelian labels on disjoint cycles.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GroupMatching

/-- Run through the cycles, one pair `(g_{i,0}, g_{i,1})` of matching products per cycle, keeping
for every group element the number of choices made so far whose product it is. -/
def cycleProgram {Γ : Type} [CommGroup Γ] [DecidableEq Γ] (steps : List (Γ × Γ)) : Γ → ℕ :=
  steps.foldl (fun counts step h => counts (h * step.1⁻¹) + counts (h * step.2⁻¹))
    (fun h => if h = 1 then 1 else 0)

end GroupMatching
