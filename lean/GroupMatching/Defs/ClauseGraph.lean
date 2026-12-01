/-
The graph built from a positive 1-in-3 formula in the second half of Lemma 3.1.
Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GroupMatching.Defs.Algebra

@[expose] public section

namespace GroupMatching

/-- Lemma 3.1, second half: `#IS(H) ≡ #1-in-3-SAT (mod ℓ)`. The graph `H` has one vertex per
variable, a triangle on the variables of each clause, and per clause a clique of `ℓ - 1` new
vertices joined to the three variables of the clause. -/
def lemThreeOneGraph {n m : ℕ} (F : OneInThree n m) (ℓ : ℕ) :
    SimpleGraph (Fin n ⊕ (Fin m × Fin (ℓ - 1))) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl a, .inl b => ∃ j s t, F.clause j s = a ∧ F.clause j t = b
    | .inl a, .inr x => ∃ s, F.clause x.1 s = a
    | .inr x, .inr y => x.1 = y.1
    | .inr _, .inl _ => False

end GroupMatching
