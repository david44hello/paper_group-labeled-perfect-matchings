# Audit notes

Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Text checked: "Exact and Modular Counting Dichotomies for Group-Labeled Perfect Matchings",
focused version 2.01 (TeX MD5 66aa2a34d2cb6be6f26b281b51c56d25). The claim-by-claim list is
[CLAIM_MAP.tsv](CLAIM_MAP.tsv).

The expanded version has further results (its Theorems 1.4 to 1.6, Remark 1.7 and the sections that
prove them). This folder does not formalize them; the claim map has two rows for Remark 1.7.

## What is taken as given

- **The odd order theorem** (`FeitThompson` in `GroupMatching/Defs/Algebra.lean`): W. Feit and
  J. G. Thompson, Solvability of groups of odd order, Pacific J. Math. 13 (1963) 775-1029,
  Chapter I, Section 1, page 775: "THEOREM. All finite groups of odd order are solvable."
  Refereed. It is a hypothesis of `prop_5_3_even_section` and an axiom nowhere.
- **A Pfaffian orientation** (`IsPfaffianOrientationFor` in `GroupMatching/Defs/Pfaffian.lean`):
  `sec_2_pfaffian` takes one as a hypothesis. The hypothesis is that every perfect matching has the
  same sign under the orientation. That the Kasteleyn orientation of a planar graph has this property
  (Kasteleyn's theorem) is not formalized. `sec_2_pfaffian_witness` shows the hypothesis can be met.

## Route differences: where a Lean proof is not the printed proof

- **Proposition 5.3, the subgroup sections.** Lean proves Frobenius's normal p-complement theorem
  and takes the sections from it: for a non-nilpotent group, and, at an odd prime, for a
  non-solvable group. At the prime 2 it uses Frobenius's theorem and the odd order theorem. It does
  not use Schmidt's theorem on minimal non-nilpotent groups, Thompson's classification of minimal
  simple groups, or facts on the subgroups of the five families.
- **Lemma 3.3.** The Sylow subgroups there are abelian, so Lean uses Burnside's transfer theorem
  where the text uses Frobenius's theorem.
- **Boolean variables.** They are compiled on even cycles of `4d+2` edges (theta graphs with two
  paths; `d` is the number of occurrences, at least 1), not on the printed `C_{2 max(d,2)}`; the
  identity and the linear size bound are for the built graph.

## Not formalized, or not proved

- Running-time, operation-count, parallel-depth and hardness statements (`NC^2`, `P`, `#P`,
  `Mod_l P`, reductions with an oracle): Lean's library has no computational complexity. What Lean
  states is the group theory, the counting formulas (with the number of terms) and the counting
  identities under them.
- Planarity, surface genus, treewidth and outerplanarity: the statements are about the explicitly
  constructed graphs. With them: the identity of Galluccio and Loebl on surfaces and the program on
  tree decompositions.
- Suzuki groups: Lean's library does not have them.
- The step of Proposition 5.3(b) through a minimal simple subquotient and the five families is not
  proved in Lean, which takes the sections it leads to from Frobenius's theorem instead (above).
- Theorem 1.2: that the complement of `Z_3` is `D_8` in `D_24` and `Q_8` in `Dic_6`, and that these
  actions are not faithful, is not proved; that both groups lie in the theorem's family is.
- Introduction and Discussion: that the decision problem on 2-regular outerplanar graphs is the
  satisfiability of programs over the group is not proved as one theorem. Each direction has its
  identity (`sec_1_cycle_matchings`, `lem_3_2_c_theta`).
- Remark 1.7 of the expanded version: the compilation of list satisfiability into theta graphs is
  not proved. Its paths are two edges longer than those in Lean's compiled theorem
  (`lem_3_2_c_theta`).
