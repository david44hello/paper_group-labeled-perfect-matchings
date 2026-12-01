# What to read

## Where things are

- `GroupMatching/Paper/Statements.lean`: one theorem per claim of the paper, named by the paper's
  numbering. This is the file to read.
- `GroupMatching/Defs/`: every definition the statements use.
  - `Matching`: edge-ordered graphs, perfect matchings, the ordered product, the count.
  - `Groups`: abelian groups, the classes `C_p` and `Q_4`, active primes.
  - `Words`, `Gadgets`, `Reductions`: words, the three gadgets, the graph built from a word, and
    the word of each reduction.
  - `Algebra`: the augmentation ideal, quadratic forms, disjoint cycles, the cited odd order theorem.
  - `Circuit`, `ClauseGraph`: the translation of a circuit into clauses, and the clause graph.
  - `Pfaffian`: ordered pairings, the Pfaffian, Pfaffian orientations.
  - `Examples`, `GraphSum`, `CycleProgram`: the example groups, disjoint union of graphs, and the
    count-vector program for abelian labels.
- `GroupMatching/Proofs/`: the proofs. No definition a statement depends on lives here.
- `CLAIM_MAP.tsv`: for every claim of the paper, its status and the theorems that state it.
- `AUDIT.md`: the same list as written by `scripts/audit.py` from Lean's answers.
- `AUDIT_NOTES.md`: what is given, where Lean takes another route, what is not formalized.

## What is proved

Each reduction is a counting identity: the count for a word (a sequence of labels depending on
variables) equals, or is congruent to, the count of the source problem. Lemma 3.2(c) (`lem_3_2_c`,
`lem_3_2_c_theta`) turns every word into an explicit graph with the same counts. Where a
construction needs a special gadget (`O_10`, the fan-cycles), the identity is also stated on the
graph built with it (`thm_1_3_c_graph`, `subcase_II_B_odd_graph`); elsewhere the variables are even
cycles or theta graphs, not always of the printed length. For each algorithm, the theorem is the
identity the algorithm computes, with the number of terms (except the surface identity of Galluccio
and Loebl and the program on tree decompositions, which are not formalized). The group-theoretic facts (the three classes, the
unique prime, the two active primes, subquotients, the sections used in hardness) are proved as
stated. On disjoint unions of even cycles the model is that of programs over the group, in both
directions (`sec_1_programs`).

## What is taken as given

See `AUDIT_NOTES.md`: the odd order theorem (one statement), and a Pfaffian orientation (one
statement).

## What is not formalized

- Running time, parallel depth and hardness: Lean's library has no computational complexity.
- Planarity, genus, treewidth and outerplanarity: statements are about the constructed graphs.
- Suzuki groups: Lean's library does not have them.

Two rows of `CLAIM_MAP.tsv` are `not proved yet`:

- the step of Proposition 5.3(b) through a minimal simple subquotient and the five families of minimal
  simple groups (Lean takes the sections that step leads to from Frobenius's theorem instead);
- the step of Section 5.1 that moves forced path edges into an even cycle by subdividing one edge.

The folder covers the focused version. Of the further results of the expanded version only the
compilation into theta graphs of Remark 1.7 is formalized.

## Where a Lean proof takes another route

See `AUDIT_NOTES.md`: the subgroup sections of Proposition 5.3 and Lemma 3.3, and the cycles for
Boolean variables.

## How the release was checked

- A build from an empty build folder of the pinned Lean 4.35.0 and Mathlib.
- `./scripts/check.sh`: `#print axioms` of every theorem, compared with `CLAIM_MAP.tsv`, and a
  search for `sorry`, `admit`, new axioms and unchecked shortcuts.
- `scripts/kernel_replay.sh`: Lean's kernel replays the compiled files, and the independent checkers
  `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron` check an
  export of every safe declaration.
- `lake comparator`, standard and `--paranoid`, on the statements in `comparator/`.
- `lake comparator`, standard, once more with nanoda 0.4.32 as external checker (how:
  [comparator/README.md](../comparator/README.md)).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
