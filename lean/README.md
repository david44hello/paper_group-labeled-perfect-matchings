# Exact and Modular Counting Dichotomies for Group-Labeled Perfect Matchings: Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_group-labeled-perfect-matchings).

This folder formalizes, in Lean 4 with Mathlib, the mathematics under the paper's claims: the group
classes and the examples, the counting formulas behind the algorithms (not the surface identity of
Galluccio and Loebl, nor the program on tree decompositions), and the counting identities behind the
reductions, on explicitly constructed graphs. The running-time and hardness statements
themselves are not formalized, because Lean's library has no computational complexity.

Every theorem in the folder uses only Lean's three standard axioms. Two of them take something as
given: the section at the prime 2 of a non-solvable group takes the odd order theorem of Feit and
Thompson, and the Pfaffian formula takes a Pfaffian orientation.

[WHAT_TO_READ.md](WHAT_TO_READ.md) says where to start and what exactly is and is not proved.

## How to verify

Install [elan](https://github.com/leanprover/elan) (the Lean version is pinned in `lean-toolchain`),
then run, in this folder:

```bash
./scripts/check.sh
```

A successful run ends with:

```text
Checked 105 Lean theorems: none uses an axiom beyond propext, Classical.choice and Quot.sound.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
