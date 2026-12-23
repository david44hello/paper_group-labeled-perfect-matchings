# Exact and Modular Counting Dichotomies for Group-Labeled Perfect Matchings

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (December 23, 2026 UTC; `lean/` and `comparator/` unchanged since `v2.52`)  
**Focused Preprint:** [Hexagon 2611.01450](https://hexagonmath.org/2611.01450) · [Zenodo Concept DOI 10.5281/zenodo.24677025](https://doi.org/10.5281/zenodo.24677025)  
**Expanded Preprint:** [Hexagon 2611.01449](https://hexagonmath.org/2611.01449) · [Zenodo Concept DOI 10.5281/zenodo.24677022](https://doi.org/10.5281/zenodo.24677022)  
**Palomar Registry:** [`PALOMAR-2026-12-03-000014`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000014&version=1)  
**Lean 4 Formalization:** [`lean/`](lean/) and [`v2.52`](https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/v2.52)

## Contents

- `paper/focused/` — Focused preprint PDF (`v4`, 24 pages, US Letter) together with its main `.tex` source and all 4 figure inputs (`fig1_before_after.tex`–`fig4_group_universe.tex`). Compile inside `paper/focused/`.
- `paper/expanded/` — Expanded preprint PDF (`v4`, 45 pages, US Letter) together with its main `.tex` source and all 5 figure inputs (`fig1_before_after.tex`–`fig5_mimicking_ranks.tex`). Compile inside `paper/expanded/`.
- [`lean/`](lean/) — Lean 4 formalization (unchanged from `v2.52`, registered at [`PALOMAR-2026-12-03-000014`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000014&version=1)).
- [`comparator/`](comparator/) — Independent `lake comparator` challenge files (unchanged from `v2.52`).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/v2.52/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000014` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000014&version=1 registers 10 selected statements, covering the three-class split of Theorem 1.1, Lemmas 2.1 and 3.3, the reduction formulas of Theorems 1.1(II)(a), 1.2(b), and 1.3(a), Theorem 1.3 wall exhaustiveness, and Proposition 5.3 section reductions, on tag https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/v2.52/lean ). 76 of 78 checked statements are proved unconditionally (the three-class finite-group split of Theorem 1.1, group-class examples and Table 1 and Figure 4 inclusions, Lemma 2.1 Galois-ring expansion and augmentation-ideal nilpotency, the Section 2 character, prime-power Hafnian, and modulo-2-power lift identities for Theorem 1.1 part IIa, Lemmas 3.1, 3.2 parts a–c, and 3.3, Subcase II-A and II-B gadget identities, Theorem 1.2 Class III, order-24/72, and part b modulo-p formulas, Lemmas 5.1 and 5.2 elimination identities, Theorem 1.3 parts a–c and wall exhaustiveness, the two-prime section reductions for S4 and S3 x A4 and 5-bit surjection onto S4 in Section 6 of the focused edition / Section 9 of the expanded edition, the theta-graph compilation of Remark 1.7 of the expanded edition, and Proposition 5.3 non-nilpotent and odd-prime non-solvable sections via Frobenius's theorem), and 2 (the Section 2 Pfaffian signed-matching sum identity from a Pfaffian orientation and the even-prime non-solvable section reduction of Proposition 5.3 part b from the Feit–Thompson odd-order theorem) are proved from two explicit hypotheses comprising a Pfaffian orientation and the Feit–Thompson odd-order theorem, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). All computational-complexity, running-time, and hardness clauses (NC2, P, sharp-P, Mod-l P, NC3, and ETH), planarity, surface genus, treewidth, outerplanarity, Kasteleyn's theorem, Galluccio–Loebl, Suzuki groups, the Feit–Thompson theorem, the intermediate proof routes via minimal simple subquotients in Proposition 5.3(b) and edge subdivision in Section 5.1, and expanded-edition Theorems 1.4–1.6 (planar mimicking rank, apex/clique-sum lifts, witness search, and matching-equivalence beyond Remark 1.7's theta-graph compilation) are not formalized as stated.

## License and Rights

The Lean 4 formalization (`lean/` and `comparator/`) is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). All rights are reserved for the preprint PDFs and LaTeX sources (`paper/`).

Copyright (C) Dave Goel 2026–now.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (94 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:49:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:24:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:24:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
