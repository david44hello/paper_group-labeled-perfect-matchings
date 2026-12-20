# Exact and Modular Counting Dichotomies for Group-Labeled Perfect Matchings

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (December 20, 2026 UTC; focused and expanded preprints and complete TeX figure sources added with Palomar registry and Lean 4 formalization links; `lean/` and `comparator/` unchanged since `v2.52`)  
**Focused Preprint:** [Hexagon 2611.01450](https://hexagonmath.org/2611.01450) · [Zenodo Concept DOI 10.5281/zenodo.24677025](https://doi.org/10.5281/zenodo.24677025)  
**Expanded Preprint:** [Hexagon 2611.01449](https://hexagonmath.org/2611.01449) · [Zenodo Concept DOI 10.5281/zenodo.24677022](https://doi.org/10.5281/zenodo.24677022)  
**Palomar Registry:** [`PALOMAR-2026-12-03-000014`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000014&version=1)  
**Lean 4 Formalization:** [`lean/`](lean/) and [`v2.52`](https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/v2.52)

## Contents

- `paper/focused/` — Focused preprint PDF (`v3`, 24 pages, US Letter) together with its main `.tex` source and all 4 figure inputs (`fig1_before_after.tex`–`fig4_group_universe.tex`). Compile inside `paper/focused/`.
- `paper/expanded/` — Expanded preprint PDF (`v3`, 45 pages, US Letter) together with its main `.tex` source and all 5 figure inputs (`fig1_before_after.tex`–`fig5_mimicking_ranks.tex`). Compile inside `paper/expanded/`.
- [`lean/`](lean/) — Lean 4 formalization (unchanged from `v2.52`, registered at [`PALOMAR-2026-12-03-000014`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000014&version=1)).
- [`comparator/`](comparator/) — Independent `lake comparator` challenge files (unchanged from `v2.52`).

## License and Rights

The Lean 4 formalization (`lean/` and `comparator/`) is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). All rights are reserved for the preprint PDFs and LaTeX sources (`paper/`).

Copyright (C) Dave Goel 2026–now.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (94 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:49:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
