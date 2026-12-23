# Cryptographic Timestamp Proof — paper_group-labeled-perfect-matchings (expanded-v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_group-labeled-perfect-matchings (expanded-v4)`
- **Proof Package Generated:** `2026-12-23 16:24:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ce8f78fc27ddb4b6d9f3c518aaf40b2a36435430550ed3e3f3d0473ef513efc3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:24:16 UTC** (signed by DigiCert, serial `0x0A6530887AA9681BCC09402DF1FD5A51`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf` | 943,672 | `14c649f8b6207db8eface8a7d6cbd290a192dfc77fdac95d6bf0b2b15764c3d7` |
| `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.tex` | 216,224 | `2d1ed92e6339d81c540f0fa5bfbc32a4bfb76dd29abfc2902864d393e9beeb29` |
| `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4_source.zip` | 81,003 | `f2c49461f7125bb25297f2f16c803dd120279eb4ee365672ddf39bf1f3b6c865` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ce8f78fc27ddb4b6d9f3c518aaf40b2a36435430550ed3e3f3d0473ef513efc3`) at **`2026-12-23 16:24:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf.tsr` certifies `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf` (SHA-256 `14c649f8b6207db8eface8a7d6cbd290a192dfc77fdac95d6bf0b2b15764c3d7`) at **`2026-12-23 16:24:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ce8f78fc27ddb4b6d9f3c518aaf40b2a36435430550ed3e3f3d0473ef513efc3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf.ots` certifies `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf` (SHA-256 `14c649f8b6207db8eface8a7d6cbd290a192dfc77fdac95d6bf0b2b15764c3d7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25574073
- **GitHub:** https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/expanded-v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25574073`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/expanded-v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_group-labeled-perfect-matchings`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_group-labeled-perfect-matchings (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf` and `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_expanded_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
