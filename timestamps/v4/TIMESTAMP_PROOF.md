# Cryptographic Timestamp Proof — paper_group-labeled-perfect-matchings (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_group-labeled-perfect-matchings (v4)`
- **Proof Package Generated:** `2026-12-23 16:24:10 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `56bf89e5f67db5a62756838c3aa3373e9852047110d941c9a23f04e305b6378e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:24:08 UTC** (signed by DigiCert, serial `0x11A722BEBD10A5D79D8ABF48A07944A7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:24 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf` | 694,850 | `7679027505e731990af28ac2c695f99bafae00ac18f845ddf5eb1fae239d1e80` |
| `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.tex` | 111,150 | `740b3626139164249ff895c5d322f73edf1da19a0ac62958b98577f3ef0fd079` |
| `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4_source.zip` | 43,554 | `d665edd808685fff978871237b773e55420362e16a17db117a9b8c8cdcd0a16d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `56bf89e5f67db5a62756838c3aa3373e9852047110d941c9a23f04e305b6378e`) at **`2026-12-23 16:24:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf.tsr` certifies `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf` (SHA-256 `7679027505e731990af28ac2c695f99bafae00ac18f845ddf5eb1fae239d1e80`) at **`2026-12-23 16:24:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `56bf89e5f67db5a62756838c3aa3373e9852047110d941c9a23f04e305b6378e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf.ots` certifies `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf` (SHA-256 `7679027505e731990af28ac2c695f99bafae00ac18f845ddf5eb1fae239d1e80`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:24 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25574070
- **GitHub:** https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25574070`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_group-labeled-perfect-matchings/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_group-labeled-perfect-matchings`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_group-labeled-perfect-matchings (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf` and `Goel_exact_and_modular_counting_dichotomies_group_labeled_perfect_matchings_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
