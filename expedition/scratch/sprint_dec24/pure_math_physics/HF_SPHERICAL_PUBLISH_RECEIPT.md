# HF Publish Receipt: spherical-codes-exact-certificates

Date: 2026-12-30

## Live repository

- URL: https://huggingface.co/datasets/ahrazzle/spherical-codes-exact-certificates
- Commit SHA: `260649e0c2e2085405d59b213e9b2eaa26ab63fe`
- Visibility: public (`private: False`)
- License: Apache-2.0 (`LICENSE` full text + `license: apache-2.0` YAML frontmatter)
- Repo type: dataset

## Source provenance

- Linked PR: Foundation-0/quotient-lp-bounds#52
  (https://github.com/Foundation-0/quotient-lp-bounds/pull/52)
- Source commit: `8a6970252fce62cd122ed7bcfdbbbf0882359768` (verified match)
- Branch: `feat/spherical-codes-exact-3pt-sdp`
- Study path: `studies/spherical-codes-exact-3pt-sdp/`

## Package contents

- Files staged: 51 (52 on Hub including auto-added `.gitattributes`)
- Total bytes: 18,258,705
- Certificates: 18 exact-rational JSON (`certificates/`)
- Seeds: 16 integer search seeds (`seeds/`)
- LP obstructions: 11 infinite-degree Delsarte measures (`lp_obstructions.json`)
- Portfolio tally: 18 certificates (11 N2_provisional, 7 N0, 0 N1), 11/11 LP obstructions

## Verification results

- `sha256sum -c SHA256SUMS` staged: 50/50 OK, exit 0
- `sha256sum -c SHA256SUMS` live (re-downloaded snapshot): 50/50 OK, exit 0
- `verify_spherical_codes.py --seal` staged: `SHA256SUMS OK`, exit 0
- `verify_spherical_codes.py --seal` live: `SHA256SUMS OK`, exit 0
- Live SHA256SUMS byte-identical to staged; live README.md byte-identical to staged
- 3x R4 parity: 9/9 runs exit 0, 0 stderr bytes, byte-identical stdout per script
  (verify: `c0322ed...`, mutate: `54b9fbd...`, check_known: `52e6881...`, matching `parity.txt`)
- Mutation suite: 75/75 families killed, 0 survivors
- Known-code point checks: 0 violations (18 certificates, 64 sampled triples each)
- Zero floats, zero bare asserts in proof path

## apros and zero-leak gates

- apros `--dupes --strict` staged: README.md 0/0, REPORT.md 0/0, PRIOR_ART 0/0
- apros `--dupes --strict` live (re-fetched): README.md 0/0, REPORT.md 0/0, PRIOR_ART 0/0
- Zero-leak scan: 0 internal IDs (ASTRA/LPI-/SOP-/EXP-Q/CS-/AUDIT-/KG-/Track S),
  0 host paths (/home/, /Users/), 0 em dashes, 0 spaced en dashes, 0 prose @-mentions,
  0 secrets, WEIGHTS=0 (no model binaries)

## Staging

- Staging path preserved: `$HOME/hf-releases/spherical-codes-exact-certificates/` (51 files)
- Temporary clone and live-verify folders under `$HOME/.cache/pr_stage/hf-spherical-*` deleted
