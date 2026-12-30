# HF Publish Receipt: ahrazzle/frustrated-quantum-magnet-certificates v3

## Live Dataset

| Field | Value |
| :--- | :--- |
| URL | https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates |
| Live commit SHA | `6b6dc5f0ee3d6f67ac470cc7bdd2d1f24a7c9d06` |
| Commit URL | https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates/commit/6b6dc5f0ee3d6f67ac470cc7bdd2d1f24a7c9d06 |
| Visibility | public (`private: False`) |
| Commit message | `v3: add audited 3D frustrated quantum magnets LTI suite (24 certs / 40 proofs across 6 3D lattices, physics0 PR #44)` |
| Staged files | 148 (5.0 MiB); live siblings 149 (Hub adds `.gitattributes`) |
| Staging dir | `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` (preserved) |

## Key File Digests (staged; live README.md and SHA256SUMS byte-identical)

| File | SHA-256 |
| :--- | :--- |
| `README.md` | `d233b5b13be027709b1fc770cfa94780c819d2c2a3c3c683b47a51fe532cfa00` |
| `certificates_summary.jsonl` | `845d12735ebbb756346272b0637c04a022e26c1ed29d4722457510e657447875` |
| root `SHA256SUMS` | `6c26eadf52b2d868e36196cc6e8306f83f752f42f944a8eb419887680fe4478e` |

Live `SHA256SUMS` downloaded from the Hub hashes to the same
`6c26eadf52b2d868e36196cc6e8306f83f752f42f944a8eb419887680fe4478e` as the staged file.
Live `README.md` is byte-identical (`cmp` clean) to the staged file.

## v1 + v2 + v3 Verification Summary

| Study | Certificates | Subdir `sha256sum -c SHA256SUMS` | Notes |
| :--- | :--- | :--- | :--- |
| `heisenberg_2d_frustrated/` (v1) | 20 | OK | subdir SHA-256 matches live v2 exactly |
| `quantum_spin_liquids/` (v2) | 14 | OK | subdir SHA-256 matches live v2 exactly |
| `kagome_kitaev/` (v2) | 20 | OK | subdir SHA-256 matches live v2 exactly |
| `frustrated_3d_quantum_magnets/` (v3) | 24 | OK | new in v3 |

The three pre-existing subdirectory `SHA256SUMS` hashes in the regenerated root manifest
are byte-identical to the live v2 manifest, confirming v1 and v2 are preserved unmodified.

### v3 (3D magnets) detail

- `sha256sum -c SHA256SUMS` inside `frustrated_3d_quantum_magnets/`: exit 0.
- `python3 -I -B verify_3d_magnets.py`: 24 certificates, 40 proofs, 15,737 pivots, 32 zeros, `status: ok`, 0 floats.
- 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, 0 stderr, byte-identical stdout.
  - verify stdout SHA-256: `1697adf5a9ae819eaa1702e5f1568625b489b46f3c11c762740226a1f2563350`
  - mutate stdout SHA-256: `8c1e82d92a42c997b35725d864a723f8bb5a82cf7a5c1e822185c08457e1013b` (688/688 killed)
- Novelty: 7 N0 + 17 N1_provisional, 0 N2. 455 blocks, 68/68 adversarial probes rejected by the blinded audit.
- Linked to https://github.com/Foundation-0/physics0/pull/44 at commit `1f7b44c9`.

### Root manifest and summary

- Root `SHA256SUMS`: 147 entries (every file except itself), `LC_ALL=C` sorted, `sha256sum -c` exit 0, all 147 OK.
- `certificates_summary.jsonl`: 78 rows (54 v1+v2 + 24 v3), every line valid JSON, uniform 14-key schema
  (`certificate_file, coupling, kind, lattice, lower_bound_decimal, lower_bound_exact, model, novelty_tag,
  psd_blocks, source_pr, status, study, upper_bound_decimal, upper_bound_exact`).

## Apros Gate Receipts (`verify_apros_gate.py --dupes --strict`)

| Target | Result |
| :--- | :--- |
| Staged `README.md` | PASS, 0 failures, 0 warnings |
| Live `README.md` (downloaded from Hub) | PASS, 0 failures, 0 warnings |
| Live PR #44 body (Part A) | PASS, 0 failures, 0 warnings |

YAML frontmatter on `README.md` validated (license, task_categories, tags, pretty_name, configs all parse).

## Leak Scan (staged tree and live README; `\b` word boundaries)

| Category | Staged tree | Live README.md |
| :--- | :--- | :--- |
| `/home/<user>` paths | 0 | 0 |
| Em dashes (U+2014) | 0 | 0 |
| En dashes (U+2013) | 0 | 0 |
| `@`-mentions | 0 | 0 |
| Internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`/`Track S*`) | 0 | 0 |
| Model/vendor/CLI names | 0 | 0 |
| Secrets / tokens | 0 | 0 |
| Internal expedition/track paths | 0 | 0 |
| `__pycache__` / `*.pyc` | 0 | n/a |
| Weight files (`.safetensors`/`.bin`/`.gguf`/`.pt`/`.sl*`) | 0 (WEIGHTS=0) | n/a |

`Astrakhantsev` (physicist surname) appears in 3 staged files and is correctly preserved, not flagged.

## Cleanup Confirmation

| Path | Status |
| :--- | :--- |
| `$HOME/.cache/pr_stage/hf-magnets-v3-livecheck/` | deleted, verified absent |
| `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` | preserved (staging root kept) |
| `$HOME/.cache/pr_stage/physics0_3d_magnets` | absent (Part A) |
| `$HOME/.cache/pr_stage/physics0_3d_magnets_verify` | absent (Part A) |
| `$HOME/.cache/pr_stage/capture` | absent (Part A) |
| `$HOME/.cache/pr_stage/capture_fresh` | absent (Part A) |
