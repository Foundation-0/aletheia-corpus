# HF Publish Receipt: tournament-flag-algebra-certificates

- **Published at (UTC):** 2026-12-30T14:48:42Z
- **Live URL:** https://huggingface.co/datasets/ahrazzle/tournament-flag-algebra-certificates
- **Repo type:** dataset, public (`private=False` confirmed live)
- **HF commit SHA:** `e213b0df57133c6975bb265c30e0bf2ad01f3e1e`
- **Source:** `Foundation-0/math0` branch `feat/tournament-flag-algebra-certificates`, commit `2d1a7ac30e4e75f35c575f91de085a53c8526904` (verified after clone), subdirectory `studies/tournament-flag-algebra-certificates/`, PR https://github.com/Foundation-0/math0/pull/507
- **Staging dir (kept per SOP-13):** `$HOME/hf-releases/tournament-flag-algebra-certificates/`
- **License:** Apache-2.0 (matches upstream `Foundation-0/math0` LICENSE, copied into staging as `LICENSE`; card YAML declares `license: apache-2.0`)

## File count and size

- Staged files: **29** (28 listed in `SHA256SUMS` + `SHA256SUMS` itself)
- Live remote files: **30** (29 staged + Hub-auto `.gitattributes`); remote list matches staged `SHA256SUMS` coverage exactly
- Total staged size: **2,742,105 bytes** (~2.7 MB)
- Key digests (staged == live, byte-identical):
  - `README.md` sha256 `324dc67bcae75655ad5e0193ab4c3ffbe33e2594da8ef5b60ceef8e8abb93fd5`
  - `SHA256SUMS` sha256 `0ca778730666fd3fa42132c4150aad58b203442d5affc0339f3dcf1c43eac482`
  - `certificates_summary.jsonl` sha256 `a0921d5ac531a55bb5b690ab68a23892de480ca35650bd2eb03ea355d28a74e7` (12 rows, one per certificate)

## 3x R4 re-verification (run inside the staging dir, `CUDA_VISIBLE_DEVICES=""`, `$HOME/.venvs/aletheia-gpu/bin/python3`)

All four programs run under `-I -B`, `-I -O -B`, `-I -B -W error`: exit code 0 every time, stdout byte-identical across the three modes, stderr 0 bytes every time, and every digest matches the upstream `parity.txt` exactly.

| Program | stdout SHA-256 (all 3 modes) | Result |
|---|---|---|
| verify_flag_algebras.py | `307ae4965196eacc2b5113e58fd4573bb5cbac802d68d3e34f4d98345e5fa2ae` | PASS 12 certificates |
| independent_flag_algebras_recheck.py | `e8bbbb001034040be5334393d5bbcab9ad40919f81bb3857ba0365318e5042c0` | INDEPENDENT RECHECK PASS 12/12 |
| mutate_flag_algebras.py | `b4579c9ab099ae9e1611ca4ca70837f7c280bc9d29e96e22e69aadf361a1b47f` | killed 1547, survivors 0 |
| check_boundaries.py | `b69aafdac068a99d76f039d1dc1635d618908d778d94ceba6c0b06054e625858` | tests=97 as_expected=97 deviations=0 |

## apros gate (`verify_apros_gate.py --dupes --strict`)

- Staged `README.md` full file (with YAML frontmatter): **PASS, 0 failures, 0 warnings**
- Staged `README.md` body only (YAML stripped to temp file): **PASS, 0 failures, 0 warnings**
- Live re-fetched `README.md` from the Hub: **PASS, 0 failures, 0 warnings**
- All other staged `.md`, `.txt`, `.json` files: 0 failures (transcript `.txt` files carry A8 paragraph-length warnings only, on verbatim machine-generated program output; `.py`/`.sh`/`.jsonl` are unsupported extensions for the gate)

## Zero-leak scan (staged, all 29 files; and live README)

- Host paths `/home/`, `/Users/`, username: **0 hits**
- Internal IDs (ASTRA, OPUS, CLAUDE, CODEX, GEMINI, VIBE, MISTRAL, SWARM, EXP-Q, LPI-, SOP-, CS-, AUDIT-, kaizen, aletheia, sprint_dec, pure_math_physics; case-insensitive): **0 hits**
- Em dashes (U+2014) and en dashes (U+2013): **0 hits**
- `@`-mentions: **0 hits**
- Publish helper gates: `GATE_LICENSE=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS (29 files)`, `GATE_SHA256SUMS=PASS`, `LIVE_CHECK private=False`

## Post-upload live verification

- Live commit SHA fetched via `hf datasets info`: `e213b0df57133c6975bb265c30e0bf2ad01f3e1e`, `private=False`
- Live `README.md` downloaded and sha256-compared: byte-identical to staged
- Full live repo downloaded; `sha256sum -c SHA256SUMS` on the live copy: **ALL OK** (28/28); live `SHA256SUMS` byte-identical to staged
- Live remote file list matches staged file count (29 content files + `.gitattributes`)
- Note: Hub Dataset Viewer auto-parquet conversion of `certificates_summary.jsonl` was still pending (`hf datasets parquet` returned no results) at receipt time; the JSONL itself is live, valid, and 12 rows.

## Cleanup

- Temporary clone `$HOME/.cache/pr_stage/hf_flag_algebras_src/` removed; staging dir `$HOME/hf-releases/tournament-flag-algebra-certificates/` kept intact per SOP-13.
