# ASTRA-12 HF Receipt | triangular-j1j2-heisenberg-2d-exact-cert

## 3x R4 replay (byte-identical, 0 stderr bytes each)

| Verifier | Runs | stdout SHA-256 | stderr |
|---|---|---|---|
| `verify_handoff.py` | `-I -B`, `-I -O -B`, `-I -B -W error` (3/3) | `a0c80c4480537f94b36fc98d660cd6b76ed4779e7fe22620f9feaeb51773a537` | 0 B |
| `verify_triangular_exact.py` | `-I -B`, `-I -O -B`, `-I -B -W error` (3/3) | `b4eeb74288de8613d06e27bb0c51aec650d56b1fabd5bcec91f22418cc656b52` | 0 B |

3rd replay executed this session: `rc=0`, stdout 1076 B, stderr 0 B, SHA-256 match. `R4.txt` updated: all 3 runs recorded PASS (`exact byte-identical PASS (3/3)`).

## Live HF dataset

- URL: https://huggingface.co/datasets/ahrazzle/triangular-j1j2-heisenberg-2d-exact-cert
- HEAD commit SHA: `ff96b2184c58443225da67d65d6640b2c3161a03` (`private: False`)
- Remote verification via Hub API (`/api/datasets/.../tree/main?recursive=true&expand=true`, paginated): **52/52 files match, 0 missing, 0 mismatch**. LFS files compared by `lfs.oid` (= content SHA-256), text files by git blob SHA-1 (`git hash-object`) plus size. Local `SHA256SUMS` (51 entries) passes `sha256sum -c` (51/51 OK).
- Only remote-only file: `.gitattributes` (Hub-auto-generated LFS tracking, includes `*.bin`).
- Staging: `$HOME/hf-releases/triangular-j1j2-heisenberg-2d-exact-cert/` (318 MB certificate, zero weights in `expedition/`). Self-contained: staged `verify_handoff.py` re-run from staging dir gives `rc=0`, matching SHA-256, 0 stderr; all imports (`triangular.py`, `claims.py`, `verify_handoff.py`) staged.

## apros gate

`verify_apros_gate.py --dupes --strict README.md`: **PASS, 0 failures, 0 warnings (0/0)**. YAML frontmatter `license: apache-2.0`; LICENSE is Apache-2.0 (note: sibling dataset `j1j2-heisenberg-2d-exact-cert` uses CC-BY-4.0; this release follows the task-specified apache-2.0).
