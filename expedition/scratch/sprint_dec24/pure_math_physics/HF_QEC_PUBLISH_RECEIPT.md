# HF Publish Receipt: quantum-error-detection-certificates

- **Published at (UTC):** 2026-12-30T15:29:44Z
- **Live HF URL:** https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates
- **Live commit SHA:** `f7bedee3589601c754d332bce9cc05473ef42913`
- **Visibility:** `private=False` (confirmed live via `hf datasets info`)
- **Source PR:** Foundation-0/math0 pull 508, branch `feat/quantum-error-detection-bounds`, commit `e9d46a85fca8ba3bbf878aa4de4d7def317d9e0c`, directory `studies/quantum-error-detection-bounds/` (HEAD verified byte-exact after fresh `--depth 1` clone)
- **Staging directory (kept intact per SOP-13):** `$HOME/hf-releases/quantum-error-detection-certificates/`
- **Files:** 36 staged files, 225,687 bytes total; 37 live siblings (HF adds `.gitattributes`)
- **`certificates_summary.jsonl`:** 14 rows, 212 PSD blocks total, tags 3 `N2_provisional` / 11 `N0` (0 N1); SHA-256 `deee34fbbf75cceeca616e5ca7580c37108e50c07ce6f31c3feda409f71ccf43`
- **README.md SHA-256 (staged = live, byte-identical):** `6121250d14d38c336e3b1654fab9f39124b7943b0a29409190c66c17fcdb3eb2`

## 3x R4 verification (staging, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, venv `aletheia-gpu` python)

All 12 runs (4 scripts x 3 modes `-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, stderr 0 bytes, stdout byte-identical across modes and matching `parity.txt`:

- `verify_quantum_codes.py` (14/14 PASS, 212 PSD blocks): `891d27c400678666476840af77a71f032be85c4b70af94c51f0f1bd13334bdb0`
- `independent_quantum_codes_recheck.py` (14/14, zero shared code): `a15bb087e657b2eae0ee8362d9df7324e0c712d5c0a9bac4e5160d4b95b2fff8`
- `mutate_quantum_codes.py` (3,645/3,645 killed, 0 survivors): `d39c771830eb68e210b20174993440ae10058e1c60f504cb436ad9dddcd1629f`
- `check_boundaries.py` (62/62, 0 uncontrolled exceptions): `6b74f242827899636b2b40b8d4d46b31cb4148485c20ac53d8fa1e4fed63e4cf`

Portfolio SHA-256 `64223806cd629bc147486d1e95a753b708e0f2fa158a0b56958ea0bf2a2eda7d` (matches logged value).

## Gates

- **apros** (`verify_apros_gate.py --dupes --strict`): 0 failures, 0 warnings on the full `README.md` and on the YAML-stripped body, both staged and re-fetched live.
- **Zero-Leak & Internal-ID gate** across all 36 staged files: 0 host paths, 0 username hits, 0 internal IDs, 0 em/en dashes, 0 `@`-mentions in `.md`, `WEIGHTS=0` present, 0 `__pycache__`, 0 weight blobs.
- **Publish helper gates:** `GATE_LICENSE=PASS` (apache-2.0), `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS (36 files)`, `GATE_SHA256SUMS=PASS`, `LIVE_CHECK private=False`.
- **SHA256SUMS:** sealed LC_ALL=C sorted, relative paths, 35 entries covering every staged file except itself; `sha256sum -c` 35/35 OK in staging and 35/35 OK on the freshly downloaded live repo. SHA-256 of `SHA256SUMS`: `8d4e6c5901fe50ffd71f9ba38f43915b659ad05624a10f6b95dd9a6bd60da485`.

## Post-upload live verification and cleanup

- Live metadata fetched: `private=False`, commit `f7bedee3589601c754d332bce9cc05473ef42913`, 37 siblings including all 36 staged files.
- Live `README.md` downloaded: byte-identical SHA-256, apros gate 0 failures / 0 warnings (full and YAML-stripped).
- Full live repo downloaded to `$HOME/.cache/pr_stage/hf_qec_live_verify/`: `sha256sum -c SHA256SUMS` 35/35 OK; live `certificates_summary.jsonl` re-parsed: 14 rows, 212 blocks, 3 N2_provisional / 11 N0.
- Temp cleanup confirmed: `$HOME/.cache/pr_stage/hf_qec_src/` and `$HOME/.cache/pr_stage/hf_qec_live_verify/` both deleted; staging directory `$HOME/hf-releases/quantum-error-detection-certificates/` kept intact.
