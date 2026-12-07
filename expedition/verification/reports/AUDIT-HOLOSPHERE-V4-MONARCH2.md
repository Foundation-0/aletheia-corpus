# External & Deterministic Verification Report — `AUDIT-HOLOSPHERE-V4-MONARCH2`

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-V4-MONARCH2` (`#4019`)
- **Repository / Branch / Commit:** `publish/holosphere-v4-monarch2-e2e` (`HEAD = bc0a42b16f4ee1a7d1fa8323408f0412bfc133fd`, `10` changed files in `HEAD~1..HEAD`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:18:30Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`muse 1.4.25` (`muse-wonder-full-1.0`, `--reasoning-effort high`)** (`13,638 B`), independently verified via `3× -I` `verify_holosphere_v4_monarch2.py`, `tests/test_holosphere_v4_monarch2_r5.py`, `aletheia audit-check --strict-ancestors`, and live AST/FIFO/scale-token/key-guard repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`10` Files Changed in `bc0a42b1`)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-holosphere-v4-monarch2.yml` | `41c07ade5e571291bbd66d0d703c2c5eb61d3d1ff4397badd2f1965e8a783659` |
| `cuda/v4_monarch2/README_V4_MONARCH2.md` | `6afc774cf046b689a97dcb4a2e293e003651436a70a4dfb69e01108cce2b3db8` |
| `cuda/v4_monarch2/holosphere_v4_monarch2.mk` | `1b71a1cefeaa0bc6e2893429324132b0b6d4c044ee895e1d90f96774ee330d50` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_bpb_study.py` | `f8527ad669971ec99e133c8cbc1019868f62532d08bc750bcd4c057e49db5408` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_e2e_sm86.cu` | `579a3ec186f655f918eabba3b3b9dc0e1ca9660a19b6836c6d57b90565e35b79` |
| `cuda/v4_monarch2/holosphere_v4_monarch2_live_bench.cu` | `6896672dc7f9719341864dc44181d87cdbe2882843b6b47a770a1b4749c93397` |
| `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py` | `2eea8ca98259ab25b1ad876464429c1f4eeaf5c4ff2edc7566ad0460e39f2bb4` |
| `receipts/v4_monarch2/holosphere_v4_monarch2_ptxas_receipt.json` | `93900fb13a8d0ac2311ca1567272d210e105b8cac14bbfcc2ed4e6415cd1aaa6` |
| `receipts/v4_monarch2/holosphere_v4_monarch2_results.json` | `5dd57a76e8a48afbd2d8b2ff3bca5e99893125db3b9fa164659f5eb71d2df7d7` |
| `tests/test_holosphere_v4_monarch2_r5.py` | `f3eba9fd961f3ba73829fd9330af7f91030d1b7b2bb4ffd7d5eeda1ab97fae8b` |

---

## 2. Deterministic Verification & Positive Checks

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py --check --json` produced bit-identical output (`SHA-256 = 44e2e55c...` family-locked run).
- **R5 & Hygiene:** `tests/test_holosphere_v4_monarch2_r5.py` passed (`Ran 5 tests in 3.952s — OK`, earlier `1.865s`); `aletheia audit-check --strict-ancestors` returned **`PASS`**; JSON duplicate-key/`NaN`/`MAX_INT_DIGITS = 1024` guards and uncontrolled laptop NVML disclaimer parity pass on committed receipts.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): `verify_pure_q_ast` Bypassable via 5 Live Float/Type/Import Escapes
- **Locations:** `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py:183-204, :360-421`
- **Live Reproduction (`verify_pure_q_ast`):** All `5` escapes bypassed `verify_pure_q_ast` without raising (`V4_AST_BYPASSED`):
  1. `'%.20f' % Fraction(1, 3)` (`ast.Mod` unchecked);
  2. `type(Fraction(1, 1))('1.5')` (`"type"` absent from `_FORBIDDEN_AST_NAMES` `:187`);
  3. `Fraction(1, 2).__class__('0.5')` (`"__class__"` absent from `_FORBIDDEN_AST_ATTRS` `:193`);
  4. `import struct; struct.unpack('d', b'\x00'*8)[0]` and `import _decimal` (`struct`/`_decimal` absent from `_FORBIDDEN_AST_FROM_MODULES` `:183`).

### Finding 2 (MED): Study BOS Token `256` Absent in `uint8_t` CUDA Megakernel Input
- **Locations:** `cuda/v4_monarch2/holosphere_v4_monarch2_bpb_study.py:155-169, :303`; `cuda/v4_monarch2/holosphere_v4_monarch2_e2e_sm86.cu:92-98, :389-396`
- **Details:** `holosphere_v4_monarch2_bpb_study.py:155, :303` builds `257` injection rows including BOS token `256` (`sp_tag` / `sp_flip` bit), whereas `holosphere_v4_monarch2_e2e_sm86.cu:389` takes `uint8_t tok_b = byte_in[b_idx]` (`0..255` only) and `h256_bent4_byte_inject_s8` (`:92-98`) handles `0..255` without `sp_flip`.

### Finding 3 (MED): Missing `O_NONBLOCK` FIFO Hang & Unbounded `fh.read()` in `read_regular_bytes`
- **Locations:** `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py:72, :270-280, :290-296, :1027`
- **Live Reproduction:** `_OPEN_NOFOLLOW_FLAGS` is `os.O_RDONLY | os.O_NOFOLLOW` without `os.O_NONBLOCK`: probing a FIFO at `read_regular_bytes(fifo)` hung indefinitely (`V4_FIFO_HANG_CONFIRMED: blocked open() until 2s timeout!`). Additionally, `fh.read()` (`:280`) has no `max_bytes` cap, intermediate parent checks are check-then-open (`:290-296`), and default `root` uses `.resolve()` (`:1027`).

### Finding 4 (MED): Substring-Only `verify_cuda_scale_tokens` Accepts Comments & Dead Code
- **Locations:** `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py:60-68, :540-547`
- **Live Reproduction:** `verify_cuda_scale_tokens` checks `tok in kernel_text` without stripping comments or binding functions: passing `// 0.0625f\n// 0.17677669529663688f\n__global__ void fake() {}` returned **`{'cuda_and_study_scale_tokens_verified': True}`** live.

### Finding 5 (MED/LOW): Error-Handling Scope & Energy Key False Positive
- **Locations:** `cuda/v4_monarch2/verify_holosphere_v4_monarch2.py:216, :1036`
- **Details:** While `ast.parse` deep parens (`V4_DEEP_AST_RC=2`), parent dir `000` `os.open` (`V4_PERM_RC=2` -> `MISSING_FILE`), and non-canonical JSON (`V4_DEEP_JSON_RC=2`) exited `RC=2`, `main()` (`:1036`) catches only `V4Monarch2VerifyError` (leaving raw `os.read` `OSError`, `MemoryError`, or AST `RecursionError` uncaught -> `RC=1`). Additionally, `is_forbidden_energy_key_name('empowerment_score')` returned **`True`** (`:216` `'power'` substring).
