# External & Deterministic Delta-3 Audit — `silikernels#12` `H19d` Folded-FWHT SMEM Canary (`#4106`)

- **Timestamp (UTC):** `2026-11-26T19:44:00Z`
- **Target Repo & Commit:** `publish/silikernels-h19d-smem-canary` (`feat/sm86-smem-canary-and-folded-fwht-head @ 1ea10de5db9c64662776d7e1872fa2b5afa3ce95`, strict `+1` off pushed `PR #12 @ 2c8181f8290f`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `.cu`/`.mk`/`bpb_study.py`/`receipts/*` bit-identical)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `grok 1.0.92` (`grok-4.7-build-fast`, read-only archive snapshot, `3,763 B`, `RC=0` — disjoint from Delta-2 `muse-wonder-full-1.0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check --strict-ancestors`, `3× -I` CLI & R5 suite, dual `aletheia mutate`, `92`-site `BoolOp` sweep, and live FIFO/ancestor-symlink/`4400d` `PYTHONINTMAXSTRDIGITS=0`/bad-UTF8/non-canonical probes
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 2` non-blocking notes)

---

## 1. Audited Artifact SHA-256 Manifest (`10` Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-smem-canary-folded-fwht.yml` | `9ef5ed1df46a385df0df0816e75aa5e39af63eebf66e625bbcabf5e0a4087e9b` |
| `cuda/sm86/README_SMEM_CANARY_FOLDED_FWHT.md` | `a4a1ba0996e272146f6c1035d576cc00b213d0a96c724273d2d151a828d9f9b8` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht.mk` | `085168339d6f37d4a08c28deb4b9978abf9c973892aec4785eda1a6b9280099d` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht_bench.cu` | `7a647bf7ffa7b61aa67ee2ca44288c184ca31ef0c70735fd35adfd753b89b67f` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht_sm86.cu` | `80f983ef9cf71f78a4735cf60c30662eabce3ef77da9c2f4b94824cf9aa6fc23` |
| `cuda/sm86/run_smem_canary_folded_fwht_bpb_study.py` | `2f31cba742b52a0af6741e569da5b8b3109b7ec753e3e19d10153ea00c4b50f2` |
| `receipts/smem_canary_folded_fwht_ptxas_receipt.json` | `42cdcd74097ef520390c7db5133deffee8057b70fc412feff2c826a0341b1b07` |
| `receipts/smem_canary_folded_fwht_results.json` | `36953f904f68517423bf897457b304582a0ccf5b87975455b7a7f82f388efb8f` |
| `verify/test_smem_canary_folded_fwht_r5.py` | `edef1b1fe7526610c5d1efe5b01d6d43d2071fd6002567a490b68f04aac2fa4d` |
| `verify/verify_smem_canary_folded_fwht.py` | `3a3ba1362468e0d07ea5592d9119af1b690cc256fc70545f2c8351745228c497` |

---

## 2. Deterministic, Mutation, & Live Hardening Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts verify/verify_smem_canary_folded_fwht.py verify/test_smem_canary_folded_fwht_r5.py` | **`PASS`** (`passed: True`) |
| `3× -I` CLI Parity | `python3 {-I -B, -I -O -B, -I -B -W error} verify/verify_smem_canary_folded_fwht.py --check --require-verdict CONFIRMED --json` | Bit-identical stdout SHA-256 `9a2297c392a6d88cb6d5a5ac0c913eadd281bb0b496242ee1fddd070371df79a` ×3 |
| R5 Unit & Tamper Suite | `python3 -I -B verify/test_smem_canary_folded_fwht_r5.py -v` | **`5/5 OK`** (`9.859s`) |
| Dual `aletheia mutate` | `mutate verify/verify_smem_canary_folded_fwht.py --max-mutants 0 --timeout 35 --workers 4` (`default` & `--guards require_ok`) | **`207/207 = 100.0%` KILLED** (`default`) & **`207/207 = 100.0%` KILLED** (`require_ok`), `0` survived |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `verify_smem_canary_folded_fwht.py` | **`92/92 = 100.0%` KILLED** (`0` survived) |
| Live CLI Boundary Probes | `--repo-root` replaced with FIFO (`NOT_REGULAR_FILE`), symlinked root (`SYMLINK_FORBIDDEN`), `4400`-digit JSON under `PYTHONINTMAXSTRDIGITS=0` (`READ_OR_PARSE_ERROR`), invalid UTF-8 (`READ_OR_PARSE_ERROR`), non-canonical `400`-digit JSON (`RAW_JSON_NOT_CANONICAL`) | All exit **`RC=2`**, structured JSON error, zero Python tracebacks |

---

## 3. Closure of Prior Delta-2 Findings

1. **Prior HIGH #1 (`verify_pure_q_ast`):** Closed (`verify/verify_smem_canary_folded_fwht.py:170-420`, `_mod_small` pure-subtraction helper eliminates `%`, predicate-only `type()`, restricted modules/attrs, `Fraction` AST bounds & shadowing checks).
2. **Prior HIGH #2 (Corpus digest pinning):** Closed (`verify_results_receipt` `:1027-1032` + `_verify_bpb_study_corpus_pins` AST check `:1217-1234` matching `run_smem_canary_folded_fwht_bpb_study.py:37-39`).
3. **Prior HIGH #3 (`dir_fd` traversal & self-read):** Closed (`_read_rel_bytes_under_root_nofollow` component `O_DIRECTORY|O_NOFOLLOW` + leaf `O_NOFOLLOW|O_NONBLOCK` `:337-403`; `_read_self_source_nofollow` `:408-416`).
4. **Prior MED/LOW #4 (Energy policy, `main()` `RC=2`, CI SHA pins, CUDA doc parity):** Closed (`wattage: 45` rejected, `empowerment_score` allowed `:216-218`; `MAX_Q_DIGITS=1024`, `MAX_JSON_DEPTH=64`, `OSError`/`UnicodeDecodeError`/`RecursionError` wrapped `:301-331,:423-439,:1291-1301`; `.github/workflows/verify-smem-canary-folded-fwht.yml:19-21,:38-39` full 40-hex SHAs & self-included hygiene grep; `README_SMEM_CANARY_FOLDED_FWHT.md:28` matches `atomicCAS(&smem_cta_diag, 0u, diag)` & logical `.sys` update accounting).

---

## 4. Non-Blocking Observations (`LOW 2`)

1. **`verify/verify_smem_canary_folded_fwht.py:408-416`:** `_read_self_source_nofollow` checks only the immediate parent directory rather than walking ancestors via `O_DIRECTORY` (the repo reader walk at `:356-403` enforces full component walk).
2. **`cuda/sm86/run_smem_canary_folded_fwht_bpb_study.py:473-479`:** `--allow-custom-corpus` can skip study-time pins during interactive experiments, while the committed verifier unconditionally rejects unpinned corpus digests.

---

## 5. Verdict

**`PASS`** — All `4/4` Delta-2 blocking findings verified closed across code, CUDA/SECDED parity, live failure probes, `207/207` dual mutation, `92/92 BoolOp`, `3× -I`, `audit-check`, and disjoint `grok-4.7-build-fast` external audit (`0` HIGH/MED blockers). Ready for `silikernels` `PR #12` update (`#4106`).
