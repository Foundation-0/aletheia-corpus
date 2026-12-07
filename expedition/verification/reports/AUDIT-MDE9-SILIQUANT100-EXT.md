# AUDIT-MDE9-SILIQUANT100-EXT — Cross-Family Sign-Off Audits of `siliconcordat/mde#9` & `Moissanite-Labs/siliquant#100`

- **Report ID:** `AUDIT-MDE9-SILIQUANT100-EXT`
- **Date:** 2026-11-25
- **Targets:**
  - **Target 1 (`siliconcordat/mde#9`):** `publish/siliconcordat-mde-hardening/` (`fix/failclosed-seam-broker-depth-and-determinism @ 4e8944aaf491a46c00153213b9350cc85c40b1b6` atop `a4c211248f8a0256a90dfa4823446420ad629e53`)
  - **Target 2 (`Moissanite-Labs/siliquant#100`):** `publish/siliquant-s74-hf-publisher/` (`feat/s74-siliquant-hf-v1-publisher @ e1dd2830df483f474206a3e901e3d0e5fb054ded` atop `27cc8aa3461d360466325c6cc692929675081e68`)
- **External Collaborator Provenance:**
  - **Target 1 (`mde#9`):** Zhipu GLM 5.3 (`zai-glm-5-3`, Mistral Vibe CLI `vibe 3.1.4`, session `b7c74fde-fd3f-ed9e-0be6-be89b3d68a59`, strict read-only `--enabled-tools bash --enabled-tools read_file`, `CARGO_TARGET_DIR` isolated & cleaned afterward, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`).
  - **Target 2 (`siliquant#100`):** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, strict read-only `--disallowed-tools search_replace`, CPU-only `CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`). *(Initial `qwen4-max` attempt aborted cleanly `RC=55` before running tests after a shell cleanup invocation matched Qwen `"edit"` rule.)*
- **Verdict:** **Target 1 (`siliconcordat/mde#9`): `VERIFIED_WITH_NITS` (`0` blockers) | Target 2 (`Moissanite-Labs/siliquant#100`): `VERIFIED_WITH_NITS` (`0` blockers)** — Both commits are DCO-signed, leave clean working trees (`0` `__pycache__`, `0` weights), merge cleanly with `origin/main` (`RC=0`), pass all compiler/ASan/multi-mode test gates (`36/36 cargo test -D warnings` + `38/38 mde integrity`; `19/19 ×4` `test_siliquant_hf_exporter.py` with `0` ASan errors across stock UAR and `--param=asan-use-after-return=0`), and pass `aletheia audit-check --strict-ancestors --safety-scan`.

---

## 1. Target 1 — `siliconcordat/mde#9` (`4e8944aa` atop `a4c21124`) — **`VERIFIED_WITH_NITS`**

| Check | Result | Receipt |
|---|---|---|
| `git status --porcelain` pre & post | Empty (`0` `__pycache__`) | `/tmp/mde9_target` & `/tmp/mde9_repo` cleaned |
| DCO, ancestry & diffstat | `Signed-off-by: shahid arifuddin`, `0 1`, `9` files `+1697/-134` | `.gitignore` un-ignores `Cargo.lock` (`549` L, `tree-sitter-language 0.1.5`); `SHA256SUMS` **`38/38`** `0` mismatches |
| Leaks / out-of-band model strings | `0 / 0` | Single regex match at `src/policy.rs:311` is intentional scanner rule |
| `git merge-tree HEAD origin/main` | **`RC=0`** (`080df387`) | Conflict-free (`refs/pull/*` #6/#8 absent locally) |
| `M1/M2/L8` Token & Eval Store | `PASS` | `evals_by_packet: Mutex<BTreeMap<String, u64>>` (`:170`), `atomic_write_bytes` before `*eval_map = next_map` (`:695-704`, `1447-1476`), `ERR_TOKEN_STORE` fail-closed on missing/corrupt/symlink/digest/rollback (`:1612-1675`) |
| `M3/L1/L3` Fail-Closed Traversal & Hashing | `PASS` | `symlink_metadata`/`?` (`0` `.flatten()`/`.is_dir()`/`if let Ok` swallows), domain-framed 8-byte BE path-length prefixes `mde-workspace-tree-v1\0` & `mde-oracle-tree-v1\0` (`:1788-1855`) |
| `M4/L2/L4/L5/L6/L9` Rollback, Diff & Depth | `PASS` | `ProjectRollbackGuard` (`:1411-1442`), `git diff --no-ext-diff --no-textconv --full-index --binary` (`:1693-1699`), `MAX_JSON_DUP_DEPTH = 128` (`>= 128` rejects 129th container, `:748/799`), `uid == 0` DAC skip log (`:2017`) |
| `RUSTFLAGS="-D warnings" cargo test` | **`36/36 PASS` (`0` warnings)** | `1` unit + `19` conformance + `9` hardening_regression + `7` real_corpus |
| CLI Integrity & Guards | `PASS` | `mde integrity --verify` (`38/38` `ok=true`), `mde seam-verify` (`ok`), `mde guard PROTOCOL.md README.md PLAN.md` (`3` files, `315` L, `clean`), `aletheia audit-check src --strict-ancestors --safety-scan` **`PASS`** (`11` files, `0` findings) |

- **Non-Blocking Nits (`0` Defects):** `mde guard --code-audit src` scans `.py`/`.json` (`0` files on Rust `src/`, covered behaviorally by `36` Cargo tests); `atomic_write_bytes` does not fsync parent directory post-rename; local toolchain is `rustc 1.100.0` (sub-1.85 MSRV across all `63` lock packages verified by inspection rather than a `rustc 1.85` compiler run); `refs/pull/{6,8}` absent locally.

---

## 2. Target 2 — `Moissanite-Labs/siliquant#100` (`e1dd2830` atop `27cc8aa3`) — **`VERIFIED_WITH_NITS`**

| Check | Result | Receipt |
|---|---|---|
| `git status --porcelain` & Weights | Empty pre/post; `0` tracked `*.safetensors`/`*.bin` | Clean working tree |
| DCO, ancestry & diffstat | `Signed-off-by: shahid arifuddin`, `0 1`, `8` files `+180/-48` | `siliquant_dequant.py` blob `10b0c1678a26e5cfe9b45beec26285c74f598092` (SHA-256 `468daf7261b6d8fb4a2ae435bf39abf6fbc85f02da94e35806531037ff29f794`) |
| Leaks & Mergeability | `0` leaks added; **`merge-tree RC=0`** (`5f18fd24fc2f94247dbaae6ec4343a696f8a56c9`) | `OVERLAP_WITH_S74_DIFF=0` across PRs `#112, #111, #103, #101, #67, #98, #97` |
| Code, ASan & Guard Scope | `PASS` | `kernels/avx512_a16_blockh4.c` `.rodata` `static const int8_t` LUTs + register reductions (`0` stack ZMM arrays); `_guard_output_dir` + `test_s74_f8` cover workspace/repo/`.git`/`checks/claim_ledger.py`; `torch.set_num_threads(1)`; clear `A_16` unpack vs receipt SHA-256 tamper integrity, Wave-1A `b391f4f3`, `expected_benchmarks`, & static `ptxas` scoping (`nvcc` not re-executed on GPU) |
| `test_siliquant_hf_exporter.py` (`×4`, CPU-only) | **`19/19 OK ×4`** | `-I -B`, `-I -O -B`, `-I -B -W error`, & `OMP_NUM_THREADS` unset using venv Python; **ASan error count `0`** across stock GCC ASan (`detect_stack_use_after_return` active) and `--param=asan-use-after-return=0` |
| Repo Governance Checks | **`3/3 PASS`** | `checks/claim_ledger.py` (`none` rule breaks), `checks/number_trace.py` (`rc=0`), `checks/plan_before_data.py` (`0` pre-plan records) |
| `aletheia audit-check` | **`PASS`** (`R4 19/19 ×3`) | Passed with venv Python + relative `--scripts test_siliquant_hf_exporter.py` (`9` files, `leaks=0, safety=0, ancestors=0, bare_asserts=0`, stdout bit-identical) |

- **Non-Blocking Nit (`0` Defects):** `audit-check` requires relative script basename (`test_siliquant_hf_exporter.py`, not study-prefixed `studies/.../`) and the `torch`-enabled venv interpreter for the R4 script replay gate.
