# AUDIT-HOLOSPHERE-ISSUE4-EXT — Cross-Architecture Verification Report (`Moissanite-Labs/holosphere#4`)

- **Target Repository / Branch:** `Moissanite-Labs/holosphere` (`isPrivate == false`) — `publish/holosphere-issue4-followups` (`#4`)
- **Evaluated Commit:** `7c5d3de7b6f04907e7081ffdec612661adc4ebb5` (DCO `Signed-off-by` present; `17 files changed, 835 insertions(+), 89 deletions(-)`)
- **Timestamp (UTC):** `2026-11-26T09:44:30Z`
- **Verdict:** **`NEEDS_FIX`** (Unanimous `NEEDS_FIX` across both independent external reviews + live reproduction)
- **External Review Provenance (`SOP-11` zero-model/harness-pollution prompts, read-only):**
  1. **Mistral Vibe CLI (`vibe 3.1.4`, `--model deepseek-v4-1-flash-1017`):** Session `9ddee695-5295-43a6-e4cc-caa179a2e7c8` (resumed output `14,047 B`) -> **`NEEDS_FIX`**
  2. **Claude Code CLI (`claude 2.1.332`):** Session `18dff0ba-f6c1-4096-b81d-ca7040b99219` (resumed output `14,095 B`) -> **`NEEDS_FIX`**

---

## 1. Executive Verdict & Blocking Finding (`B1`)

All `30/30` Python suite tests, `15/15` Lean R5 tests (`51/51` live `Lean 4.36.0` proofs across `5` modules), offline `40/40` CUDA `0 B` spill builds (`nvcc 13.4.92`), `100.0%` mutation scores across all three hardened modules (`ptxas_check.py`, `chunk32_ops.py`, `holosphere_lean_oracle.py`), `audit-check PASS`, and both `merge-tree` conflict checks pass cleanly (`PRE == POST`, zero repo drift).

However, **one owner-policy blocker (`B1`)** must be resolved before public merge, alongside non-blocking robustness advisories (`A1`–`A5`).

### Blocker `B1` — Uncontrolled Laptop `mJ/tok` Energy Claims Under Zone-B Framing (`README.md:56, 58, 60, 70, 71, 72`; `holosphere/kernels/csrc/README.md:7, 13, 31`)
- **Policy Requirement:** Uncontrolled laptop RTX 3080 (`GA104M`) `mJ/tok` and `W` readings must NEVER be presented as controlled public facts or hardware-stamped Zone-B energy certificates — they must either be removed or explicitly labeled as uncontrolled laptop telemetry, with Zone-B scoped to source binding and functional/determinism provenance only.
- **Finding:** `README.md:56, 58, 60, 70, 71, 72` and `holosphere/kernels/csrc/README.md:7, 13, 31` present `0.4105 mJ/tok`, `0.989 mJ/tok`, `1.431 mJ/tok`, and `0.80×` / `0.76×` `mJ/tok` reductions under `"mlos Zone-B hardware-stamped"` / `"Zone-B Stamped"` framing. A repo-wide scan shows `0` matches for `uncontrolled`, `laptop`, or `mobile`; added lines (`README.md:58`, `holosphere/kernels/csrc/README.md:31`) soften `0.4105 mJ/tok` only to `"author-reported ... measurement claims"` while leaving Zone-B energy stamping intact. (`lean/README.md` is clean.)
- **Required Fix:** Remove uncontrolled laptop `mJ/tok` / `W` claims (or explicitly relabel any retained readings as uncontrolled laptop telemetry excluded from hardware-stamped Zone-B certificates) across `README.md` and `holosphere/kernels/csrc/README.md`, scoping Zone-B strictly to source binding and functional/determinism provenance.

---

## 2. High & Medium Non-Blocking Advisories (`A1`–`A5`)

- **`A1` (`holosphere/kernels/ptxas_check.py:65-74` — fail-open spill parser, reproduced live):** If a non-zero spill / stack-frame line precedes the first `Compiling entry function ...` header or is overwritten by a later stats line in `ptxas` stderr output, `ptxas_check.py` fails open rather than failing closed on any non-zero spill/frame line.
- **`A2` (`lean/verify_holosphere_lean.py:55, 59, 61` — static Lean check vs. live Lean bypasses):** Static `lean4_rule_hits` checks can be bypassed by `decide (native := true)`, `@[simp] axiom bad : False`, `bv_check`, `Lean.ofReduceBool`, and `attribute [implemented_by f] g`. Note that `--verify-all-lean` (`51/51` live `Lean 4.36.0`) catches axiom/kernel escapes on checked theorems, whereas static-only `--check` misses those patterns.
- **`A3` (`.github/workflows/ci.yml` — Action pinning & cache SHA verification):** `ci.yml:18-19, 53-54` pin actions by mutable tags rather than immutable commit SHAs (`ci.yml:59` uses a SHA), and cache hits skip re-checking cached artifact SHA-256 digests.
- **`A4` (`holosphere/kernels/csrc/` — PTX receipt coverage):** `verify_all_40_receipts` / `make cuda-verify-ptxas` verifies pinned receipts for `13/40` kernels (`27` SU(2) kernels are compiled cleanly via `make cuda-build-all` with `0 B` spill, without separate pinned JSON receipts).
- **`A5` (`tests/` fixture & temp hygiene):** `128` test fixture inputs collide to `64` unique hashes (`0`/`0.0`/`-0.0`); `test_04` uses a legacy `mkdtemp` pattern.

---

## 3. Deterministic Gate, Offline CUDA, Lean 4.36.0 & Mutation Matrix (`PRE == POST` Verified)

| Gate / Check | Command / Scope | Result |
|---|---|---|
| Snapshot Integrity | `72` tracked files `PRE == POST`, `DIRTY=0`, `ELF=0`, `PYC=0` | **PASS** (`0` diff) |
| Full Suite (3-mode) | `tests/run_all.py` ×3 (`-I` modes, venv torch Python) | **PASS** (`30/30, skipped=0` ×3; `5fcd9e042b4cb4dba6272a10d298c61d00813033ee47a775f73cd8bc929eedb5`) |
| Lean R5 Suite (3-mode) | `lean/test_holosphere_lean_r5.py` ×3 (`-I` modes) | **PASS** (`15/15 OK` ×3: `148.6s`, `139.8s`, `151.0s`) |
| Live `Lean 4.36.0` Replay | `make lean-verify` (`5` modules, `--verify-all-lean`) | **PASS** (`51/51` live `Lean 4.36.0`) |
| Offline CUDA `ptxas` Receipts | `make cuda-verify-ptxas` (`13/40` pinned receipts) | **PASS** (`RC=0`) |
| Offline CUDA 40-Kernel Build | `make cuda-build-all` (`nvcc 13.4.92`, `40/40` kernels) | **PASS** (`40/40` `0 B` spill) |
| Mutation (`ptxas_check.py`) | `aletheia mutate holosphere/kernels/ptxas_check.py` | **PASS** (**`22/22 = 100.0%`**) |
| Mutation (`chunk32_ops.py`) | `aletheia mutate holosphere/chunk32_ops.py` | **PASS** (**`49/49 = 100.0%`**) |
| Mutation (`holosphere_lean_oracle.py`) | `aletheia mutate lean/holosphere_lean_oracle.py --failfast` | **PASS** (**`20/20 = 100.0%`**, `null_mutant: passed`, `survived: 0`, `truncated: false`) |
| Repo Static/Lean Audit | `aletheia audit-check` | **PASS** (`72` files, `5` Lean) |
| Merge Conflict (`origin/main`) | `git merge-tree --write-tree` vs `origin/main` | **PASS** (`RC=0`, `abaef30aa3ffee9c7d734f7fe694ed19af78d61d`) |
| Merge Conflict (`origin/pr-5`) | `git merge-tree --write-tree` vs `origin/pr-5` | **PASS** (`RC=0`, `266675c2179b0f4197e03a186f83ca4d4d70beaf`) |
