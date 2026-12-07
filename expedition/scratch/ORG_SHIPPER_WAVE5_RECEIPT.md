# Org Shipper Wave-5 Receipt — 4 Cross-Org PRs (`18/18` Live CI Green) + SOP-8 `aletheia-corpus` Pass #121

- **Worker:** `org-shipper-wave5` (Board Brief `#7161`, Build-in-Public PR-First Wave 5)
- **Date (UTC):** `2026-12-06 14:18Z`
- **Spend & Guardrails:** `$0.00` live spend, Erlang `K-06` enforced strictly (`1` `lake`/`leanchecker` process at a time), `0` secrets, `0` Meta `HOLD_PRIVATE_TOS` raw outputs, `0` host-path literals, `0` internal IDs in external PRs/READMEs/Lean headers, `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/`, `0` duplicate `codeql.yml`, mandatory `apros` prose applied across every external surface.

---

## Summary Table (4 Org PRs — `18/18` Live CI `PASS`, `4/4` `OPEN` & `MERGEABLE`)

| # | Repository | PR URL & State | Base | Branch & Head SHA | Tracker / Issue | Scope & Verification | Live CI |
|---|---|---|---|---|---|---|---|
| 1 | `Moissanite-Labs/sili-vertical` (public) | https://github.com/Moissanite-Labs/sili-vertical/pull/2 (`OPEN`, `MERGEABLE`) | `main` | `feat/frontier-physical-operators` @ `b598c6fbff0eed7ca9acbb33169811661fa6d507` | [`#1`](https://github.com/Moissanite-Labs/sili-vertical/issues/1#issuecomment-7458762987) | 6 frontier operators (`TJI`, `KKT lambda*` `3.1724x`/`2.1786x`, `Brocot`, `Oswatitsch 1/N^2` + `Whitcomb`, `Inline-6 ES`, `Had64 cavitation`) + `TensorTileICGraph` + `ci-cpu.yml` | **`3/3 PASS`** |
| 2 | `Foundation-0/incentre-lattices` (public) | https://github.com/Foundation-0/incentre-lattices/pull/116 (`OPEN`, `MERGEABLE`) | `main` | `feat/brocot-unimodular-lattices` @ `3ffcafefaa508681c58cac391fb66b4b96e22b38` | [`#103`](https://github.com/Foundation-0/incentre-lattices/issues/103#issuecomment-7458763238) | `BrocotUnimodularLattices.lean` **`158/158 []`** Pure-`Init` Lean `4.36.0` (`2/2 leanchecker --fresh RC=0`) + exact-$\mathbb{Q}$ Pell & Gauss–Lagrange verifier (`17d325fb...`) | **`6/6 PASS`** |
| 3 | `Proven-Commons/mcproof` (public) | https://github.com/Proven-Commons/mcproof/pull/21 (`OPEN`, `MERGEABLE`) | `#19` (`fix/pr3-r12-lean-harness-lineage-and-env-scrub`) | `feat/kkt-repair-budget-issue12` @ `d4b8f24b435126435e7c1e48567a50d62362f0e9` | [`#12`](https://github.com/Proven-Commons/mcproof/issues/12#issuecomment-7458768823) | Exact-$\mathbb{Q}$ KKT co-state $\lambda^*$ `allocate_kkt_repair_budgets` + deadband coupled to Issue `#12` gap gate (`61/28`, `0` swaps, `5/5x3` + full `pytest`) | **`6/6 PASS`** |
| 4 | `aska-physical/venturi-collars` (public) | https://github.com/aska-physical/venturi-collars/pull/7 (`OPEN`, `MERGEABLE`) | `main` | `feat/venturi-physical-operators` @ `04c319c7cb78e65b8087b397833bb4e7a01fbd90` | [`#4`](https://github.com/aska-physical/venturi-collars/issues/4#issuecomment-7458769097) | Add-only `MODEL`/`CHECKER` exact-$\mathbb{Q}$ porpoise clamp, coprime `gcd(B,V)=1` (`64/1`), Oswatitsch/Whitcomb, Betz `16/27`, Had4 cavitation (`6/6` controls, `edd5714a...`) | **`3/3 PASS`** |

---

## 1. Target 1 — `Moissanite-Labs/sili-vertical#2` (6 Frontier Operators + `TensorTileICGraph` + CPU CI)

- **PR / Commit:** https://github.com/Moissanite-Labs/sili-vertical/pull/2 (`feat/frontier-physical-operators` @ `b598c6fbff0eed7ca9acbb33169811661fa6d507`, `4` files changed, `MERGE_TREE_VS_MAIN=CLEAN`)
- **Tracker Update:** https://github.com/Moissanite-Labs/sili-vertical/issues/1#issuecomment-7458762987
- **CodeQL Default Setup:** `"not-configured"` (`0` `codeql.yml` added).
- **Live GitHub Actions CI:** **`3/3 PASS`** (`ci-cpu.yml` across Python `3.11`, `3.12`, `3.13`: `make test-cpu` C11 ASan/UBSan + `make lib` + `test_frontier_operators.py` + `test_eka1_adapter.py` + `test_sili_vertical.py` across `-I -B`, `-I -O -B`, `-I -B -W error`).
- **Verified Capabilities (`src/sili_vertical/frontier_operators.py` + `tests/test_frontier_operators.py`):**
  1. TJI multi-jet distributed covering (`ceil(R/M)` `48 -> 6`, `8/1` gain; Proof-DAG `M=8` `0.93` vs `M=1` `0.16` and clustered `0.16` = `5.8125x`) wired into `TensorTileICGraph` (`DUP` shared prefix + Center-2 `ERA` pruning saving `7 * 4096` FLOPs on `g_somatic=0`).
  2. Exact dyadic-$\mathbb{Q}$ KKT co-state $\lambda^*$ bit allocator (`92/29 = 3.1724x` distortion drop across 32 layers at 128 bits, `0` improving swaps, `1/1` homogeneous null, `14.01x` inverted penalty), adaptive repair-turn allocator (`61/28 = 2.1786x`), and $\eta=4/5$ harvest deadband (`0/1` inside $5/4$ spread, `2/1` active at $10/6$).
  3. Stern–Brocot $SL(2,\mathbb{Z})$ rational scales (`32/32` wins vs dyadic: `52.52x` Q256, `197.79x` Q1024; `0/1` Cayley circle drift; `355/113` prime-smoothness obstruction at `wheel_cap=64`).
  4. Oswatitsch $1/N^2$ multi-stage convexity (`7/4` skew penalty, `C(16) > C(6)` overhead knee) + Whitcomb throat curvature (`46/1 -> 0/1`), Inline-6 mirror-symmetric $k=1,2$ antithetic ES (`<1e-14` residual, `>4,400x` MSE cut vs IID & `>7,000x` vs Inline-4; retaining `k=3`, Inline-4 `k=2`, and non-mirror moment obstructions), and Hadamard-64 cavitation shroud (`29.25x` margin lift, `7.75x` 4-bit MSE cut vs `1.0x` matched-norm permutation null).
- **Local Verification:** `make test-cpu` PASS, `NVCC= make lib` + `test_frontier_operators.py` `9/9 x 3` OK + `test_eka1_adapter.py` `25/25` + `test_sili_vertical.py` (`c79d026a...`) PASS, `aletheia audit-check --safety-scan` PASS (`0` findings), `PYCACHE=0`.

---

## 2. Target 2 — `Foundation-0/incentre-lattices#116` (`BrocotUnimodularLattices`, `158/158 []` Pure-`Init` Lean `4.36.0`)

- **PR / Commit:** https://github.com/Foundation-0/incentre-lattices/pull/116 (`feat/brocot-unimodular-lattices` @ `3ffcafefaa508681c58cac391fb66b4b96e22b38`, strictly add-only `10` files under `studies/brocot-unimodular-lattices/` + `.github/workflows/verify-brocot-unimodular-lattices.yml`, `MERGE_TREE_VS_MAIN=CLEAN`, zero edits to locked `verify.py` / `results/` / `certificates/` / `commitment/`)
- **Tracker Update:** https://github.com/Foundation-0/incentre-lattices/issues/103#issuecomment-7458763238
- **CodeQL Default Setup:** `"not-configured"` (`0` `codeql.yml` added).
- **Live GitHub Actions CI:** **`6/6 PASS`** (`3/3` Pure-`Init` Lean `4.36.0` + `VerifyAxioms.lean` diff + `leanchecker --fresh` + `3x -I` Python verifier/tests + `3/3` `make verify` across Python `3.11`, `3.12`, `3.13`).
- **Verified Scope:**
  - `BrocotUnimodularLattices.lean`: **`158/158` literal `[]` axioms** (`0` Mathlib, `0` warnings, `2/2 leanchecker --fresh RC=0`) certifying `SL(2,Z)`/`GL(2,Z)` algebra, inductive Stern–Brocot path unimodularity (`brocotEval_det_one`), exact mediant bracketing, 2D Gram-matrix congruence invariance (`gramDet_congruence`), Gauss–Lagrange shear/swap invariance, silver-ratio Pell identity $Q_n^2 - 2 P_n^2 = (-1)^n$ & consecutive unimodularity bridging to incentre $r = \sqrt{2}-1$ and $t^* = 2-\sqrt{2}$ in $\mathbb{Z}[\sqrt{2}]$, Cayley circle identity, and constructive obstructions (`dyadic_third_obstruction_nat`, `singular_det_zero_collapses_gram`, `prime_113_not_two_wheel_smooth_64`).
  - `verify_brocot_lattices.py` (`payload_sha256: 17d325fb56041cb9d28354a30e9363db3fc5243153baa0b4507f07b49be05d37`, `3x -I` stdout `b95945f5d489b71b...`, zero floats, zero `/` true-div): `32/32` Brocot wins (`>52.519x` Q256, `>197.791x` Q1024), `17` Pell convergents, `12` Gauss–Lagrange reductions preserving covolume & Minkowski bounds, `6/6` planted faults rejected; `test_brocot_lattices.py` `5/5 x 3` OK; `aletheia audit-check --safety-scan --lean-audit` PASS (`0` findings); `DOT_LAKE=0`, `PYCACHE=0`.

---

## 3. Target 3 — `Proven-Commons/mcproof#21` (Issue `#12`: Exact-$\mathbb{Q}$ KKT Adaptive Repair-Turn Budgeting)

- **PR / Commit:** https://github.com/Proven-Commons/mcproof/pull/21 (`feat/kkt-repair-budget-issue12` @ `d4b8f24b435126435e7c1e48567a50d62362f0e9`, stacked cleanly on `#19` `fix/pr3-r12-lean-harness-lineage-and-env-scrub`, `2` files changed, `MERGE_TREE_VS_PR19=CLEAN`)
- **Tracker Update:** https://github.com/Proven-Commons/mcproof/issues/12#issuecomment-7458768823
- **CodeQL Default Setup:** `"configured"` (`0` workflow files added/touched).
- **Live GitHub Actions CI:** **`6/6 PASS`** (`bar / bar`, `standalone (ubuntu-24.04)`, `standalone (windows-2022)` across both `push` and `pull_request`).
- **Verified Capabilities (`src/mcproof/repair_loop.py` + `tests/test_kkt_repair_budget_issue12.py`):**
  - `allocate_kkt_repair_budgets(...)`: exact `int`/`Fraction` discrete KKT water-filling allocator coupling per-family priority strictly to `prior_gap_summary` (`1 + g_rej/o_pass` ineligible, `2` unmeasured, `1` eligible; `0` current-split label leakage), certifying `kkt_threshold_holds` & `improving_swaps == 0` (`61/28` gain on 16-item benchmark; `1/1` homogeneous null).
  - `evaluate_kkt_harvest_deadband(...)`: exact `0/1` block inside $\eta$-deadband.
  - `run_repair_split(...)` integration with crash-safe `_checkpoint_record_valid` invalidation: beats uniform `2/4` -> `3/4` at `8` total turns and `4/4` at `9` turns on a deterministic `#12`-shaped synthetic split (honestly scoping real-model public-split rerun as open).
- **Local Verification:** `5/5 x 3` isolated KKT tests OK, full repo `pytest -O -B -W error` `0` failures, `lineage --verify` PASS, `leak_audit.py` PASS, `build_final_receipt.py` + `git diff --exit-code verification/VERIFICATION_RECEIPT.json` CLEAN, `aletheia audit-check --safety-scan` PASS (`0` findings).

---

## 4. Target 4 — `aska-physical/venturi-collars#7` (Add-Only `MODEL`/`CHECKER` Exact-$\mathbb{Q}$ Physical Operators)

- **PR / Commit:** https://github.com/aska-physical/venturi-collars/pull/7 (`feat/venturi-physical-operators` @ `04c319c7cb78e65b8087b397833bb4e7a01fbd90`, strictly add-only `4` files under `studies/venturi-physical-operators/` + `.github/workflows/verify-venturi-physical-operators.yml`, `MERGE_TREE_VS_MAIN=CLEAN`, zero edits to root `verify.py` or `results/certificate.json`)
- **Tracker Update:** https://github.com/aska-physical/venturi-collars/issues/4#issuecomment-7458769097
- **CodeQL Default Setup:** `"not-configured"` (`0` `codeql.yml` added).
- **Live GitHub Actions CI:** **`3/3 PASS`** (Python `3.11`, `3.12`, `3.13`: exact-$\mathbb{Q}$ AST/hygiene check + root `15/15` tests + `3x -I` bit-exact verifier + `4/4 x 3` unit tests).
- **Verified Capabilities (`payload_sha256: edd5714a487a688902e7d87ffc86212ea5a9eeb92b6581d798eefc8b01ee9174`, `3x -I` stdout `4344eee105d51e4a...`):** Venturi porpoising `15/1` vs `0/1` floor clamp, coprime `gcd(B,V)=1` (`8/1` amp / `64/1` tonal power cut for `(7, 11)` vs `(8, 8)`), Oswatitsch $1/N^2$ (`7/4` skew, `C(16) > C(6)` knee) + Whitcomb `46/1 -> 0/1`, Betz `16/27` across `97` points + `8/27` choking + `a=2` domain necessity, Had4 cavitation shroud (`-2 -> +10`), `dock#8` gate rejecting `6/6` planted fault controls; `aletheia audit-check --safety-scan` PASS.

---

## 5. SOP-8 `Foundation-0/aletheia-corpus` Secret-Scrubbed Pass #121 Sync

- **Repository / Branch / Commit:** `Foundation-0/aletheia-corpus` (`isPrivate: true`), `corpus/bulk-initial-import` @ `4de030421f4b87d8fe88f0cb12724142cebbc307` (pushed cleanly to `origin/corpus/bulk-initial-import`).
- **Stage Label:** `sync-dec06-wave4-wave5-frontier-pass121` (Swarm cutoff `#7164`, `7,160` board messages, `25` core agent transcripts, all `4` torus tracks integrated, Dec-06 Wave 3/4/5 frontier studies + receipts).
- **Exclusions Enforced (`0` Raw Meta Outputs):** Added `expedition/scratch/meta_wave2_synth/staged_phase2b` (plus existing `staged_phase2` and `staged/{results_chat,verified_outputs,archive_r6_canary}`) and active WIP `expedition/studies/pc-wsc-v2-cloud` to `EXCLUDED_NESTED_DIRS`, with explicit self-test coverage (`compile_aletheia_corpus.py --self-test` `PASS`). Independent grep across `CORPUS_MANIFEST.json` and `SHA256SUMS` confirmed **`META_RAW_HITS=0`**.
- **Independent Verification:**
  - `sha256sum -c SHA256SUMS`: **`16,234/16,234 OK`** (`16,235` total tracked files, `2,255,877,882 B` uncompressed, max single file `89,253,572 B` `< 95 MiB`).
  - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tools/compile_aletheia_corpus.py --verify-only`: **`3/3 valid=true`**, **`live_secrets_remaining=0`**, `recorded_redactions=604,111`.
  - `SECRET_SCRUB_RECEIPT.json` (`sha256: 9dabc7f3778d85dc84b10d1c45c8ba1557b918ff5e1e1d6abcc6cf0f43013f6f`): `post_scrub_verification.passed = True`, `live_secrets_remaining = 0`, `total_redactions = 604,111` across `1,296` files.
  - `SHA256SUMS` `sha256`: `8d23b8822581c2d1f75610b2135139a716f8ac374863735558707578948b0daa`.
  - `CORPUS_MANIFEST.json` `sha256`: `1b8c5c6eaff605cea82bccc5660dcec3f4a1496b9479b0e5189875883d665be7`.

---

## 6. Governance & Audit Updates

- Updated `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`Moissanite-Labs/sili-vertical#2`, `Foundation-0/incentre-lattices#116`, `Proven-Commons/mcproof#21`, `aska-physical/venturi-collars#7`).
- Appended `ORG-SHIPPER-WAVE5-DEC06` entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
