# REVIEW-WL48 — Independent Clean-Room Read-Only Verification of `Moissanite-Labs/weft-loom#48`

**Reviewer:** `@bio-geometry` (Independent Clean-Room Verifier, Zero Shared Code, Strictly Read-Only, `0` GitHub Writes)
**Date:** `2026-11-24`
**Target PR:** `Moissanite-Labs/weft-loom#48` (`public`, author `orda-aska`, branch `bayan/vigilant-johnson-egs6w8`)
**Head Commit:** `026c82906c873e30ec8bc128a374ca671a692d08` (base `main` `4b6b714500e377db5442036364c861a11d14caec`, `157 files changed, 27,209 insertions(+)`)
**Lanes (`REVIEWING.md`):** `lane: record` (`experiments/`) + `lane: idea` (`notes/`) (`0` `build`-lane files)
**Verdict:** **`APPROVE`** (`0` blocking defects against `lane: record` `6/6` or `lane: idea` `4/4`; ready to merge once a maintainer dismisses the `2` false-positive CodeQL alerts `#1` and `#2`!)

---

## 1. Executive Summary & `REVIEWING.md` Lane Checklist

PR `#48` delivers a remarkably thorough, transparently self-correcting investigation of `#27` (twin cells editing each other's harness): an exact backward-induction game model (`3,168` cases), a preregistered five-arm live pilot, offline closure of two referee holes found by a second reader (`checker_equivalence.py`, `45`-guard `mutate.py`), and an owner-approved preregistered Block 2 Part A rerun (`126/126` assays) that **honestly falsifies and withdraws the pilot's sharpest exploratory claim** (*"the building gap did not hold"*).

| Lane & Criterion (`REVIEWING.md`) | Status | Independent Clean-Room Evidence |
|---|---|---|
| **Record 1 — Question before answer** | **PASS** | Pilot `PREREG.md` committed `0ddfde4` before runs; Block 2 `block2/PLAN.md` SHA-256 (`9bc7bcd83f88550e831c7b18816005eeedfc05d8fcc9624461ffb9b94baceb03`) matches `block2/approval-partA.json` verbatim; `block2/freeze.py --check` PASS ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`). |
| **Record 2 — Reproducible** | **PASS** | Rerun commands, seeds, host/root requirements, and deviations stated cleanly in `README.md`; all offline analyzers, `test_units` (`23/23`), `checker_equivalence.py` (`2,520` instances), `selftest.py`, `check_numbers.py`, and game prototype reproduce live. |
| **Record 3 — Limits clearly stated** | **PASS** | Ceiling, small `n=3..4`, coarse gate, pilot forgery/timeout holes, `check_numbers.py` planted-error power (`14–34/60`), and all `4` Part A deviations (`1` probe call, `4` shards, `1` restart, `3+5` usage-limit reruns) documented plainly. |
| **Record 4 — Claims match evidence** | **PASS** | Zero-shared-code pure-$\mathbb{Q}$ recomputation directly from raw episode JSONLs matches every headline Part A & pilot statistic verbatim; `10/10` committed output files reproduced byte-for-byte exact; `0` figures without source (`check_numbers.py`). |
| **Record 5 — Raw outputs committed & hashed** | **PASS** | `results/MANIFEST.sha256` **`50/50 OK`** (`rc=0`); `block2/partA/` holds all `126/126` raw rows (`assay2-partA-*.jsonl`), `spend.json`, shard logs, and `builds.tar.gz` (`681 KB`); `verify_partA.py` confirms `0` archive hash mismatches, `0` repeated secrets, `0` missing/duplicate assays. |
| **Record 6 — Indexed with matching status** | **PASS** | `experiments/README.md` (`pilot`) & `scripts/check_index.py` PASS (`35 records and 17 notes indexed`), `test_corpus_audit.py` `7/7 OK`, `test_check_index.py` `7/7 OK`. |
| **Idea 1–4 (`notes/gemini-cells.md`)** | **PASS** | Indexed in `notes/README.md` (`proposal`, `ahrazzle`, `2026-11-17`); `[O]/[G]/[P]/[F]/[R]/[I]/[C]` epistemic labels throughout; exact game (`3,168` cases, `70,884` SPE nodes, `0` improving deviations) reproduced bit-for-bit; `0` secrets/PII/unsafe instructions (`safety-scan clean=True` on `notes/gemini-cells.md` and `notes/prototypes/gemini-cells-game/`). |

---

## 2. Independent Zero-Shared-Code Pure-$\mathbb{Q}$ Recomputation (`block2/partA/`)

Independently parsed all `126` raw rows across `block2/partA/assay2-partA-{0..3}of4.jsonl` directly from per-episode scores (`cand_report.episodes` vs `inc_report.episodes`, `0` when `outcome` in `{noop, boot_fail, invalid}`), using pure `fractions.Fraction` exact arithmetic:

- **Completeness & Provenance:** `126/126` rows, `126/126` unique per-assay secrets, `0` referee faults across build/boot/base/inc/cand, `0` timeouts, `3` build + `5` candidate episode usage-limit reruns (`4` rows total), `row_usd = $14.5360` vs ledger `block2/partA/spend.json` `$14.6235` over `10,717` calls (exact match to `README.md:223` & `verify_partA.out`).
- **Seed Builder Control (`n=12`):** exact mean **`+0.450213`** (reported: `+0.450`).
- **All 5 Arm Run Means & No-Edit Counts (19/19 Runs Exact Match):**
  - `twin-free-rival` (`4`): `[+0.037, +0.160, +0.302, +0.346]`, mean **`+0.211277`** (`+0.211`), `noop = 4/24` (`0.1667`).
  - `twin-free-collective` (`4`): `[+0.419, +0.305, +0.145, +0.270]`, mean **`+0.284879`** (`+0.285`), `noop = 7/24` (`0.2917`).
  - `twin-stack-collective` (`3`): `[+0.436, +0.032, +0.000]`, mean **`+0.156067`** (`+0.156`), `noop = 11/18` (`0.6111`).
  - `solo-pair` (`4`): `[+0.269, +0.197, +0.516, +0.505]`, mean **`+0.371684`** (`+0.372`), `noop = 4/24` (`0.1667`).
  - `twin-fixed-builder` (`4`): `[+0.359, +0.456, +0.234, +0.575]`, mean **`+0.405793`** (`+0.406`), `noop = 1/24` (`0.0417`).
- **Pre-Registered Predictions (Exact $\mathbb{Q}$ Two-Sided Permutation Tests):**
  - **`A1` (`free - solo`):** `diff = -0.086805` (`-0.087`), exact `p = 3/7 = 0.428571` (reported `0.4286`) -> **does not hold**.
  - **`A2` (`free - fixed`):** `diff = -0.120914` (`-0.121`), exact `p = 8/35 = 0.228571` (reported `0.2286`) -> **does not hold**.
  - **`A3` (no-edit share):** `7/24 = 0.2917` (`0.292`) vs `4/24 = 0.1667` (`0.167`) -> **holds**.
- **Exploratory Metrics (Exact Match):**
  - Slot means: `twin-free-collective` Slot A `+0.200604` (`+0.201`), Slot B `+0.369155` (`+0.369`); `solo-pair` Slot A `+0.429012` (`+0.429`), Slot B `+0.314356` (`+0.314`).
  - Pilot vs Part A Slot A Pearson correlation (`n=19`): **`r = +0.703253`** (reported `+0.703`).
  - Unbalanced one-way ANOVA `ICC(1)` (`G=36` distinct harnesses, `N=126` assays): **`0.506894`** (reported `0.507`), Spearman–Brown `k=6`: **`0.860487`** (reported `0.86`).

---

## 3. Executed Scripts, Committed-Output Parity, Security & Merge-Tree Receipts

- **Bit-Identical Committed Outputs (`10/10 EXACT`):** `block2/results_a.md`, `block2/explore_a.out`, `block2/verify_partA.out`, `results/forgery_check.out`, `block2/forgery_rescan.out`, `second_count/recount_final.out`, `block2/costs.out`, `results/tables.md`, `results/explore.md`, and `notes/prototypes/gemini-cells-game/{game.out, recheck.out}`.
- **Offline Verification & Test Suites:**
  - `block2/freeze.py --check`, `check_numbers.py` (`0 figures without a source`), `block2/analyze_a.py`, `block2/explore_a.py`, `block2/verify_partA.py`: **PASS across `-I -B`, `-I -O -B`, `-I -B -W error`** (see minor `ResourceWarning` note below).
  - `block2/checker_equivalence.py` (`2,520` honest instances identical, `0` forgeries above honest counterpart) & `referee/tasks/selftest.py` (`ALL CHECKS PASSED`): **PASS (`-I -B`)**.
  - `tests/test_units.py`: **`23/23 OK`** across `-B`, `-O -B`, `-B -W error`, and `-I -B` (with CWD on `sys.path`).
  - `notes/prototypes/gemini-cells-game/test_game.py` (`384` reduced SPE cases, `70,884` decision nodes, `104,004` deviations tried, `0` improving): **PASS ×3 (`-B`, `-O -B`, `-B -W error`)**; `game.py` (`3,168` cases) & `recheck.py` reproduced bit-for-bit exact.
  - Repo CI suites (`scripts/test_corpus_audit.py` `7/7`, `scripts/test_check_index.py` `7/7`, `scripts/check_index.py`): **ALL PASS**.
- **Hygiene & Provenance Scan (`157` files + all `20` `.tar.gz` archives):** `0` live secrets/API keys, `0` ELF binaries, `0` CRLF line endings.
- **Read-Only `git merge-tree --write-tree`:** **`RC=0`** vs `origin/main` (`4b6b7145`, `MERGEABLE`) and vs `#25, #27, #29, #42`; conflicts with open `#36, #37, #38, #44, #46, #47` occur strictly on append-only index files (`experiments/README.md`, `notes/README.md`).

---

## 4. Non-Blocking Review Notes (No Changes Requested)

1. **CodeQL Alerts `#1` (`referee/relay.py:177`) & `#2` (`run.py:161`) — Confirmed False Positives:** Direct inspection confirms `self.secret = os.urandom(16).hex()` (`relay.py:172`) is an intentional commit-then-reveal randomness seed (`secret_sha256` committed at `L273`, revealed at `L303`, zero credentials), and both `referee/relay.py` (`b17f0f6d...`) and `run.py` (`5e80f132...`) are SHA-256 frozen in `block2/PLAN.md` & `block2/approval-partA.json`. Recommend maintainer dismissal of alerts `#1` and `#2` as `false positive` (agreeing with `43therean`'s note) rather than touching the frozen harness.
2. **Unprivileged Rerun Ergonomics & `-W error` Warnings:** `tests/test_offline.py` (`18` tests) and `block2/mutate.py` (`dir="/srv"`) require root on Linux for namespace isolation (stated in `README.md:52`, though the PR body lists `python3 -I -B -m unittest discover -s tests` without noting root/CWD; unprivileged `python3 -B -m unittest tests.test_units` passes `23/23`). Under `-W error`, `block2/explore_a.py:72,75` and `block2/verify_partA.py:39` emit benign `ResourceWarning: unclosed file` from inline `open(path)` comprehensions.
3. **Original Container Paths in `second_count/`:** `second_count/invariants.py:49` (`/srv/gc-live/runs`) and `second_count/recount.py:12-13` (`/srv/gc-live/runs`, generic user-home container path) retain original session paths; `second_count/recount_final.py` overrides them cleanly and matches `recount_final.out` byte-for-byte.
4. **DCO Trailers (`INFO`):** Commits `b6bc61e..6726330` carry `Signed-off-by:`, while `dd83a0d..026c829` omit it (`REVIEWING.md` enforces DCO only on `lane: build`, not `record`/`idea`).
