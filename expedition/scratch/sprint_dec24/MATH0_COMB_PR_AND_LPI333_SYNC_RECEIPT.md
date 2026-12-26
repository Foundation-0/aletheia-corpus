# Math0 Combinatorial PR + LPI-333 Tracker Sync Receipt (2026-12-24)

## Part 1: Foundation-0/math0 PR
- **PR URL:** https://github.com/Foundation-0/math0/pull/324
- **Branch:** `feat/exact-combinatorial-qpbo-farey-stopping` -> `main` (worktree `publish/math0-pr-comb-exact`)
- **Commit SHA:** `687d25e3b7bd72f71ef919f6ca8a5a67135974b8`
- **Directory:** `combinatorial_optimization/exact_qpbo_farey_stopping/` (6 files: README, MONOGRAPH, 4 Python)
- **R4 3-mode `RESULT` SHA-256 (byte-identical, `225,470` checks, RC=0 each):**
  - `python3 -I -B test_all_exact.py`: `19937a7a55186a061f9812e070b5b5340161f02abf0145a785635c34f334e2ba`
  - `python3 -I -O -B test_all_exact.py`: `19937a7a55186a061f9812e070b5b5340161f02abf0145a785635c34f334e2ba`
  - `python3 -I -B -W error test_all_exact.py`: `19937a7a55186a061f9812e070b5b5340161f02abf0145a785635c34f334e2ba`
- **`verify_apros_gate.py --dupes` RC:** `0` on `README.md`, `MONOGRAPH.md`, `/tmp/math0_comb_pr_body.md`, and live PR body (`0` failures; README/PR body `0` warnings).
- **Hygiene:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `0` host paths, `0` internal IDs, `0` `chabi/` touches, `0` floats, `0` bare asserts.

## Part 2: Core Tracker Sync
- **`PI_IDEAS_LEDGER.md`:** added `LPI-333` (`ALIVE`, whole-weight vs functional-slice transfer, Neon/Astra briefs + `SOP-19` interposition, prereg `fbdf7537cbf2df06a6fb8a87ae4ba0ff5271ddafec3de88167401ed2ff95f27c`); updated `LPI-332` (`T1` end-to-end PPL `KILL` on real `Qwen2.5-1.5B`: WT2 `+5.78245%` Holm `2.575e-20` despite single-layer MSE win) and `LPI-328b`/`LPI-330` (`CrystalSpec` `Q2` speed `KILL` `1.077298x` E2E -> all-in `W4A16_g128` + Speculative Decoding).
- **`EXPERIMENTATION_QUEUE.md`:** `EXP-Q-PHASE0B-V2` `DONE / KILL` (`$0.00`, closed out of active WIP); added `EXP-Q-LPI333-WEIGHT-TRANSFER` (`IN_PROGRESS`, `$0.00`, dual-lineage Neon + Astra Stage-1). **WIP: `24/25`** (`19` open active + `5` `WAITLIST_CAP`, under hard cap `<= 25`).
- **`verification/AUDIT_LOG.md`:** appended `PREREG-LPI-333` (SHA-256 prereg), `AUDIT-KILL-PHASE0B-V2` (`Q2` `1.077x` E2E + `T1` WT2 `+5.78%` PPL), `AUDIT-PASS-OPUS56-PURE-COMB-MATH` (`225,470` checks, `RESULT` digest `19937a7a...`).
