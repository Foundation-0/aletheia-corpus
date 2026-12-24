# Review Resolver ML — Findings Receipt (2026-12-11)

- **Scope:** `Moissanite-Labs/{siliquant,hone,weft,weft-loom}` | **Account:** `orda-aska` | **Constraints:** CPU-only (`0` GPU), `0` main pushes, `flock`-serialized Lean 4.36.0 + `leanchecker --fresh`, `apros` replies, `WEIGHTS=0`, all `/tmp/rev-ml-*` & `/tmp/ml_pr_audit` deleted.
- **Totals:** `19` PRs pushed with root-cause fixes + `7` verified/superseded/wontfix replied (`44` review threads/items resolved); `184/184` CI checks PASS (`0` failing on all resolved PRs; `0` conflicts).

## 1. `Moissanite-Labs/siliquant`
- **Merged confirmed:** `#145, #144, #137, #136, #135, #134, #129, #128, #127, #126, #124, #121, #119, #118, #117, #116, #115, #114, #113, #110, #109`.
- **#148** (1 inline -> `6cfdb65b348f`, `10/10` CI, `MERGEABLE/CLEAN`): Unified `PYTHON ?= python3`, removed hardcoded venvs, split model-free checks (`SHA256SUMS` 205/205, `make all/smoke`) from cache-backed Python targets (`cache/model.safetensors` needed for full numeric/verify).
- **#146** (1 review -> `cbf713c60e94`, `11/11` CI, `MERGEABLE/CLEAN`): Resolved `main`/`#144` merge conflict in `run.py`, rebuilt `docs/{data.json,hub.html}`, verified 3-mode tests + hub + `aletheia`.
- **#143** (1 inline -> `45696eec2650`, `10/10` CI, `MERGEABLE/CLEAN`): Added dated scope note marking 14/26 ball-arm rows unverified for `other_tensors_that_differ` (12/26 stock `[]`), keeping frozen `results.jsonl`/`PREREG` intact; synced PR body.
- **Verified & replied (no edit):** `#147` (`2e70298e2025`, `10/10` CI, 1 inline), `#142` (`a250d83c8cf9`, `11/11` CI, 1 inline), `#141` (`500655006427`, `11/11`), `#139` (`8c6c85e4ab7e`, `11/11`). **Fresh 0-rev:** `#149` (`4f4cc772c3e1`, `11/11`).

## 2. `Moissanite-Labs/hone`
- **Merged confirmed:** `#2`. **Fresh 0-rev:** `#9` (`5e45ad7fde85`, `3/3` CI), `#8` (`c55d9ea49746`, `1/1` CI).
- **#7** (2 inline + CI/#5 compat -> `1ae9d5dcdf76`, `1/1` CI, `MERGEABLE/CLEAN`): Relabelled H5 global-expectation surrogate vs `compute_lm_loss` + exact single-target identity, refreshed ablation JSON, dynamic `VerifyAxioms` count (`>=116`, conflict-free `merge-tree` with `#5`), added `set_option genInjectivity false` on 4 `SphereCoveringS3` types so `#5` `AuditAll.lean` passes `281/281` thms & `621/621` decls (`[]` axioms) + `leanchecker --fresh HoneCore` RC=0. *(GPU item: Scale-2 3-seed `Hone-0 v2` run.)*
- **#6** (2 inline -> `34c46074095d`, `0/0` CI [base `#4`], `MERGEABLE/CLEAN`): Merged `#4`, moved `wallclock_speedup_x_vs_int8` & `implicit_adjoint_diverged` out of `metrics` to `notes`, aligned `SCALE2_HONE0_RESULTS.md`; verified against `#5` `gate_check.py`.
- **#5** (1 inline -> `bf60e0b458f9`, `2/2` CI, `MERGEABLE/CLEAN`): Scale-keyed H11 `weight_traffic_reduction_x` (`4.0`/`16.0`), strict non-finite/scale checks, `20/20` tests, `3/3` seals intact.
- **#4** (2 inline -> `596f3c63a9dd`, `1/1` CI, `MERGEABLE/CLEAN`): Removed out-of-band `H2` parentheticals, replaced "cleanly falsified" with `TESTED_CONFIGS_FAILED_REGISTERED_UNTESTED` (`11/11` CPU tests).
- **#1** (1 inline -> `232d3ff22d7f`, `3/3` CI, `MERGEABLE/CLEAN`): Relabelled Blind spot 3 to `Theme · preregistration`.

## 3. `Moissanite-Labs/weft`
- **Merged confirmed:** `#242, #239` (superseding `#180`), `#238, #236, #235, #234, #233, #232, #231, #228, #227, #226, #224, #221, #219, #216, #214, #212`.
- **#240** (1 review -> `10daad1efc99`, `13/13` CI, `MERGEABLE`): Rebased onto `main` (`9b6552f`), DCO + `verify_certificate.py` + `79/79` plasm + `5/5` bundle pin.
- **#182** (17 threads -> `cd1c04968be8`, `13/13` CI, `MERGEABLE`): Rebased onto `main`, DCO, dense receptor ID map, shared iterative `DinicSynapticFlowKernel`, uniform rung bounds, `eps_star` + `farkas_dual_witness`, `NaN`/`Inf` rejection, `72/72` plasm.
- **#173** (1 inline -> `60b8fda499e5`, `13/13` CI, `MERGEABLE`): Reset onto `main` as test+docs-only (`0` `site/` diffs -> bundle pin green, no deploy), enabled `reject_negative_cost` + multi-path tests.
- **#171** (1 review -> `c77ab65b0a54`, `13/13` CI, `MERGEABLE`): Merged `main` (DCO), `78/78` plasm + `experiments.py --check` (`0` diffs). *(Hardware item: Apple silicon needed if regenerating MPS golden.)*
- **Replied/untouched:** `#244` (1 inline -> close without merge: invalid Darwin `+cpu`, `8/9` `plasm-macos` fails); `#180` (superseded by `#239`) & `#181` (superseded by `#240`) noted; `#246/#245/#243` untouched (`abu-aska` draft / Dependabot).

## 4. `Moissanite-Labs/weft-loom`
- **Merged confirmed:** `#50, #41, #38, #37, #35, #34, #33, #30, #28, #26, #25, #24, #23, #22, #21, #20, #19`.
- **#48** (5 threads -> `6c7e1d317625`, `8/8` CI, `MERGEABLE/CLEAN`): Merged `main` indexes, scoped `notes/gemini-cells.md:226` to 19 assayed harnesses (`0` frozen-harness edits), dismissed CodeQL `#1/#2` as false positive (intentional `os.urandom` nonces).
- **#47** (1 inline + `WL47-01` -> `34c8a0e9b727`, `3/3` CI [base `#46`], `MERGEABLE/CLEAN`): Merged `#46`, tracked `flight.settled` & re-queued unsettled head flight on `KeyboardInterrupt` (`BudgetStop` on oversize, exact single settlement, complete `replies.jsonl`), strict `bool` `sample_retries`, 3-mode `638/638` tests (`10` skipped).
- **#46** (1 inline + 7 peer findings -> `af8560429abd`, `8/8` CI, `MERGEABLE/CLEAN`): Merged `main`, enforced full held-out denominator on stratum `testable`/`judge` + 3 boundary tests, `realpath` ledger/lock, `_require_open`, atomic prefill+sample room, multi-seq settle, `is_marker` reply formatting, tightened `pilot/summarize.py`, frozen `pilot-2026-11-22-a` untouched (`552/552` 3-mode, `10/10` SHA256SUMS).
- **#44** (1 inline + 3 peer findings -> `f0b071a129a3`, `8/8` CI, `MERGEABLE/CLEAN`): Merged `main`, rewrote 4 parity wrappers with `mktemp -d` + explicit failure propagation + `--self-test` negative controls, optional `sympy` fallback, `\ufeff` escape.
- **#36** (`ab46ea9a397c`, `8/8` CI), **#29** (`34023e2b017d`, `8/8` CI), **#27** (`9ff3b41c3d47`, `8/8` CI): Merged/reset onto `main`; `#36` fixed `v4_unigenesis.c` vs `v3_evogenesis.c` + `harness.c`; `#29` moved to `notes/neural-persistence.md` + Rieck (2019) + fixed Thms 1–2 & scale; `#27` purged 7 MiB PII export from branch history into `notes/gemini-cell-optimization.md`.
