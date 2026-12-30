# Local ULTRA Door 31 — Unitary Foundation qLDPC Challenge World-Record Codes & Pinned-Verifier PR Pack

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door31_qldpc_challenge_records`
**Target report:** `DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md`
**Strict constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`). Do NOT push to any 3rd-party repo or open PRs yet — stage 100% verified, `CONTRIBUTING.md`-compliant artifacts locally on disk so we can inspect and submit cleanly. ZERO bare asserts in verifiers (R4 3/3 compliant). ZERO Claude mentions/calls.

## Context & Objective
The PI explicitly asked us to submit genuine record-beating quantum LDPC codes to `unitaryfoundation/qldpc-challenge` (and check our prior work in `Foundation-0/math0#448` `QldpcHolonomy` or `expedition/` first so we don't duplicate anything).
Earlier in this session, an exploratory search noted promising targets in `unitaryfoundation/qldpc-challenge` including:
- **Weight-5 CSS codes** breaking the published `k = 11` logical-qubit ceiling (e.g., `[[76, 12, d]]` or better `k d^2 / n` at weight 5),
- **Weight-6 lifted / bivariate-bicycle / generalized-bicycle CSS codes** achieving **2 planar layers** and **6 CNOT rounds** (beating current table entries on `n`, `k`, `d`, `k d^2 / n`, or depth/layers),
- **Single-layer (`1` planar layer) layouts** beating current published single-layer codes.

## Required Procedure (100% Honest Prior-Art + Official Pinned Verifier)
1. **Fetch & pin the LIVE `unitaryfoundation/qldpc-challenge` repository** (read-only shallow clone into `./upstream_qldpc_challenge` + record exact `HEAD` commit SHA, current leaderboard/table entries, `CONTRIBUTING.md`, exact schema, and official verification scripts!). Also check all open PRs on `unitaryfoundation/qldpc-challenge` via `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --limit 50` so we NEVER claim a record that an open PR already beat!
2. **Search systematically with fast exact algebra + C/C++ or NumPy/Python SAT/ILP/exact-distance solvers** (`scipy`, `ctypes` compiled C/C++ distance/cycle/coloring/planarity verifiers — feel free to compile fast `-O3` C helpers locally!):
   - Target multiple categories of the `unitaryfoundation/qldpc-challenge` leaderboard:
     - Weight-5 CSS codes (bivariate bicycle, generalized bicycle, trivariate / abelian-group 2-block, lifted product, quasicyclic) with exact CSS orthogonality `H_X H_Z^T = 0 (mod 2)` and **EXACT** minimum distance `d = min(d_X, d_Z)` (proven via exact integer/branch-and-bound/Meet-in-the-Middle/SAT/MILP, NOT just heuristic BP+OSD upper bounds!).
     - Weight-6 codes with explicit **2-planar-layer routing & 6-round (or better) CNOT schedules**, verifying zero hook-error distance reduction (exact circuit-level / fault-tolerant distance `d_circ` if required by the repo's verifier!) and exact planar edge decompositions (explicit Kuratowski/combinatorial embedding or edge partition into 2 planar subgraphs verified by an independent planarity checker!).
     - Single-layer (`1` planar layer) codes beating the current table.
3. **Run the OFFICIAL `unitaryfoundation/qldpc-challenge` verifier suite** (every single check in the repo!) on every candidate code AND run an **independent zero-shared-code exact verifier `verify_door31_qldpc.py`** (R4 3/3: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts) checking:
   - Exact `H_X H_Z^T = 0 mod 2`, exact rank over `GF(2)` giving `k = n - rank(H_X) - rank(H_Z)`,
   - Exact row/col weights,
   - **Exact distance proof** (and logical operator witnesses of weight `d` PLUS proof that no nontrivial logical operator of weight `< d` exists!),
   - Explicit planar layer decomposition verified independently (e.g., `networkx.check_planarity` or independent Boyer–Myrvold / exact combinatorial embedding!),
   - Explicit CNOT scheduling with zero time-slot conflicts and exact stabilizer-propagation commutation check,
   - Negative/corruption tests (flip 1 bit in `H_X`, add 1 non-planar edge, swap 1 CNOT round causing commutation error, claim `d+1`) that MUST ALL be rejected.
4. **Stage PR-ready submission files** in `./pr_staging/` matching `unitaryfoundation/qldpc-challenge`'s exact directory layout and `CONTRIBUTING.md` rules, with clean neutral prose (`0` internal IDs, `0` `/home/` paths).
5. **Write `DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md`** detailing:
   - Exact `unitaryfoundation/qldpc-challenge` commit SHA + open PRs audited,
   - Table comparing every new code against the current live record & open PRs (`n, k, d, weight, layers, rounds, k*d^2/n`, exact distance proof status),
   - Full official verifier output + independent R4 3/3 verifier receipt + SHA-256 checksums.
