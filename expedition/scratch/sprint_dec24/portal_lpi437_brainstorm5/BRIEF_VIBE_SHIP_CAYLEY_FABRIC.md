# Shipping Brief — Cayley-432 Fabric Hardware Evaluation (`NO_PROMOTION`) & Exact Congestion Certificates

## Mission
Ship the independently R4-verified Cayley-432 fabric hardware evaluation (honest `NO_PROMOTION` result under matched-budget hardware accounting + exact rational balanced-congestion certificates) cleanly across our 4 target repositories, with 100% self-contained reproducible PRs and zero broken cross-repo imports.

## Source Package (READ-ONLY — DO NOT EDIT FILES IN SOURCE DIR)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/cayley_fabric_work/`
- Verified `12/12` `SHA256SUMS.txt` OK, `run_r4.py --check: OK` (`3` interpreter modes `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical `1ea7934e13b4bdea4e9253ffd400602ea4aef54cf054a11be6bfcbd4ee07118e`), `269/269` checks, `61/61` killed mutants (`0` survivors, `0` misattributed), `0` `__pycache__`.
- Core verified findings to preserve verbatim (no inflation, no suppression):
  - **Hardware Verdict:** `NO_PROMOTION` on both arms (`chiplet` and `rack`) at matched budget `3 TX + 3 RX` lanes (`6` wire pairs/node) against `6` matched baselines (`kautz_gen`, `circulant`, `random_regular`, `undirected_cubic`, `undirected_cubic_rand`, plus `cayley` candidate).
  - **Chiplet arm:** `1/5` workloads won (`moe_uniform` comm energy `-10.08%` vs best matched baseline), but `p99` tail regressed up to `+3481%` (`tp`, `315,333 ns` vs `8,806 ns` `undirected_cubic`) against the `<= +5%` pre-registered gate -> FAIL.
  - **Rack arm:** `0/5` workloads won; `p99` tail regressed up to `+1152%` and cable energy (`0.4 pJ/bit/m`) dominated on ID-local TP/CP traffic (`tp` comm energy `-225.48%` rack / `-120.94%` chiplet vs best baseline) -> FAIL.
  - **Routing certificates:** PASS both arms (`CDG` acyclic `22/22` combinations; 1-arc-fault reroute re-certified acyclic with full reachability, `10/10` fault cases).
  - **Measured saturation & collective skew:** Measured chiplet saturation `0.0422 GB/s/node` (highest among matched directed baselines: Kautz `0.0275`, circulant `0.0203`, random `0.0365`; analytical bound `4.45` vs Kautz `2.99 GB/s`). Exact MoE AllToAll peak arc bytes vs Kautz: uniform `-38.4%`, Zipf `-16.0%`, hot `-15.4%`.
  - **Exact rational balanced-congestion witness (`fractions.Fraction`):**
    - Cayley-432: peak arc load `1551/2 = 775.5`, mean `2134/3`, mean hops `2134/431 = 4.951276`, diameter `D = 6`, BFS layers `[1, 3, 9, 26, 75, 173, 145]`, `0` reciprocal pairs, vertex-transitive.
    - Generalized Kautz-432: peak `2303/2 = 1151.5`, mean `115015/162`, mean hops `115015/23274 = 4.941781` (strictly lower mean hops than Cayley-432), `D = 6`, `8` reciprocal pairs.
    - Equal-split peak reduction: `-32.65%` (exact `-16/49`, peak congestion only, NOT mean hops). Greedy min-congestion routing: `803` vs `1207` (`-33.5%`).
    - Edge connectivity `lambda = 3` for both (two independent Edmonds-Karp implementations), `kappa_upper = 3`, 1-node / 1-arc fault worst diameter `7` (all pairs reachable), bisection width bounds `[63, 272]`.
  - **Controls:** `compute_bound_control` `|dE2E| = 0.0%` across all `10` topologies and both arms (PASS); `permuted_control` chiplet makespan `9.1 us` (`torus3d`) to `771 us` (`circulant`), Cayley `381 us` mid-pack (placement sensitivity confirmed).

## Mandatory Pre-Write Gate (`apros`, SOP-24)
Before writing ANY README, REPORT, PR body, or GitHub issue comment:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
2. Write in Raz's natural composed technical prose (British spelling where natural, direct causal movement, honest uncertainty, zero em-dashes or en-dashes, zero `@`-mentions, zero internal IDs like `LPI-*`/`SOP-*`/`EXP-Q*`/`M7`/`@lead`/`cayley-fabric-swarm`, zero model/vendor/CLI names, zero `/home/<user>` paths).
3. End every GitHub PR description and issue comment with the exact line:
   `Posted via an automated research workflow on behalf of ahrazzle.`
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY staged markdown doc, PR body, and issue comment (MUST return `0/0`), AND re-verify the live fetched PR bodies and comments after posting (`0/0`).

## Exact Shipping Plan (Self-Contained, Zero Broken Cross-Repo Imports)
Use staging root `$HOME/.cache/pr_stage/cayley_fabric_ship/` (delete completely at the end!).
Check existing directory conventions, branch names, and open PRs/issues in each repo before creating branches.

### Deliverable 1 — Primary Self-Contained Evaluation PR in `siliconcordat/loom` (ref `siliconcordat/loom#15`)
1. Clone `siliconcordat/loom` into `$HOME/.cache/pr_stage/cayley_fabric_ship/loom`.
2. Inspect repo layout (e.g., `studies/` or existing structure) and choose a clean study directory such as `studies/cayley-fabric-eval/`.
3. Copy the complete self-contained `cayley_fabric/` package + `INTERFACE_CONTRACT.md`, `ADVERSARIAL_FINDINGS.md`, `RESULTS.json`, `math_cert_results.json`, `collective_sched_certs.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`.
4. Scrub ALL internal swarm/process identifiers (`@lead`, `M7`, `cayley-fabric-swarm`, `math-cert`, `collective-sched`, `workload-eval`, `LPI-*`, `SOP-*`, `/home/`, model/CLI names) from `README.md`, `REPORT.md`, `INTERFACE_CONTRACT.md`, and `ADVERSARIAL_FINDINGS.md`!
   - IMPORTANT: Do NOT alter any `.py` simulation/verifier logic or numerical outputs unless needed to scrub a literal comment leak, AND after any scrub in the staged copy, re-run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B cayley_fabric/run_r4.py --write` (if `INTERFACE_CONTRACT.md` or `ADVERSARIAL_FINDINGS.md` hash changed) AND confirm `cayley_fabric/run_r4.py --check` returns `OK`, `sha256sum -c SHA256SUMS.txt` is 100% OK, `269/269` checks, `61/61` killed mutants, `0` `__pycache__`!
   - Check `verify_apros_gate.py --dupes --strict` (`0/0`) on `README.md` and `REPORT.md`.
5. Commit on branch `study/cayley-fabric-eval`, push, open PR referencing `siliconcordat/loom#15` (`Addresses #15` — do not auto-close unless the issue solely asks for this evaluation; use `Refs #15`).
6. Wait for GitHub Actions CI checks on the PR (`gh pr checks`) to pass green (if any repo CI workflow exists).
7. Re-verify in a fresh shallow clone (`--depth 1 -b study/cayley-fabric-eval`): `sha256sum -c SHA256SUMS.txt` + `python3 -I -B cayley_fabric/run_r4.py --check` + `0` `__pycache__` + `0` leaks.

### Deliverable 2 — Standalone Pure-Math Certificate PR in `Foundation-0/math0` (ref `Foundation-0/math0#522`)
1. Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/cayley_fabric_ship/math0`.
2. Inspect `studies/` layout (compare against recent merged/open PRs like `studies/j3o-g9-supremum/`).
3. Create `studies/cayley-432-congestion-certs/` as a 100% standalone, zero-external-dependency pure-math certificate bundle containing:
   - `topologies.py` and `math_certs.py` (cleanly self-contained so imports work directly inside `studies/cayley-432-congestion-certs/` without importing `cayley_fabric.simulator`),
   - `verify_cayley_432_certs.py` (independent exact-`Fraction` verifier reproducing peak load `1551/2` vs `2303/2`, exact `-16/49` ratio, mean hops `2134/431` vs `115015/23274`, `D = 6`, BFS layers, reciprocal pairs `0` vs `8`, vertex transitivity, `lambda = 3` via independent Edmonds-Karp, 1-node/1-arc fault diameter `7`, bisection bounds `[63, 272]`, plus exact MoE AllToAll peak-arc reduction numbers if kept purely combinatorial, OR strictly scoped to the graph certificates),
   - `mutate_cayley_432_certs.py` (mutation suite achieving 100% kill rate, `0` survivors, `0` misattributed),
   - `run_r4.py` (3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`, CLI exit-2 checks, AST bare-assert / hygiene check, writes/checks `R4_RECEIPT.json` and `SHA256SUMS.txt`),
   - `math_cert_results.json`, `README.md` (`apros 0/0`, explicitly cross-linking the `siliconcordat/loom` hardware evaluation PR and stating honestly that the exact peak-congestion win does NOT convert to a matched-budget E2E/energy win under wire length and ID-local TP/CP `p99` tail), `R4_RECEIPT.json`, `SHA256SUMS.txt`.
   - Note: Keep `verify_cayley_432_certs.py` and `mutate_cayley_432_certs.py` fast (<30s), zero bare `assert`s, zero `__pycache__`, zero host paths/leaks.
4. Push branch `study/cayley-432-congestion-certs`, open PR referencing `Foundation-0/math0#522`, wait for all CI checks green, and verify in a fresh shallow clone (`sha256sum -c SHA256SUMS.txt` + `python3 -I -B run_r4.py --check`).

### Deliverable 3 — Coordinated Issue Updates (`apros 0/0` staged & live)
Post concise, technically grounded, `apros 0/0` comments linking both PRs and reporting the exact verified numbers on:
1. `siliconcordat/loom#15`
2. `Foundation-0/math0#522`
3. `Moissanite-Labs/kernels#113` (explicitly noting the verified CDG `22/22` + 1-arc-fault `10/10` routing certificates, exact MoE AllToAll uniform `-38.4%` / Zipf `-16.0%` / hot `-15.4%` peak-arc reductions, and the structural `p99` + wire-length bottleneck on ID-local TP/CP)
4. `Moissanite-Labs/train#8` (explicitly noting the matched-budget workload/placement sensitivity findings, `compute_bound_control` `0.0%` anti-hallucination pass, `permuted_control` placement swing `9.1 us .. 771 us` with Cayley at `381 us`, and why naive Cayley interconnect fails TP/CP `p99` under consecutive-ID co-location)
5. Check `Foundation-0/math0#54` (breakthrough tracker) and append a brief entry ONLY if appropriate (keep it crisp; link the new `math0` PR).

### Cleanup & Receipt
1. Re-verify live GitHub PR descriptions and every posted comment with `verify_apros_gate.py --dupes --strict` (`0/0`), plus check for zero leaks (`/home/`, `@`-mentions, em/en dashes, internal IDs, model/CLI names).
2. Delete `$HOME/.cache/pr_stage/cayley_fabric_ship/` completely and verify removal (`STAGING_CAYLEY_DELETED_OK`).
3. Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/SHIP_CAYLEY_FABRIC_RECEIPT.md` containing:
   - Exact PR URLs, commit SHAs, CI status, fresh-clone R4 verification output,
   - Exact issue comment URLs,
   - `apros 0/0` staged + live gate results,
   - Leak-check `0` result and `STAGING_CAYLEY_DELETED_OK`.
