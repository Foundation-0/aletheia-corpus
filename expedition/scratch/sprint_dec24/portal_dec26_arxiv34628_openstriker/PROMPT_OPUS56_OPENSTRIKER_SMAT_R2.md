# Round 2 Adversarial Ping-Pong & Systems Build: Statement-Bound Exact Certificates + Versioned Evidence Board + OpenStriker Upstream Fix

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_arxiv34628_openstriker`.
This is a pure exact-verification, interval-arithmetic, and distributed-consistency systems strike (strictly stdlib Python 3.9+, zero third-party packages, CPU-only, `CUDA_VISIBLE_DEVICES=""`).

## Context & Primary Evidence on Disk
Read these local files directly:
- `FULL_EXCAVATION_REPORT.md` (Round 1 full excavation of `arXiv:2612.34628v1` and `Toolbloxindex/OpenStriker`, especially lines 121-285).
- `raw/os/` (complete read-only clone of `Toolbloxindex/OpenStriker`, MIT licensed — DO NOT modify `raw/os/` in place; copy to a staging dir under `deliverable/` when testing upstream patches!).
- `raw/os/CONTRIBUTING.md` (read every ground rule carefully: Python 3.9+ stdlib only, every gate change needs a test that fails without it, fail-closed, NO em dashes U+2014 anywhere in code or prose, `python3 -m unittest discover -s tests`, `python3 tools/preflight_release.py examples/worked_lp_dual_certificate`).
- `raw/decimal.patch`, `raw/enclosures.patch`, `raw/bounds.py`, `raw/case-decimal.json`, `raw/case-other_objective.json`.

## Your Four Deliverables (all under `deliverable/` + top-level `SOP27_WHY_PEEL_SMAT_OPENSTRIKER.md` and `FINDINGS.md`)

### Deliverable 1: Independent Audit of Round 1 + Statement-Bound Exact Certificate Engine (`deliverable/statement_bound_cert/`)
1. **Independently audit Round 1's findings** (`raw/decimal.patch`, `raw/enclosures.patch`, `raw/bounds.py`, and the odd-cycle $\ell_\infty$ stability radius $\rho_\infty = 2\min_i y_i / n = 3/5$ proof). Catch any edge cases, Python 3.9+ issues, subtle rounding/parsing corner cases (e.g., scientific notation `1e2`, `-0.0`, booleans `true`/`false` subclassing `int` in Python!, duplicate JSON keys, string whitespace, zero denominators, negative scales, etc.), or over-restrictions.
2. **Build `statement_bound_verifier.py` AND a zero-shared-code `independent_oracle.py`** (Python 3.9+ stdlib only, ZERO bare `assert`s — use explicit `if ...: raise ValueError(...)`):
   - Separate externally pinned canonical target manifest $\theta$ (`variables`, `order`, `A`, `b`, `c`, `sense`, `bound`, `units`, canonical SHA-256 digest) from the untrusted witness.
   - Fail-closed strict JSON decoder rejecting non-integer floats, scientific notation floats, `NaN`/`Infinity`, Python `bool` masquerading as `int`, and duplicate JSON keys (via `object_pairs_hook`), while preserving exact integers and exact rational strings `"p/q"` with `q > 0`.
   - Distinct return status enum: `ACCEPT`, `MATH_REJECT`, `SCHEMA_REJECT`, `BINDING_MISMATCH`, `EXEC_ERROR` (never conflate a crash with mathematical rejection!).
3. **Run the full preregistered verification suite (`run_exp1_suite.py`):**
   - Compare 3 configurations (`stock_baseline`, `parser_only`, `parser_plus_binding`) on identical positive and negative controls:
     - `120` paired row permutations of the 5-cycle LP (with consistently transformed manifests — all 120 must ACCEPT on `parser_plus_binding`).
     - `118` unmatched relabelings that break the dual equality (all 118 must REJECT) + `2` unchanged valid controls (must ACCEPT).
     - `96` decimal/float/bool/duplicate-key perturbations across positive denominators, primal/dual entries, and target fields (all 96 must `SCHEMA_REJECT`).
     - `32` shifted-objective valid LPs ($y' = y + k e_0, c' = A^\top y', v' = \mathbf{1}^\top y'$ for $1 \le k \le 32$): every single one MUST return `BINDING_MISMATCH` against original $\theta$ AND `ACCEPT` against its own matching manifest $\theta'$!
     - Independent verification of the odd-cycle $\ell_\infty$ radius $\rho_\infty = 3/5$: verify all 32 sign-corners at $59/100$ (unique all-half), $3/5$ (exact tie with matching $M_1$), and $61/100$ (strict improvement $1/40$).
     - Full signed-interval product regression (`93,636` pairs across scales `1, 3, 16, 2**80` on `-8..8` with nonnegative control) and `792` log/exp Taylor remainder enclosure checks (including negative-argument monotonicity witness for $\log(1+t)$ at $t=-1/4$ and outward-rounded geometric tail $|R_N| \le |t|^{N+1}/((N+1)(1-|t|))$).
   - Verify **zero** disagreements between `statement_bound_verifier.py` and `independent_oracle.py`, and **byte-identical** JSON output across all 3 R4 Python modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`

### Deliverable 2: Versioned Evidence Board & Selective Revalidation Model Checker (`deliverable/versioned_evidence_board/`)
Solve the exact distributed-verification wall exposed by both portals (stale-read decisions under concurrent edits + ABA delete/recreate):
1. Build `evidence_board.py` and an independent exhaustive-interleaving model checker `model_check_board.py` (Python 3.9+ stdlib only, ZERO bare `assert`s):
   - Monotonic revision counters $v_e$ per evidence key (strictly increasing across updates AND delete/recreate so ABA value restoration always gets a strictly larger revision ID!).
   - Claim $j$ declares dependency manifest $D_j$ (plus fail-closed `INCOMPLETE_MANIFEST` detection against an oracle dependency set — if hidden/undeclared dependencies exist, explicitly refuse selective approval and fall back to full replay).
   - Atomic check-and-commit gate: requires independent dual approval of the exact `(statement_hash, witness_hash, verifier_hash)` AND $\forall e \in D_j: v_e^{\text{read}} == v_e^{\text{commit}}$.
2. Exhaustively enumerate ALL legal interleavings of:
   - Two claims ($C_1, C_2$), two evidence keys ($e_1, e_2$) plus one shared key ($e_s$), two independent judges (ordered `read -> approve` pairs), one concurrent writer (testing relevant edit, unrelated edit, no-op edit, AND delete/recreate ABA value restoration), and commit.
   - Compare 3 policies: (a) plain cached verdict, (b) full serial replay on any change, (c) selective dependency-vector revalidation.
   - Prove **ZERO stale acceptances**, **100% decision equivalence to full serial replay** after one quiescent retry, exact failure counts of plain cached verdict, and measure exact checker-call savings on a balanced mixture of relevant and irrelevant writes (verify the `>= 25%` savings gate!).
   - Verify byte-identical output across `-I -B`, `-I -O -B`, `-I -B -W error`.

### Deliverable 3: Clean Upstream PR Staging Bundle for `Toolbloxindex/OpenStriker` (`deliverable/upstream_pr_openstriker/`)
Stage a clean working copy of `raw/os` into `deliverable/upstream_pr_openstriker/repo_copy/` and prepare **clean, minimal, high-value upstream diffs** strictly obeying `raw/os/CONTRIBUTING.md`:
1. **Patch A (`01_decimal_gate_bypass.patch`):** Harden `examples/worked_lp_dual_certificate/verify_dual.py` (strict JSON decoding rejecting floats, scientific notation, NaN/Inf, Python `bool`s, duplicate keys; preserving exact integers and rational strings) + minimal negative-control tests in `tests/` that FAIL on unpatched `raw/os` and PASS after patching!
2. **Patch B (`02_playbook07_enclosures_and_watchdog.patch`):** Fix `playbooks/07-exact-certificates-and-lean4-craft.md` (signed 4-corner interval product rule, negative-$t$ logarithm Taylor remainder tail bound vs alternating-series assumption, PSD leading-minors clarification) + remove unsupported `--once` flag in `gates/README.md` + add a minimal stdlib regression test in `tests/`.
3. Run BOTH required upstream checks on the patched `repo_copy/`:
   - `python3 -m unittest discover -s tests`
   - `python3 tools/preflight_release.py examples/worked_lp_dual_certificate`
   - Plus confirm ZERO em dashes (U+2014) anywhere in patched files, ZERO `/home/` paths, ZERO internal project IDs!
4. Draft a crisp, publication-grade PR description `deliverable/upstream_pr_openstriker/PR_DRAFT.md` in plain technical English (no em dashes, no internal IDs, transparent AI-assistance note per `CONTRIBUTING.md` + end with `> Automated posting by agentic team with human oversight.`) and run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/upstream_pr_openstriker/PR_DRAFT.md --dupes --strict`
   Iteratively fix until `verify_apros_gate.py` returns `0` violations!

### Deliverable 4: Formal T1-T4 `SOP27_WHY_PEEL_SMAT_OPENSTRIKER.md`, `FINDINGS.md`, and `SHA256SUMS`
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_arxiv34628_openstriker/SOP27_WHY_PEEL_SMAT_OPENSTRIKER.md` with rigorous T1 (Prototype/Capacity), T2 (Basis/Metric), T3 (Dual/Inversion), and T4 (Certified Bedrock + exact scope & falsifier) passes across ALL key surprises/walls (SMAT span/dependency wall, SMAT stale-decision wall, OpenStriker fiber-erasure wall, OpenStriker dual-check statement-drift wall, and signed-interval/log-tail enclosure false-bedrock wall), checking what survives recursively.
2. Seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` clean, `0` `__pycache__`, `0` `/home/` leaks in deliverable code/docs).
3. Write a compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_arxiv34628_openstriker/FINDINGS.md` (`<=38` lines) summarizing:
   - Exact Round 2 audit verdict on Round 1's patches & odd-cycle proof (including any new edge cases caught, e.g. `bool`/duplicate-key/sci-notation),
   - Exact numbers from Deliverable 1 (120 perms, 118 unmatched, 96 perturbations, 32 shifted LPs, 93,636 intervals, 792 series, 3x R4 SHA-256),
   - Exact numbers from Deliverable 2 (total interleavings checked, 0 stale accepts, replay equivalence, % checker calls saved, ABA/incomplete-manifest verification),
   - Upstream PR readiness status (`unittest` count, `preflight_release.py` exit code, `verify_apros_gate.py` exit code, `SHA256SUMS` check).

Execute completely and verify every command on disk before finishing.
