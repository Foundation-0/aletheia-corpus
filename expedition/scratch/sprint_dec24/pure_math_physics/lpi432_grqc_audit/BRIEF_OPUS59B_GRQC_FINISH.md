ALETHEIA-SCOPE: pure-lean

# Synthesis & Verification Wrap-Up: Clean-Room Audit of `lukehutch/gr-qc` (Paper VI, Glennie $G_8 \le 4/27$ on $J_3(\mathbb O)$, 40 Lean Files, & `matmul-9-ov-4`)

All primary analysis, Lean file audits, exact-rational Glennie $G_8$ checks (`68/68` PASS), global-max exploration, `continuum`/`physics0` assumption audit, and `lukehutch/matmul-9-ov-4` SOP-10 checks are ALREADY complete in your working directory:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi432_grqc_audit/`

Do NOT redo the Lean scans, downloads, or hill-climbing exploration! Finish cleanly in <= 10 minutes:

1. **Complete 3x R4 Parity & Mutation Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`):**
   - Run `python3 -I -B run_r4_parity.py` (or directly verify `verify_glennie_j3o.py` and `mutate_glennie_j3o.py` across all 3 modes: `-I -B`, `-I -O -B`, `-I -B -W error`, confirming exit 0, empty stderr, byte-identical stdout across modes, `100%` mutation kill rate, `0` survivors, `0` crashes, and `0` bare `assert`s in all `.py` files you wrote). Save clean R4 results to `R4_GLENNIE.json`.
   - Confirm strict clean-room hygiene (`lukehutch/gr-qc` has `license: null` — ZERO lines of code or prose copied verbatim from `lukehutch/gr-qc` into any deliverable file!).
2. **Synthesize Complete Report -> `OPUS59_GRQC_AUDIT_REPORT.md`:**
   - Read and synthesize ALL completed sub-reports and JSONs already on disk:
     - `agent_reports/paper6_nonglennie_lean_audit.md`
     - `agent_reports/old_files_delta_audit.md`
     - `agent_reports/papers_I_V_assumption_audit.md`
     - `agent_reports/matmul_9_ov_4_sop10.md` & `matmul_9_ov_4_decomp_check.json`
     - `LEAN_AUDIT_TABLE.json`, `meta/glennie_lean_classification.json`, `meta/lean_delta_886c_to_c49d.json`
     - `glennie_report_mode0.json`, `EXPLORE_GLOBAL_MAX_SUMMARY.json`, `R4_GLENNIE.json`
   - Structure `OPUS59_GRQC_AUDIT_REPORT.md` clearly:
     - **Executive Verdict** (honest Law-4 classification of every claim in `gr-qc` Paper VI + 40 `.lean` files: which theorems are genuinely proved in Lean vs postulated as axioms/`sorry`/opaque defs, whether the Glennie $G_8 \le 4/27$ bound is exact and whether `4/27` appears to be the global supremum over all spin-1 triples in $J_3(\mathbb O)$ vs family-specific, and whether any clean-room `N1`/`N2` standalone theorem emerged for our repos).
     - **Dec 5 (`886c8872`) -> Dec 30 (`c49d9242`) Delta & 40-File Lean Audit Summary** (exact counts, Paper VI additions, axiom/sorry breakdown).
     - **Independent Zero-Float Glennie $G_8$ Verification in $J_3(\mathbb O)$** (`68/68` exact rational checks, mutation kill rate, 3x R4 parity, and exploratory global-max findings clearly flagged as non-certifying float exploration).
     - **Exact-Operator Convergence & Obstruction Matrix vs `Foundation-0/{continuum,physics0,math0}`** (zero vocabulary smuggling — exact mathematical assumptions that match vs diverge!).
     - **SOP-10 Sibling Audit: `lukehutch/matmul-9-ov-4`** (exact algebraic decomposition check & whether it yields a genuine improvement or is known/flawed).
   - Zero `/home/<user>` paths in `OPUS59_GRQC_AUDIT_REPORT.md` (use `$HOME/...` or relative paths).
3. **Seal `SHA256SUMS`:** Generate `SHA256SUMS` covering `OPUS59_GRQC_AUDIT_REPORT.md`, `verify_glennie_j3o.py`, `mutate_glennie_j3o.py`, `run_r4_parity.py`, `R4_GLENNIE.json`, `LEAN_AUDIT_TABLE.json`, `EXPLORE_GLOBAL_MAX_SUMMARY.json`, and `agent_reports/*.md`, and confirm `sha256sum -c SHA256SUMS` passes `100%`.
