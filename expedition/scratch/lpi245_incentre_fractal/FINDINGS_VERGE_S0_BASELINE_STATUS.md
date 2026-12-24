# Stage S0 Status Receipt: Foundation-0/verge Squeeze Baseline (@definition-root)

- **Privacy Boundary:** Strictly metadata-only receipt; zero private Issue #1 text and zero private repo prose included.
- **Private Deliverables (`0700` `[REDACTED_SECRET:private_org_ref]/`, `0600` files):**
  - `[REDACTED_SECRET:private_org_ref]/ISSUE1_EXACT.md` (`23` lines, SHA-256 `23ac65b19f16c49c36e8fd6158f803dfbcd7725ceb1e72ec70bb49f17bb7cb9d`)
  - `[REDACTED_SECRET:private_org_ref]/VERGE_SQUEEZE_S0_BASELINE.md` (`164` lines, `0` em dashes, SHA-256 `18d3532eb7515ca4a81294173515cbf5a116ad21fab7e0ea01f1895cf7e4de49`)
- **Target Inventory & Coverage Breakdown (`m = 6` primary targets `P1..P6`):**
  - Standalone `D_0` (`[REDACTED_SECRET:private_org_ref]/lean`): `0` covered, `0` partial, `6` `UNCOVERED_OBSTRUCTED`.
  - Upstream reference model: `4` `COVERED_NONCONSTRUCTIVE`, `2` `PARTIAL` (non-constructive + semantic-bridge/tower gaps), `0` unified constructive.
  - Formalized candidate signature in `VERGE_SQUEEZE_S0_BASELINE.md`: `14` structural axioms `A1..A14` + `1` non-constructive existence oracle `E0`, plus 3x3 targeted Round S1 pinch briefs (Angles 1/2/3).
- **Live Verge `M9` (`axiom-prune`, `/tmp/verge_wt_m9@507c581`, isolated copy):** `proof_constants=907`, `with_axioms=850`, `certified_reductions=57` (`P1=20, P1X=9, P2=28`; `0` source-ranged in 4 core modules), `became_axiom_free=2`, `independent_check_covered=881`, `mismatches=0`, `kernel_rejected=0`.
- **Live Verge `M3` (`motif-scan`, `/tmp/verge_wt_m3@73a9d24`, isolated copy):** `user_theorems=183`, `K_before=49666`, `K_after=49598`, `Delta_K=68`, `ratio=1.001371` (`0.137%`), `accepted=3`, `cross_library=0`, `rejected_not_positive=565`, `DI-1=ADMITTED`.
- **Live Verge `M13` (`/tmp/verge_wt_m13@626741b` exact-Q probe):** `[REDACTED_SECRET:private_org_ref]/scratch/m13_d0_probe.py` exit `0` (`verge_m13_d0_probe.json`), verifying `exact_psd_or_refute_all`, `run_lakatos_loop`, `solve_pencil`, `solve_lmi`, and `solve_binary_form` across 3 `D_0` baseline probes (`REFUTED -> EXACT`, `INFEASIBLE -> ENCLOSURE_WITHIN_BOX`, `EXACT` + `EXACT_PRIMAL_DUAL`).
- **Repo Integrity:** `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` untouched (`9cf8a00`, clean tree, `.lake` untouched, PR `#3` & `alpoge.md` untouched).
- **State:** Stage S0 complete; parked alive on `swarm_wait` for Round S1.
