# Wave-16 Ledger Reconciliation & SOP-8 `aletheia-corpus` Sync (Resume & Complete, incl. PR #29 LPI-405 + Active LPI-406)

You are resuming and completing the Wave-16 ledger reconciliation & SOP-8 `Foundation-0/aletheia-corpus` sync that hit the previous timeout mid-corpus-compile (`HEAD` in `publish/aletheia-corpus/` is still `4bca3d0ca`).

## Strict Rules
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (never mix `PYTHONPATH` with `-I`).
- Never use `pkill`, `killall`, or `leanchecker --help`. Never write `[REDACTED_SECRET:unix_home_path]` paths into public/corpus markdown.
- Never drop existing verified entries; keep `K-09` open WIP in `cartography/EXPERIMENTATION_QUEUE.md` strictly `<= 25`.
- Keep all external/corpus prose clean (`apros` style: crisp, factual, no em-dashes).

## Exact Tasks
1. **Audit current state of the 5 expedition ledgers** (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition diff --stat`):
   - `cartography/PI_IDEAS_LEDGER.md`
   - `cartography/EXPERIMENTATION_QUEUE.md`
   - `cartography/UPSTREAM_PR_QUEUE.md`
   - `cartography/PI_INBOX.jsonl`
   - `verification/AUDIT_LOG.md`
   Verify that PR #25 (`Moissanite-Labs/weft-loom#71`, `LPI-403`), PR #26 (`Moissanite-Labs/weft-loom#72`, `LPI-404`), PR #27 (`[REDACTED_SECRET:private_org_ref]#55`, `V15`, 543 Lean thms), and PR #28 (`[REDACTED_SECRET:private_org_ref]#56`, `V16`, 535 Lean thms) are cleanly reconciled with exact SHAs, receipts, theorem counts, and verdicts (`DONE / SHIPPED` in `EXPERIMENTATION_QUEUE.md`).
2. **Add PR #29 (`LPI-405`, Stage-2 ML & Hybrid Architecture Transfer of `V13`) and active `LPI-406` (`V15` Vertical Collapse ML Transfer):**
   - Read receipts if needed:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/NANO_SHIP_LPI405_RECEIPT.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/deliverable/FINDINGS.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/PROMPT_ASTRA_LPI406_V15_VERTICAL_COLLAPSE_ML.md` (first 50 lines only for preregistration metadata)
   - Reconcile **PR #29 (`LPI-405`)** across all 5 ledgers:
     - Repo/PR: `Moissanite-Labs/weft-loom#73` (`https://github.com/Moissanite-Labs/weft-loom/pull/73`), commit SHA `9ff6ba51c44d97e02684ab64ae6eaa8612ad4302`, path `studies/hybrid-graph-layer-transfer/`, referencing `[REDACTED_SECRET:private_org_ref]#53`.
     - Verified numbers: 280 `Init`-only Lean 4.37.1 theorems across 13 modules (28 axiom-free), 16 paired seeds, 9/11 Holm pass + 2 ties, blinded cross-family Flash audit `7/7 PASS` (0 defects, 60/60 standalone stat checks), 43/43 SHA-256 OK, 9 CSVs byte-identical across 3 Python modes, `apros 0/0`, 8/8 CI green incl. CodeQL.
     - Honest boundaries recorded: clean tracking parallel fiber `3072/3072` vs pure mixing & series tied `1051/3072`, while noisy commands break rigid fiber (`1208/3072` vs voting `2529/3072` and Bayesian filtering `2543/3072`); clean graph audit `1728/1728` with proof witnesses & LP frustration `1591/1728` vs greedy `1551/1728`, while noisy graphs favor BP (`2492/3072` vs hard audit fallback `4379/9216`); zero-error interface `0/432` narrow / `144/144` full, while 24-bit bounded-error fingerprints bypass with `525/65536` (7-bit) and `63/65536` (10-bit) false matches.
     - Mark `LPI-405` as `DONE / SHIPPED` in `EXPERIMENTATION_QUEUE.md`.
   - Register active **`LPI-406`** (Stage-2 ML & compression transfer of `V15` `[REDACTED_SECRET:private_org_ref]#55`: zero-lateral-drift vertical pruning/quantization, Maxwell-Calladine rigidity auditing, Connelly prestress sign-reversal, Euler/cusp compression cliffs; bare operators: symmetric cut balance, self-stress quadratic form $w^\top \Omega w$, Hessian buckling/cusp discriminant $4a^3 - 27b^2$) in `PI_IDEAS_LEDGER.md`, `EXPERIMENTATION_QUEUE.md` (status `RUNNING`, keeping total open WIP `<= 25`), and `AUDIT_LOG.md` (preregistration entry with SHA-256 of prompt).
   - Also verify active `V17` (Optimal Transport / Detailed Balance vs Cycle-Affinity Dissipation / JKO / TUR) and `V18` (Arrow / VCG / Gale-Shapley / 3f+1 Byzantine) are registered cleanly and open WIP count is `<= 25`.
3. **Run Health & Formula Verification Gates:**
   - `$HOME/.local/bin/aletheia diagnose` (must be `HEALTHY 100.0`, 0 alerts/warns)
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` (must be `HEALTHY`, `K-09 <= 25`)
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` (must `PASS`)
   Fix any lint/WIP/schema warning if found before compiling corpus.
4. **Complete SOP-8 `Foundation-0/aletheia-corpus` Sync (Clean Compile -> 3x Verify -> Scrub -> SHA256 -> Push):**
   - Check `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus status -sb` (the interrupted run left partial edits / deleted `SHA256SUMS`; `compile_aletheia_corpus.py --include-torus` will regenerate cleanly — verify no stray untracked junk remains).
   - Run:
     ```bash
     cd [REDACTED_SECRET:unix_home_path]/Projects/expedition && PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py --include-torus
     ```
   - Run 3x `-I --verify-only` checks (standard SOP-8):
     ```bash
     cd [REDACTED_SECRET:unix_home_path]/Projects/expedition
     for i in 1 2 3; do PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py --include-torus --verify-only || exit 1; done
     ```
   - Verify `publish/aletheia-corpus/SECRET_SCRUB_RECEIPT.json` shows `0` live secrets (inspect exact JSON keys/counts).
   - Verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus && sha256sum -c SHA256SUMS` passes with `0` failures.
   - Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (concise commit message referencing Wave-16: PRs #25-#29 `weft-loom#71..73`, `definition#55..56` + active `V17/V18/LPI-406`, no internal IDs in commit message if avoidable or standard corpus sync format matching `git log -n 5`).
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus pull --ff-only origin main` (if remote moved) and `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus push origin HEAD:main`. Record exact pushed commit SHA!
5. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DEC27_WAVE16_LEDGER_SYNC_RECEIPT.md` (`<= 45` lines) containing:
   - Status (`PASS` / `FAIL`)
   - Expedition ledger files updated & `K-09` exact open WIP count (`X/25`)
   - `aletheia diagnose`, `epistemic_health_check.py`, `crystal_formula_check.py` verdicts
   - `compile_aletheia_corpus.py` 3x `--verify-only` result, `SECRET_SCRUB_RECEIPT.json` secret count (`0`), `sha256sum -c SHA256SUMS` count & `0` failures
   - Exact pushed `aletheia-corpus` commit SHA and `git status -sb` clean confirmation.
