# Wave-17 Ledger Reconciliation & SOP-8 `aletheia-corpus` Sync (PRs #30-#34 + Active V19/V20/LPI-409)

Reconcile PRs #30-#34 across all 5 expedition ledgers, register active frontier runs `V19`, `V20`, and `LPI-409`, verify all health/formula gates, and execute a full SOP-8 `Foundation-0/aletheia-corpus` compile, 3x verify, scrub check, SHA-256 verification, commit, and push to `origin/main`.

## Strict Rules
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (never mix `PYTHONPATH` with `-I`).
- Never use `pkill`, `killall`, or `leanchecker --help`. Never write `[REDACTED_SECRET:unix_home_path]` paths into public/corpus markdown.
- Never drop existing verified entries; keep `K-09` open WIP in `cartography/EXPERIMENTATION_QUEUE.md` strictly `<= 25` (closing rows 96, 97, 98 for `V17`, `V18`, `LPI-406` frees 3 slots so adding `V19`, `V20`, `LPI-409` keeps open WIP at `<= 23/25`!).
- Verify `cartography/PI_INBOX.jsonl` remains valid JSONL with 0 parse errors and 0 duplicate IDs.
- Keep all external/corpus prose clean (`apros` style: crisp, factual, no em-dashes).

## Exact Tasks
1. **Reconcile PRs #30-#34 (`DONE / SHIPPED`) across all 5 expedition ledgers** (`cartography/PI_IDEAS_LEDGER.md`, `cartography/EXPERIMENTATION_QUEUE.md`, `cartography/UPSTREAM_PR_QUEUE.md`, `cartography/PI_INBOX.jsonl`, `verification/AUDIT_LOG.md`):
   Read receipts/findings briefly if needed for exact theorem/contrast highlights:
   - **PR #30 (`LPI-406`, Stage-2 ML & Weight-Space Compression Transfer of `V15`):**
     - Repo/PR: `Moissanite-Labs/weft-loom#74` (`https://github.com/Moissanite-Labs/weft-loom/pull/74`), SHA `c54eeda8b6603f95fa43d6e803bcef8c310b38dd`, path `studies/vertical-collapse-ml-transfer/`, refs `[REDACTED_SECRET:private_org_ref]#55`.
     - Receipts: `scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/{AUDIT_FLASH_LPI406_VERDICT.md,NANO_SHIP_LPI406_RECEIPT.md,deliverable/FINDINGS.md}`.
     - Verified stats: 319 `Init`-only Lean 4.37.1 thms (39 new + 280 `RigidityCollapse`), 18 Holm contrasts / 16 paired seeds, blinded Flash 7/7 PASS (0 defects, `1,074/1,074` independent stdlib checks across 3 modes), 41/41 SHA-256 OK, `apros 0/0`, 8/8 CI green incl. CodeQL.
     - Close queue row 98 (`DONE / SHIPPED`).
   - **PR #31 (`LPI-407`, Stage-2 ML, Autoregressive & Multi-Agent Transfer of `V16`):**
     - Repo/PR: `Moissanite-Labs/weft-loom#75` (`https://github.com/Moissanite-Labs/weft-loom/pull/75`), SHA `a3f9f500faf3ebcc158cf8ae3c55bb1eaecc7b44`, path `studies/bio-threshold-ml-transfer/`, refs `[REDACTED_SECRET:private_org_ref]#56`.
     - Receipts: `scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/{AUDIT_FLASH_LPI407_VERDICT.md,NANO_SHIP_LPI407_RECEIPT.md,deliverable/FINDINGS.md}`.
     - Verified stats: 361 `Init`-only Lean 4.37.1 thms (31 new + 330 source, `1,693/1,693` env theorem-constants axiom-clean), 12/12 primary Holm pass across 20 contrasts / 16 seeds (`7/8` stress forecasts; 214W/17T/89R), blinded Flash 7/7 PASS (0 defects, 3 modes byte-identical), 41/41 SHA-256 OK, `apros 0/0`, 8/8 CI green incl. CodeQL.
     - Log as `DONE / SHIPPED` (closed row, 0 open WIP impact).
   - **PR #32 (`V17`, Exact Optimal Transport, Detailed Balance vs Cycle-Affinity Dissipation, Gradient Flows & TUR / Onsager):**
     - Repo/PR: `[REDACTED_SECRET:private_org_ref]#57` (`https://github.com/[REDACTED_SECRET:private_org_ref]/pull/57`), SHA `15e757bd16875677d51552a7406060d459fffd22`, path `studies/equilibrium-transport-dissipation/`.
     - Receipts: `scratch/sprint_dec24/v17_equilibrium_transport_dissipation/{AUDIT_FLASH_V17_VERDICT.md,NANO_SHIP_V17_RECEIPT.md,deliverable/FINDINGS.md}`.
     - Verified stats: 616 `Init`-only Lean 4.37.1 thms across 23 modules (372 theory + 244 cert, 2 axiom-free, `2,568/2,568` env thm constants axiom-clean), 64 genuine / 116 tampered / 51 malformed, 1,800 random mutants Lean==Python parity, 207,660 exact checks, 14 falsified shortcuts, blinded Flash 7/7 PASS (0 defects, `133/133` anchors, `92/92` rational checks), 35/35 SHA-256 OK, `apros 0/0`, CI `verify: pass`.
     - Close queue row 96 (`DONE / SHIPPED`).
   - **PR #33 (`V18`, Exact Social Choice, VCG Payments, Stable Matching & 3f+1 Byzantine Consensus):**
     - Repo/PR: `[REDACTED_SECRET:private_org_ref]#58` (`https://github.com/[REDACTED_SECRET:private_org_ref]/pull/58`), SHA `215abe059edddeeea86e45939b4ece7b3009fe5b`, path `studies/mechanism-matching-consensus/`.
     - Receipts: `scratch/sprint_dec24/v18_mechanism_matching_consensus/{AUDIT_FLASH_V18_VERDICT.md,NANO_SHIP_V18_RECEIPT.md,deliverable/FINDINGS.md}`.
     - Verified stats: 560 `Init`-only Lean 4.37.1 thms across 23 modules (9 axiom-free, `2,065/2,065` env thm constants axiom-clean, 225 verdict thms), 62 genuine / 103 tampered / 63 malformed, 1,200 random mutants Lean==Python parity, 377,585 exact checks, 10 falsified shortcuts, blinded Flash 7/7 PASS (0 defects, `93/93` anchors, `34/34` checks), 35/35 SHA-256 OK, `apros 0/0`, CI `verify: pass`.
     - Close queue row 97 (`DONE / SHIPPED`).
   - **PR #34 (`LPI-408`, Stage-2 ML, Sampling & Optimization Transfer of `V17`):**
     - Repo/PR: `Moissanite-Labs/weft-loom#76` (`https://github.com/Moissanite-Labs/weft-loom/pull/76`), SHA `092dee07979d4a6b13ac7a9e3b5ac2d1d22e64bd`, path `studies/transport-dissipation-ml-transfer/`, refs `[REDACTED_SECRET:private_org_ref]#57`.
     - Receipts: `scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/{AUDIT_FLASH_LPI408_VERDICT.md,NANO_SHIP_LPI408_RECEIPT.md,deliverable/FINDINGS.md}`.
     - Verified stats: 392 `Init`-only Lean 4.37.1 thms (20 new + 372 reused), 16/20 Holm pass (170W/73T/77R; headline separation: steady non-reversible current cuts asymptotic variance on 48/48 cyclic problems yet slows TV mixing time on 23 vs 1 improved, `p_Holm=45/4096`), blinded Flash 7/7 PASS (0 defects, `255/255` stdlib checks, `46/46` Lean citations, 1,039 oracle records / 11,241 fields), 54/54 SHA-256 OK, `apros 0/0`, 8/8 CI green incl. CodeQL.
     - Log as `DONE / SHIPPED` (closed row, 0 open WIP impact).

2. **Register Active Frontier Runs (`RUNNING`) in Ledgers + `AUDIT_LOG.md` Preregistration (net 0 WIP change -> `<= 23/25`):**
   - **`V19`** (`RUNNING`): Exact Golden-Ratio `Z[phi]` Diophantine Optimality & Steinhaus Three-Distance / Phyllotaxis Law, Sphere Packing (`A_2/Z^2 = 4/3`, `FCC/BCC = 32/27`, `D_4` kissing 24) & Ball-Bearing Epicyclic Clearance, Rigid-Body Euler Dynamics / Dzhanibekov Intermediate-Axis Instability & Explorer-1 Dissipative Major-Axis Rule, and Exact Additive-vs-Reductive Manufacturing Geometric Obstructions & Non-Containment Duality. Prompt SHA-256: `7a0d41a750f5204b280e734f30e499d2ee889b3d4dc1c6ab25590e1d59dbb63d`.
   - **`V20`** (`RUNNING`): Exact Control Theory over `Q` — Kalman Controllability/Observability Duality & Pole-Zero Hidden-Mode Instability, Discrete Schur-Cohn / Continuous Hurwitz / Cayley-Tustin Lyapunov & Switched-System Paradox, Discrete Waterbed Sensitivity Law & Non-Minimum-Phase Zero Initial Undershoot, Pure-Delay Stability Ceiling, Passivity-vs-Small-Gain Separation, and Luenberger Separation Failure under Actuator Saturation. Prompt SHA-256: `d6f743cd72e2459ee9db0525d93afd0023dfe5864e936e753e54a352ef3a41db`.
   - **`LPI-409`** (`RUNNING`): Stage-2 Multi-Agent Aggregation, Incentive Routing, Stable Matching & Fault-Tolerant Consensus Transfer of `V18` (`[REDACTED_SECRET:private_org_ref]#58`). Prompt SHA-256: `b872d6b54254b15c4a47b744e738653f99325f49e02dd69382575c764ac79259`.

3. **Run Health & Formula Verification Gates:**
   - `$HOME/.local/bin/aletheia diagnose` (must be `HEALTHY 100.0`, 0 alerts/warns)
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` (must be `HEALTHY`, `K-09 <= 25`)
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` (must `PASS`)
   Fix any lint/WIP/schema warning if found before compiling corpus.

4. **Complete SOP-8 `Foundation-0/aletheia-corpus` Sync (Clean Compile -> 3x Verify -> Scrub -> SHA256 -> Push):**
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition && PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py --include-torus
   for i in 1 2 3; do PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/compile_aletheia_corpus.py --include-torus --verify-only || exit 1; done
   ```
   - Verify `publish/aletheia-corpus/SECRET_SCRUB_RECEIPT.json` shows `live_secrets_remaining = 0`.
   - Verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus && sha256sum -c SHA256SUMS` passes with `0` failures.
   - Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`:
     `Wave-17 corpus sync: PRs #30-#34 (weft-loom#74/#75/#76, definition#57/#58) + active V19/V20/LPI-409`
   - Run `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus pull --ff-only origin main` (if remote moved) and `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus push origin HEAD:main`. Record exact pushed commit SHA and confirm clean working tree!

5. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DEC27_WAVE17_LEDGER_SYNC_RECEIPT.md` (`<= 45` lines) containing:
   - Status (`PASS` / `FAIL`)
   - Expedition ledger files updated, `K-09` exact open WIP count (`X/25`), `PI_INBOX.jsonl` unique count / 0 parse errors
   - `aletheia diagnose`, `epistemic_health_check.py`, `crystal_formula_check.py` verdicts
   - `compile_aletheia_corpus.py` 3x `--verify-only` result, `SECRET_SCRUB_RECEIPT.json` secret count (`0`), `sha256sum -c SHA256SUMS` count & `0` failures
   - Exact pushed `aletheia-corpus` commit SHA and `git status -sb` clean confirmation.
