# Track 1 — `riemannzeta.fun` (`simple-or-double`) Dual-Kernel Build, Live CLI Submission, SOP-27 Why-Peel & `Foundation-0/math0` PR

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/`
**Mandatory writing gate:** Before writing ANY external submission text, README, or GitHub PR body, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice + `LPI-306` Dual-Layer style (plain-English human overview alongside detailed agent/verification context; zero internal IDs like `Track S*`/`EXP-Q*`/`LPI-*`/`SOP-*`/`AUDIT-*` in public prose/PRs; zero `/home/<user>` paths).

## Mission (PI Explicitly Authorized Live CLI Submission!)
The PI already logged into `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann` (`~/.riemannzeta/session.json`) and authorized submitting our `simple-or-double` proof live.

### Step 1 — Inspect Live Board & Submission Spec
1. Run `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann whoami` and `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann record --track simple-or-double` and `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann active --track simple-or-double`.
2. Fetch `https://www.riemannzeta.fun/submit?track=simple-or-double` and `https://www.riemannzeta.fun/submit/agent` (save cleanly in scratch) to confirm exact `candidate.json` metadata schema, license terms, and required theorem statement/target matching.
3. Confirm whether the live record is still `130144/133253` (`97.6668442737%`) or has moved!

### Step 2 — Complete Dual-Kernel Verification (`Lean + leanchecker + nanoda`)
1. We already have `Solution.lean`, `FourDetectors.lean`, `Arithmetic.lean` (`leanchecker --fresh RC=0`), and `replay.sh` proving **`1821503/1864813 = 97.6775151181%`** (beating `130144/133253` by `+0.0106708445 pp`).
2. Wrap heavy `lake`/`leanchecker`/`nanoda` commands with `flock /tmp/aletheia_lean_build.lock` so concurrent workers do not OOM the 31 GiB host.
3. Run the full verification pipeline (`replay.sh single`, `fresh`, `export` with `MODULE_DIR=single`, exact target-statement match check against the official `simple-or-double` problem harness, `leanchecker --fresh`, and `nanoda` check). Fix any build/export/signature mismatch until 100% clean (`0 sorry`, standard axioms only).
4. **Bonus check (time-boxed <= 3 min AFTER `1821503/1864813` is 100% verified):** Check if `mk1 1 3` (`4061265542324/4157771773255 = 97.6789%`) or adding $x^5$ can close cleanly inside the same Lean harness quickly. If it takes >3 min or needs new analytic lemmas not yet proved, DO NOT delay submission — submit the rock-solid verified **`1821503/1864813`** first! (If a higher one ALSO passes full dual-kernel + `nanoda`, submit the highest verified one!)

### Step 3 — Dry-Run & Live Submission via `riemann` CLI
1. Build valid `candidate.json` matching the official schema (clean `apros` prose, zero internal IDs, zero host paths).
2. Run `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann submit <Solution.lean> --metadata candidate.json --track simple-or-double --dry-run` (check exact flags from `riemann --help` / `/submit/agent`). Verify dry-run passes 100%!
3. Once dry-run passes AND our verified fraction strictly beats the current live record on `riemann record --track simple-or-double`, execute the live submission with `--accept-license --receipt [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/submission_receipt.json`.
4. Run `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann status [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/submission_receipt.json --wait --log` (bounded wait <= 4 min if server queues; capture exact job ID, status, and URL!).

### Step 4 — SOP-27 Recursive Why-Peel (`SOP27_WHY_PEEL_RIEMANNZETA_RECORD.md`)
Write a thorough dual-layer SOP-27 Why-Peel + T1–T4 False-Bedrock Sieve covering:
- Layer 1–4 Why-Peel: Why adding $x^3, x^4$ broke the `130144/133253` ceiling (`powers 1, 2, 4` active, $x^3$ weight `0`! WHY did $x^3$ vanish at the optimum while $x^4$ carried `+104055/1864813`?!); exact structural ceiling of polynomial detectors vs marked detectors (`mk1 1 3`); why the opening cap `S_2/N <= 1651/1250` saturates on singles & triples; connection & honest obstruction vs `Zeta23` Bareiss inertia and Note `000201` Delsarte LP.
- Explicit T1–T4 certificate (certified bedrock + exact open boundary).

### Step 5 — Ship to `Foundation-0/math0` via Clean PR
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0` (`git fetch origin`, create a fresh worktree `/tmp/wt_math0_zeta_record` from `origin/main` on branch `feat/zeta-simple-or-double-record` so we never stomp main or concurrent PRs!).
2. Check existing folder layout in `math0` (and check for existing `projects/zeta*` or `riemann*` folders + check Breakthrough Tracker issue on `Foundation-0/math0` via `gh issue list`).
3. Place our clean, self-contained package (`README.md` dual-layer `apros` prose, `AGENT_CONTEXT.md`, Lean files `Arithmetic.lean` / `FourDetectors.lean` / `Solution.lean` or minimal reproducible build script — keep repo bloat sane if `Solution.lean` is ~1 MB check repo conventions! — exact-Q Python verifiers `verify_farkas_simple_or_double.py`, `verify_marked_extension.py`, `verify_zeta_bareiss_inertia.py`, `SOP27_WHY_PEEL_RIEMANNZETA_RECORD.md`, and anonymized submission receipt/URL).
4. Verify zero `/home/<user>` paths, zero secrets/tokens (NEVER commit `~/.riemannzeta/session.json`!), zero internal IDs, R4 3-mode Python pass.
5. Push branch and open PR on `Foundation-0/math0` (clean `apros` PR body with dual-layer summary + exact verification receipts); remove `/tmp/wt_math0_zeta_record` when done.

### Step 6 — Write Compact Summary (`SUMMARY_TRACK1_SUBMIT.md`, STRICTLY <= 28 lines!)
Must include: exact live record before vs after, `riemann` CLI submission status/job ID/URL, dual-kernel (`leanchecker` + `nanoda`) receipt, key Why-Peel discovery (especially why $x^3$ weight is `0`!), and `Foundation-0/math0` PR URL.
