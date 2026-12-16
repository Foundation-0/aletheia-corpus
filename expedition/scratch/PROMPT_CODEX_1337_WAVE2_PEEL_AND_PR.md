# Auto-Triggered LPI-108 SOP-27 Why-Peel + LPI-95 Neighbor Excavation + Foundation-0/math0 PR: portal_1337_wave2

`LPI-108` (`breakthrough_autopeel_check.py`) automatically triggered an independent **`SOP-27` Recursive Why-Peeling (`L0 -> L5`) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) + `LPI-103` `FUTURE_BACK_UNLOCKS.md` + Build-in-Public `Foundation-0/math0` Study PR** on the verified `N1` discoveries in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/REPORT_1337_RESEARCH_WAVE2.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2_receipt.txt` (`CERT_SHA256=d02286ff8357edf0d8b5981aa99cbfdb743e781e56fa8d222d1364eadfaf7cee`)

## Strict Guardrails
- **NO `lake build` or Lean compilation** (host `MemAvailable < 8 GiB`; exact `int` / `fractions.Fraction` / SymPy via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` if needed, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`).
- **NO third-party PRs or comments** (`external_PRs=0`); `1337isnot1337` upstream candidates stay logged in `UPSTREAM_PR_QUEUE.md` awaiting PI sign-off.
- **Public PR target:** **`Foundation-0/math0`** ONLY (new branch off `origin/main`, cloned to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/math0_1337_wave2_peel/` and `rm -rf` cleanly before exit!).
- **Git & public writing hygiene (`apros`, `SOP-24`):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) and apply Raz's prose voice to the `math0` PR README/report, PR body (`--body-file - <<'EOF'`), and Breakthrough Tracker `#54` comment.
  - Author & committer `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers, ZERO internal IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO AI/model/vendor names in public PR files/comments! Credit `1337isnot1337/solved-conjectures` honestly by name & commit SHAs.
- **Verification hygiene:** Zero bare `assert`s, zero floating-point proofs, `3x -I PASS` (`-I -B`, `-I -O -B`, `-I -B -W error`), deterministic cert JSON + `SHA256SUMS` (`sha256sum -c SHA256SUMS`), `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` on BOTH local scratch treatise/verifier AND the staged `Foundation-0/math0` study directory!

## Mission
1. **Read Primary Local Artifacts First:**
   Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/REPORT_1337_RESEARCH_WAVE2.md` and its exact verifier + cert JSON cleanly.
2. **Execute Deep `SOP-27` Recursive Why-Peeling (`L0 -> L5`) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) across the 3 Core Operators:**
   - **Core A — Restricted Selector Cycle Threshold (`h+1`), Shortest-Path Bellman Kernel & 2-WL Collapse:**
     - Peel *why* the distance from `(V, p)` to `(U, 1)` splits cleanly into `d = h - |U cap V|` (`p = 1`) vs `g - d` (`p != 1`), *why* rooted shortest count collapses to `g * binom(t-h, h) * (h!)^2`, *why* uniform depth-2 forces `<= g(1 + h(t - h + 1))`, and *why* ordinary joint 2-WL terminates at exact round `1 + ceil(log_2 G)` (`G = h` even `t`, `G = g` odd `t`).
     - **Neighbor push (`U-1..U-5`):** Prove all-parameter sharpness / obstruction: can 2-WL distinguish the uniform depth-2 family in `ceil(log_2 G)` rounds (sharpness of the `+1`), and what happens for general `k`-WL or asymmetric selector alphabet sizes?
   - **Core B — Marble Walk Stretched Lower Tail (`d + N b log mu < 1` 2x Sharpening), Exact Moment LP & Rational/Algebraic Generating Series:**
     - Peel *why* eliminating the factor of 2 (`d + 2Nb log mu < 1` -> `d + Nb log mu < 1`) drops out of a single exact block-independence / renewal-factorization operator, and *why* the fixed-`(N, j)` near-perfect generating series is **rational** while `R_N` is **algebraic** (transfer-matrix / kernel method / D-finite vs algebraic boundary!).
     - **Neighbor push (`U-1..U-5`):** Test whether the `d + Nb log mu < 1` threshold is **sharp** (does there exist a matching upper bound or tight phase-transition constant `1/(N log mu)` for `E[M]/log k`, or an exact minimal polynomial / degree bound for `R_N` at small `N = 1, 2, 3`?); test exact closed-form sharpness of the Moment LP `min_{2<=i<m} i + (T - C(i,3))/C(i,2)` and the `q >= 20` switch `1003 -> 17/800`.
   - **Core C — PR #2490 Reciprocal Digons, Three-Lists (`h + s >= 1 + 2r`) & Paired Dual Caps:**
     - Peel *why* the degree-5 order-16 negative-set bound (`Sigma W <= -1050 => >= 117`), reciprocal digon/three-list inequality `h + s >= 1 + 2r`, and threshold-39 rescue `1579/925` + paired caps share a single LP-dual / discharging-weight obstruction!
     - **Neighbor push (`U-1..U-5`):** Test exact tightening of the `1579/925` threshold or `>= 117` negative-set bound (or prove exact LP optimality / tightness with exact rational dual witnesses!).
   - **Cross-Core Exact-Operator Unification & Honest Bedrock Stop:**
     - Check whether Cores A, B, and C share an exact typed Bellman/transfer-matrix/LP-dual boundary operator (zero Law-5 vocabulary smuggling — tag `N0` if distinct!) and stop cleanly at physical/combinatorial bedrock.
     - If all genuine threads reach bedrock and no unverified second-order `N1` remains, end the treatise cleanly with `<!-- SOP27-BEDROCK: STOP -->` so `LPI-108` knows recursion cleanly bottomed out (omit that marker ONLY if a genuinely brand-new unpeeled `N1` theorem emerges that warrants a Depth-2 peel!).
3. **Write Local Treatise & Independent Exact-Z/Q Verifier:**
   - Write treatise to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/SOP27_WHY_PEEL_1337_WAVE2.md`
   - Write independent verifier `verify_1337_wave2_peel.py` + `SOP27_1337_WAVE2_CERT.json` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/`, passing `3x -I` (`0` bare asserts, `0` pycache) and `aletheia audit-check --safety-scan PASS`.
4. **Ship Clean Build-in-Public Study PR to `Foundation-0/math0` (`LPI-103` `FUTURE_BACK_UNLOCKS.md` included!):**
   - Stage a self-contained study folder under `Foundation-0/math0` (matching current `math0` repo layout — inspect `origin/main` first!) containing:
     - Clean `apros`-styled `README.md` / mathematical report (`0` internal IDs/host paths/vendors)
     - `FUTURE_BACK_UNLOCKS.md` (`LPI-103`, clean public prose, `0` internal IDs)
     - Standalone `3x -I PASS` exact-Z/Q verifier script(s) & deterministic cert JSON
     - `SHA256SUMS` (`sha256sum -c SHA256SUMS PASS`)
   - Run `aletheia audit-check --safety-scan PASS` on the staged folder, commit cleanly (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` trailers), push branch, open PR on `Foundation-0/math0`, and post a concise `apros` comment on Breakthrough Tracker `#54`.
5. **Clear `K-15` State & Update Ledgers:**
   - Run:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled portal_1337_wave2 --treatise [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2/SOP27_WHY_PEEL_1337_WAVE2.md`
   - Run `--scan` to verify `K-15` status.
   - Append concise entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

## Output Receipt
Write a concise receipt (<= 25 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_wave2_peel_pr_receipt.txt`
containing:
- Core A, B, C verdicts (`N0`/`N1`) + exact verified formulas/sharpenings/obstructions
- `PR_URL`, `COMMIT_SHA`, `TRACKER`
- `VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `PUBLIC_CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS`
- `K15_STATUS=...`, `BEDROCK_MARKER=YES|NO`, `LAKE_BUILDS=0`, `THIRD_PARTY_PRS=0`, `CLEANUP_OK`.
