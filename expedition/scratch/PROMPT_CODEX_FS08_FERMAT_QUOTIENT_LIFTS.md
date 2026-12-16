# Frontier Strike FS-08 — Classification of Fermat-Quotient Order-3/4 Supercongruence Lifts (Anthropic API Batch Pilot 4 + Exact-Z/Q Proof & math0 PR)

You are an autonomous frontier mathematical research & verification engineer executing PI-greenlit Frontier Strike **FS-08** (6th and final strike of the Dec 16 greenlit wave).

## Context & Primary Inputs (Read Before Starting)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json` (`FS-08` entry) and `REPORT_4M_CORPUS_RECURSION.md`.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p3/` — especially:
   - The Depth-2 `D2-4` exact mod-$p$ lift criterion proved in `Foundation-0/math0#145`:
     on prefix hits $s < p$, order $\ge 3$ holds iff $(S - 8q)/p + 2qS - 4q^2 - L + [h=1]B \equiv 0 \pmod p$ (`49/75,791` hits across `167` primes, `36` misses above $p=29$).
   - The existing Anthropic Message Batches API runner/client used in Pilot 2 / Pilot 3 (`scratch/api_open_math_cascade_p3/` or `scratch/anthropic_*` scripts) so you reuse the exact tested API endpoint, model names, key loading from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/chabi/claude.txt` (or wherever `chabi/claude.txt` is located — check `ls ~/Projects/expedition/chabi/` or `~/Documents/` without EVER printing key characters!), and exact token/USD spend logging.
3. Optional cross-check only if already present on disk (do NOT edit): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs01_q21_forcing/` (check exact-operator bridges or obstructions strictly under Law 5 — zero smuggling).
4. Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY external GitHub prose (`README.md`, `THEOREMS.md`, PR body, tracker comment).

## Hard Safety, Budget & Hygiene Constraints
- **Pure mathematics ONLY** (zero ML/RL/inference/quant/WSP topics — 100% compliant with `H4`).
- **API Budget Cap (STRICT):** Spend **at most `$4.00 USD` total** on Anthropic Message Batches API (`50%` batch discount; Tranche A has `$490.40` remaining). Use **1 clean, focused, high-leverage batch** (e.g., 4–8 carefully designed mathematical attack prompts targeting distinct exact algebraic structures) — do NOT spray redundant prompts or poll endlessly. If the Anthropic API key is unavailable or the batch endpoint errors/times out after reasonable wait, log the exact status and complete the entire exact mathematical derivation, large-prime computation, proof, and PR directly yourself!
- **ZERO KEY LEAKS (`KEY_LEAKS=0`):** Never print, log, echo, serialize, or commit ANY character of the API key anywhere (logs, receipts, JSON, stdout, git).
- **`LAKE_BUILDS=0`:** Host `MemAvailable < 8 GiB`; do NOT run `lake build` or `leanchecker`.
- **`THIRD_PARTY_PRS=0`:** Push ONLY to `Foundation-0/math0`.
- **ZERO bare `assert`s** in all Python verifiers; enforce `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
- **Public repo hygiene (STRICT):** In `Foundation-0/math0` files, commit messages, PR title/body, and issue comments:
  - Author & committer MUST be `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers.
  - ZERO internal IDs (`FS-08`, `LPI-*`, `SOP-*`, `K-15`, `EXP-*`, `Pilot 4`, `D2-4`, `Track *`, `AUDIT-*`).
  - ZERO AI vendor/model/CLI/API names or API spend figures.
  - ZERO `/home/<user>` paths, ZERO secrets, ZERO `__pycache__`.

## Mathematical Objectives (Steelman, Prove, Falsify, Push to Bedrock)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs08_fermat_quotient_lifts/`.

1. **Exact Classification of Order-3 & Order-4 Lifts Beyond Prefix Hits:**
   - Reconstruct the exact binomial/supercongruence lift operator from `api_open_math_cascade_p3/` (`math0#145` D2-4) cleanly from first principles.
   - **Aim 1 (Order-3 complete lift law):** Extend the prefix criterion $(S - 8q)/p + 2qS - 4q^2 - L + [h=1]B \equiv 0 \pmod p$ beyond $s < p$ to ALL heights $h \ge 1$ and multi-carry / non-prefix hits $s \ge p$, deriving the exact piecewise **first-stable height** $h^*(p, \text{carry profile})$ and proving why the `36` misses above $p = 29$ occur (and whether they are governed by an explicit finite algebraic/carry obstruction or higher $p$-adic digit condition!).
   - **Aim 2 (Order-4 mod-$p^4$ lift criterion):** Push one exact $p$-adic digit deeper via $p$-adic expansion / Morita $\Gamma_p$ / harmonic sums $H_{(p-1)/2}$ / Bernoulli numbers $B_{p-3}$ to derive the exact **necessary and sufficient mod-$p$ condition for order $\ge 4$** on order-3 hits! Compute ALL order-3 and order-4 hits exhaustively over a substantially larger exact prime range (e.g., all odd primes $p \le 500$ or as deep as fast exact `int` arithmetic allows in `< 60s`) to test sharpness, count exact survivors, and check if ANY order-4 hits exist (or prove an exact structural wall / Wieferich-Wolstenholme obstruction!).
   - **Aim 3 (Exact-Operator Cross-Check — Law 5, Zero Smuggling):** Test exact bare-operator transfer vs. explicit obstruction against our $p$-adic Faulhaber $K = p-1$ wall (`math0#137`), Morita $\Gamma_p$ `p=3109` structure, and `FS-01` ($Q_{21}$ forcing if present on disk). Tag every result honestly (`N0` / `N1 PROVED` / `OPEN` / `OBSTRUCTED`); NEVER claim an unproved prime-density theorem!

2. **Adversarial Verification (`3× -I`, Zero Bare Asserts):**
   - Build standalone zero-shared-code verifier `verify_fs08_fermat_quotient_lifts.py` using ONLY exact integer / `fractions.Fraction` arithmetic (no floating point in proofs/certificates!).
   - Include at least 8 adversarial negative controls / mutation kills (perturbed carry terms, wrong boundary $[h=1]B$ sign, shifted Fermat quotient $q_p(2)$, false universal order-4 claim, dropped non-prefix carry, etc.) that MUST fail when mutated.
   - Generate `FS08_FERMAT_QUOTIENT_LIFTS_CERT.json`, compute `SHA256SUMS`, and verify:
     - `python3 -I -B verify_fs08_fermat_quotient_lifts.py`
     - `python3 -I -O -B verify_fs08_fermat_quotient_lifts.py`
     - `python3 -I -B -W error verify_fs08_fermat_quotient_lifts.py`
     - `$HOME/.local/bin/aletheia audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs08_fermat_quotient_lifts` (`PASS`, `0` findings).

3. **Mandatory `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) + `LPI-103` `FUTURE_BACK_UNLOCKS.md`:**
   - Write `SOP27_WHY_PEEL_FS08_FERMAT_QUOTIENT_LIFTS.md` peeling every proved theorem and obstruction from `L0` to physical/mathematical bedrock (`L5`), with explicit `BEDROCK_MARKER: YES` and all 5 neighbor lenses `U-1..U-5`.
   - Write `FUTURE_BACK_UNLOCKS.md` capturing concrete buildable follow-ups and explicit stop boundaries.
   - Mark `K-15` cleared locally via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled frontier_fs08_fermat_quotient_lifts --treatise [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs08_fermat_quotient_lifts/SOP27_WHY_PEEL_FS08_FERMAT_QUOTIENT_LIFTS.md`
     (and if `--check` shows `frontier_fs08_fermat_quotient_lifts__emergence`, clear that too if you already peeled its emergence inside the treatise!).

4. **Ship Clean Public PR to `Foundation-0/math0` (`SOP-11b`, `apros`):**
   - Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0-fs08`.
   - Create branch `feat/fermat-quotient-order34-lifts` from `origin/main`.
   - Place clean, public-hygiene-audited files in `studies/fermat-quotient-order34-lifts/`:
     - `README.md` (`apros` prose, zero internal IDs/vendor names/API spend/paths)
     - `THEOREMS.md` (complete self-contained proofs + honest `OPEN` boundaries)
     - `WHY_PEEL_ANALYSIS.md` (public-clean version of the `SOP-27` bedrock peel & neighbor sweep, zero internal tags)
     - `FUTURE_BACK_UNLOCKS.md` (public-clean unlock roadmap)
     - `verify_fermat_quotient_lifts.py` (exact-$\mathbb{Z}/\mathbb{Q}$, `0` bare asserts)
     - `CERT.json` & `SHA256SUMS`
   - Add path-scoped 3-mode CI workflow `.github/workflows/verify-fermat-quotient-lifts.yml` (matching `math0#145`/`#148`/`#149` conventions).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on the staged study directory AND verify `3× -I` directly inside the clone before committing!
   - Commit with `git -c user.name="Ahraz Arifuddin" -c user.email="shahid@askaconsult.com" commit` (verify `git log -1 --format=fuller` has zero `Co-Authored-By`).
   - Push branch & open PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/fermat-quotient-order34-lifts --title ... --body-file - <<'EOF'`.
   - Post a concise `apros` note on tracker `Foundation-0/math0#54` via `gh issue comment 54 --repo Foundation-0/math0 --body-file - <<'EOF'`.
   - Delete `$HOME/.cache/aletheia-work/math0-fs08` (`rm -rf`) and confirm removal (`CLEANUP_OK`).

5. **Local Accounting & Final Receipt (`<=22L`):**
   - Save local API spend metadata (if batch ran) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs08_fermat_quotient_lifts/API_SPEND_RECEIPT.json` (`KEY_LEAKS=0`), append a concise line to local `verification/AUDIT_LOG.md`, and do NOT leave dirty lockfiles.
   - Write a `<=22`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fs08_fermat_quotient_lifts_receipt.txt` listing: `VERDICT`, exact proved `N1` theorems (with verbatim equations & hit counts), exact `OPEN`/`OBSTRUCTED` walls, `PR_URL`, `COMMIT_SHA`, `TRACKER`, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`, `K15_STATUS`, `BEDROCK_MARKER`, `API_BATCH_ID`, `SPEND_USD`, `KEY_LEAKS=0`, `LAKE_BUILDS=0`, `THIRD_PARTY_PRS=0`, `CLEANUP_OK`.
