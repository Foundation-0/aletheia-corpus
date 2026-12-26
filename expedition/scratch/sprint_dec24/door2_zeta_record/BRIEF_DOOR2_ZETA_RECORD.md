ALETHEIA-SCOPE: pure-lean

# Door 2 Closer Strike: `riemannzeta.fun` `simple-or-double` World Record (Pure Math / Lean 4)

**Role:** Door-Closer (`profiles/closer.md`). Pure analytic number theory + Lean 4 formal verification (CPU + Lean only, zero GPU).
**Output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/door2_zeta_record/`
**Prior workspace (read-only reference — DO NOT overwrite existing files in `strike_b_zeta_delsarte/`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/`

## Objective (Kick Door 2 Wide Open -> Terminal `CLOSED_ARTIFACT`)
Take back and decisively widen the kernel-verified world record on **`riemannzeta.fun` track `simple-or-double`**:
- **Current live record (2026-12-25, NovaraX):** `5872578967643 / 6012138051253 = 97.6787112601162867%` (literally built on our `ahrazzle` four-powers proof by adding `mk1 1 2` — which we ALREADY had in `receipts/marked_extension.base.log` on Dec 23!).
- **Guaranteed immediate baseline already in our Dec 23 log:** `{x, x^2, x^4, mk1 1 3}` gives **`4061265542324 / 4157771773255 = 97.6788954230%`** (`+0.000184 pp` above NovaraX).
- **Primary ambition (Cycle 1 -> Cycle 2):** Do NOT stop at single-mark `mk1 1 3` if a multi-mark / higher-rank family (e.g. `{x, x^2, x^4, mk1 1 2, mk1 1 3}` or top `k` marked detectors from the 24-row matrix, or `mk2` / new marked / window-weight variations that stay cleanly provable inside `ajp88`'s RH foundation `72fead102f663d5c7a407964a13dc0cf9d977207`) achieves an even stronger, decisively un-snipeable record AND verifies cleanly through the full dual-kernel pipeline within our wall-time budget!

## Exact Execution Plan (3-Cycle Door-Closer Protocol)

### Cycle 1 — Exact-Q Search & Architecture Audit (First 5–10 min)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/` (`FourDetectors.lean`, `Arithmetic.lean`, `assemble.py`, `receipts/marked_extension.base.log`, `live/agent-guide.md`, `live/check_pinned`, `live/validate.py`, `live/ajp88.lean`, `sources/`).
2. Inspect the live `josusanmartin/riemann` submission format & verify its license (`Apache-2.0`/`MIT` per `agent-guide.md`); read the exact target theorem signatures and `rhFoundationCommit` (`72fead102f663d5c7a407964a13dc0cf9d977207`) so our submission matches the exact pinned target signatures bit-for-bit.
3. Write a 0-shared-code exact-`fractions.Fraction` Python optimizer `search_marked_record.py` (R4 clean, `-I -B`, zero bare `assert`s) to compute exact rational Gram matrices and exact vertex scores for:
   - Single-mark `{x, x^2, x^4, mk1 1 3}` (`4061265542324/4157771773255` — cross-check exact match to `marked_extension.base.log`!),
   - 2-mark `{x, x^2, x^4, mk1 1 2, mk1 1 3}`,
   - 3-mark / 4-mark / 5-mark / all-17-mark + ordinary powers `{x, x^2, x^4, x^6, ...}`,
   - Double-mark `mk2` or non-trivial linear combinations / higher degree weights if provable with the exact same analytic bridge lemma (keep the Lean bridge uniform and fast!).
   Save `marked_search_table.json` showing `(family, rank, exact_num/exact_den, decimal_pct, margin_over_novarax_pp, estimated_lean_terms)`.

### Cycle 2 — Formal Lean 4 Construction & Law-2b Inversion (if any proof/kernel bottleneck appears)
4. Select the **highest-scoring family** whose analytic moment bridge (`Delta(1)` and `Delta(J)` integrals + Gram matrix positivity / quadratic identity) compiles cleanly and fast in Lean 4 without exploding `nanoda_bin` or `leanchecker` time.
   - IMPORTANT: Prove a **general parametric marked-detector lemma** once (not bespoke copy-paste per detector!) so adding 2, 3, or more marked detectors costs only tiny rational-arithmetic certificate checks (`norm_num` / exact integer identity clearing denominators like `Arithmetic.lean`)!
   - If a larger family hits a kernel timeout or complexity wall, immediately apply Law-2b inversion: either factor the Gram proof via exact integer LDL^T / Bareiss / sum-of-squares certificate (`Q = L^T D L` in `Int`/`Rat`), or ship the strongest rank that passes BOTH kernels cleanly while documenting the next rank's exact rational ceiling.
   - NEVER use `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`. Standard axioms ONLY: `propext`, `Classical.choice`, `Quot.sound`.

### Cycle 3 — Full Dual-Kernel Verification, Submission Package & `math0` PR Prep
5. Run the EXACT pinned verification pipeline from `strike_b_zeta_delsarte/live/` (adapted into `door2_zeta_record/` without modifying `strike_b_zeta_delsarte/`):
   - `lake build` (`RC=0`, `0` warnings)
   - `leanchecker --fresh -v Solution.Candidate` (`RC=0`)
   - `leanexport` -> `nanoda_bin` (`0` errors, axioms subset of `{propext, Classical.choice, Quot.sound}`)
   - `leanchecker --from-export` (`RC=0`)
   - Check all target signatures match `riemannzeta.fun` `simple-or-double` track (`rhFoundationCommit 72fead102f663d5c7a407964a13dc0cf9d977207`), zero placeholders, zero host paths (`[REDACTED_SECRET:unix_home_path]`), upstream copyright/notices preserved.
6. Write `candidate.json` (clean direct prose per `apros` discipline: zero em-dashes, zero internal IDs like `Door 2`/`LV-21`/`SOP-*`, include `\n\n> Automated posting by agentic team with human oversight.` in `summary`, truthful `model` and `harness`).
7. Run `riemann submit Solution.lean --metadata candidate.json --dry-run` (NEVER leak session tokens; check if auth is active — if `riemann whoami` reports not logged in, DO NOT fake login or bypass auth; record exact dry-run output and leave the exact 1-line `riemann submit` command ready for Raz!).
8. Generate `SHA256SUMS` and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/door2_zeta_record/FINDINGS.md` (`<=30` lines):
   - Exact new record fraction `num/den` + decimal `%` + exact rational margin over NovaraX `5872578967643/6012138051253`
   - Detector family used + comparison table vs single-mark `mk1 1 3` & larger families
   - Full dual-kernel receipt (`lake build`, `leanchecker --fresh`, `nanoda_bin`, `leanchecker --from-export`, axiom list)
   - Exact `Solution.lean` & `candidate.json` paths + SHA-256 + `riemann submit` status (dry-run / auth-needed)
   - Verdict: `CLOSED_ARTIFACT` (ready to submit + ready for `Foundation-0/math0` PR).

## Hard Constraints
- **Zero GPU usage** (RTX 3080 is occupied by Door 1B; stay 100% CPU + Lean).
- **Respect `K-06` RAM ceiling:** Keep `lake build` / `leanchecker` serial (`-j2` max if needed, `< 4 GiB` RAM).
- **Zero host paths, zero secrets, zero internal IDs** in `Solution.lean` and `candidate.json`.
- **R4 parity:** Any Python script must pass `-I -B`, `-I -O -B`, `-I -B -W error` with `0` bare `assert`s.
