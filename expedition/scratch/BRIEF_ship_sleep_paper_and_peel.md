# Brief: Prepare `Moissanite-Labs/quant` `sleep_paper/` Branch + SOP-27 Why-Peel Closure (`LPI-347`)

CPU-only. ZERO GPU usage. ZERO `git push`. ZERO `gh pr create`. ZERO `riemannzeta` submission mutations.

## Part 1: Clean `sleep_paper/` Worktree Branch for `Moissanite-Labs/quant`
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` refs (`git fetch origin` only if needed — read-only, do not mutate the main checkout on `feat/sq4-e8y-fused-linear`).
2. Create an isolated git worktree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/quant_sleep_paper_wt` on a fresh branch `feat/sleep-paper-exact-operator-braid` branched directly from `origin/main`.
3. Cherry-pick ONLY the 3 unshipped commits from `feat/exact-operator-braid-weave`:
   - `75a949ebbd94f8f63eb52f8e5551fbc115efcd2e`
   - `bd9028c44201167144266359ae652beaf49eccd5`
   - `da591ea51b9a704089ab5f5ecc2cf83cf537fa64`
   Verify `git diff --stat origin/main..HEAD` touches ONLY the 9 `sleep_paper/` files (`EVIDENCE_LEDGER.md`, `PAPER_DRAFT.md`, `PAPER_DRAFT.pdf`, `PAPER_DRAFT.tex`, `README.md`, `REFERENCES.bib`, `SHA256SUMS`, `build.py`, `.gitattributes`). Do NOT rebuild `PAPER_DRAFT.pdf`.
4. Verify:
   - `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/quant_sleep_paper_wt/sleep_paper && sha256sum -c SHA256SUMS)` -> `8/8 OK`.
   - Hygiene audit across all 8 text files in `sleep_paper/` (and extracted text of `PAPER_DRAFT.pdf` via `pdftotext` if available): check for `[REDACTED_SECRET:unix_home_path]` or any `/home/<user>` path, secrets/API keys, internal IDs (`LPI-`, `EXP-Q`, `Track S`, `SOP-`, `CS-`, `KG-`, `AUDIT-`), or vendor/model/CLI names (`gemini`, `claude`, `opus`, `codex`, `astra`, `qwen`, `deepseek`, `hy4`, `commandcode`, `opencode`, `hermes`). Report exact findings; if any leak exists, report exact file:line and do NOT silently alter `SHA256SUMS`-pinned files without flagging it clearly in the receipt!
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
6. Draft `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/past_value_closure/QUANT_SLEEP_PAPER_PR_BODY.md` following `apros` (Raz's voice, British spelling, zero em dashes, zero internal IDs, zero model/CLI names, zero `/home/` paths, citing `#181` for the 13 already-merged V3.3 study files, explicitly declaring `PAPER_DRAFT.pdf` binary diff intentional, stating exact `sha256sum -c` & 3-mode `check.sh` verification results, keeping Law-4 finite-verification honesty, and ending with `> Automated posting by agentic team with human oversight.`).
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/past_value_closure/QUANT_SLEEP_PAPER_PR_BODY.md` and fix until `exit 0`.

## Part 2: SOP-25 x SOP-27 Why-Peel + T1-T4 False-Bedrock Sieve (`sprint_dec24_past_value_closure__surprise`)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/past_value_closure/PAST_VALUE_CLOSURE_REPORT.md` and our local `riemannzeta` simple-or-double proof (`SUMMARY_TRACK1_SUBMIT.md` / Lean source) + `sleep_paper/EVIDENCE_LEDGER.md` (§3 replay risk / sign moment) + Stage 2B `E1` (`scratch/sprint_dec24/retro_peer1224/STAGE2B_ASTRA_RECEIPT.md`).
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/past_value_closure/SOP27_WHY_PEEL_PAST_VALUE_CLOSURE.md` applying recursive "Why?" peeling and the mandatory four-test false-bedrock sieve (`T1` prototype/capacity/bug split, `T2` basis/metric/representation swap, `T3` dual/quotient/inversion flip, `T4` explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT` open boundary) to:
   - **Surprise A:** Why `novarax-z4265-simple-or-double-v2` (`5872578967643/6012138051253 = 97.678711...%`) surpassed our kernel-verified `ahrazzle-simple-or-double-four-powers` (`1821503/1864813 = 97.677515...%`) by `+0.001196%` (`~1.196e-5`), and whether the exact-operator gap is T1 truncation/parameter precision vs T2 mollifier/moment basis (`4th-power` vs higher-order/pair-correlation kernel) vs T3 dual quotient LP tightening — with exact rational arithmetic verified by Python `fractions.Fraction`.
   - **Surprise B:** Why `sleep_paper/` (`da591ea`) stranded unshipped after `#181`, and the exact bare-operator convergence between `sleep_paper` §3 replay risk/sign moment and Stage 2B `E1` transported-covariance ridge law $R(a)=\frac{Aa^2+B}{(1+a)^2}$, $a_*=B/A$ (`5/7` vs `5/3` replay-pole flip).
3. Mark the cluster peeled via:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled sprint_dec24_past_value_closure__surprise`
4. Re-run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` and confirm `HEALTHY (alerts=0, warns=0)`.

## Deliverable
Write concise receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/past_value_closure/SLEEP_PAPER_AND_PEEL_RECEIPT.md` with exact branch name, worktree path, commit SHAs, hygiene audit result (PASS/FAIL + any hits), `verify_apros_gate.py` exit code, exact rational gap for `riemannzeta.fun`, T1-T4 verdict, and `epistemic_health_check.py` output.
