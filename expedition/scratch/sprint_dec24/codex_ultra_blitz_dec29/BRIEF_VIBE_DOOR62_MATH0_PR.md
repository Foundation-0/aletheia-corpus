# Task: Compile Lean 4 `ObserverFlockOperators.lean` (`--pool lean`), Verify R4 Parity, Scrub, and Ship Observer-in-Medium Deconvolution & Flock Consensus Study to `Foundation-0/math0`

You are a meticulous Lean 4 + Python release engineer shipping an exact operator & preregistered empirical falsification study to `Foundation-0/math0`. Do NOT use GPU (`CUDA_VISIBLE_DEVICES=""`). Stage ONLY inside `$HOME/.cache/pr_stage/math0_observer_flock` (NEVER `/tmp`). Delete the staging directory after the PR is opened.

## 1. Source Artifacts
Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door62_observer_flock_deconv`

Key verified results to preserve faithfully (zero spin, exact preregistered verdicts: 1/4 gates passed):
- **Wiener–Schur risk ratio & INT8/INT4 signal-recovery audit (`THEOREM_A.md`):** Phase-constrained observer recovered `+5.40 dB` over raw `INT8` (`6/6` INT8 cells passed; `0/6` INT4 cells failed phase preservation); unconstrained blind complex linear adapter beat the constrained observer across all `60` paired trials.
- **Exact discrete inertial-flock acceleration crossover (`THEOREM_B.md`):** Proved exact crossover $\lambda_2 / \lambda_{\max} < 3 - 2\sqrt{2}$ with explicit counterexamples to a universal size-only crossover and exact INT8 lattice obstruction ($r = 254 \bmod N$). On `N = 4,096` periodic grids, critical damping cut settling from `238 -> 80` rounds and median latency from `6.47 ms -> 2.83 ms` (`2.35x-2.46x` FLOP reduction), while on expanders diffusion won at every tested size.
- **Exact operator audit of `arXiv:2411.14449v2` (`THEOREM_C.md`):** Identified citation mismatch (model backdoors) with an explicit two-coupling witness.
- **Pure-`Init` Lean 4.37.1 module (`ObserverFlockOperators.lean`, `24` theorems).**

## 2. Pre-Flight & Lean 4 Compilation (`--pool lean`, K-06 Zero GPU Overlap!)
1. Run `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` and verify `heavy=0/1` before any Lean build.
2. Clone `Foundation-0/math0` cleanly to `$HOME/.cache/pr_stage/math0_observer_flock`. Create branch `feat/observer-deconvolution-flock-consensus`.
3. Inspect recent PRs (`gh pr list -R Foundation-0/math0 --limit 6`) to match directory layout (e.g., `studies/observer-deconvolution-flock-consensus/`).
4. Copy clean files (`DOOR62_OBSERVER_FLOCK_REPORT.md` -> `REPORT.md` + concise `README.md`, `verify_door62_exact.py` -> `verify_observer_flock_exact.py`, `THEOREM_A.md`, `THEOREM_B.md`, `THEOREM_C.md`, `ObserverFlockOperators.lean`, `PREREGISTRATION.json`, `PREREGISTRATION.json.sha256`, `exact_witness.json`, `audit_graph.py`, `audit_stream.py`, `benchmark_graph.py`, `benchmark_stream.py`, `extract_spectra.py`, `summarize.py`, `check_parity.sh`, `evidence/`, `R4.txt`, `requirements.txt`, `STAGING.md`). EXCLUDE `astra_ultra_door62.log`, `Door62.zip`, `explore.html`, `explore.template.html` (or keep only if clean and `<15MB`), `spectra.npy` if huge or rebuildable — check `STAGING.md` and keep all files `<15 MB` with zero binary artifacts/logs/`__pycache__`.
5. Set up a minimal standalone `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.37.1`) in a temporary build dir (or inside the study dir, deleting `.lake/` before commit!), and compile `ObserverFlockOperators.lean` guarded by:
   `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- lake build`
   followed by guarded `lake env leanchecker --fresh ObserverFlockOperators`!
   - Verify `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `unsafe`, `0` `native_decide`, `0` `partial`, `0` warnings! If a minor Lean 4.37.1 syntax/type tweak is needed, fix cleanly WITHOUT weakening any theorem statement and log exact diff in receipt.
   - Update `uncompiled_source` -> `compiled and kernel-verified (Lean v4.37.1, leanchecker --fresh exit 0)` in `REPORT.md` and `STAGING.md`! Delete `.lake/` and `lake-manifest.json` before commit.

## 3. Scrub, R4 3-Flag Parity, `SHA256SUMS`, & `apros` Gate
1. Scrub EVERY occurrence of:
   - Internal IDs (`Door 62`, `door62`, `Door62`, `KG-1..KG-4` -> `Gate 1..Gate 4` or plain descriptive names where needed, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, and relative `../../weft_paired_rope_pr/...` or `../door40_...` local scratch links — replace local scratch relative links with plain repo/component descriptions!).
   - Local host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `expedition/scratch`).
   - Model/vendor/CLI names (`codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`).
   - Em dashes and `@`-mentions.
2. Run `verify_observer_flock_exact.py` under ALL THREE R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`), confirming exit `0`, `0` bare `assert`s, byte-identical stdout! Refresh `R4.txt` and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `THEOREM_A.md`, `THEOREM_B.md`, `THEOREM_C.md`, PR title, and PR body until `0` failures!
4. Run final `git grep -iE 'door.?62|door.?40|LPI-|SOP-|CS-[0-9]|Track S|KG-[0-9]|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus'` -> MUST be `0` hits!

## 4. Push, Open PR, Cleanup, Receipt
1. Commit cleanly, push branch, open PR on `Foundation-0/math0` via `gh pr create`, verify live title/body via `gh pr view`.
2. Delete `$HOME/.cache/pr_stage/math0_observer_flock` completely (`rm -rf`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door62_observer_flock_deconv/MATH0_DOOR62_PR_RECEIPT.md` with live PR URL, commit SHA, Lean `lake build` & `leanchecker --fresh` receipts, R4 3-flag parity, `sha256sum -c` result, `apros --dupes --strict` result, scrub grep `0`, and cleanup confirmation.
