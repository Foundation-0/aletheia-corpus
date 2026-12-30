# Verify, Finish K-10 (If Clean) & Ship `CoreCertKernelV2` (345+ Pure-Init Lean 4.37.1 Theorems) to `Foundation-0/math0`

## Existing Verified Work on Disk
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1`
- Read `OPUS_STRIKE05_REPORT.md` first!
- Three pure-`Init` Lean 4.37.1 modules ALREADY compile with zero errors under warnings-as-errors (imports ONLY `Init`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`):
  - `CoreCertKernelV2/K9.lean` (42 theorems: integer certificate family, `dichotomy`, `hookLaw`, `lockArithmetic`, `[[4,2,2]]` schedules)
  - `CoreCertKernelV2/K11a.lean` (50 theorems: norm-one classification for $\mathbb{F}_q$ + $\mathbb{F}_4$ Hermitian bounds $N \le 3M/4$, $5M/8$, $(1/2 + 2^{-m-1})M$)
  - `CoreCertKernelV2/GapRows.lean` (253 theorems: gap-row verifier `famG_pos` for $q \ge 2, y \ge 1$)
- Also `scratch/K10.lean` (Landau draft) is on disk.

## Mission
1. **Inspect `OPUS_STRIKE05_REPORT.md` & `scratch/K10.lean`:**
   - Spend at most 5 minutes checking if `scratch/K10.lean` has a clean, quick fix to compile pure-`Init` without `sorry`/`native_decide`. If YES, integrate it; if NO (needs deeper proof work), leave `K10` cleanly out of the shipped package and state honestly in `README.md` that this PR delivers the `345`-theorem Tier-1 core (`K9 + K11a + GapRows`) while Landau `K-10` remains open follow-up!
2. **Build & Fresh-Check (`--pool lean`):**
   - Acquire `$HOME/.cache/aletheia-pools/lean.lock` via `flock` (check `heavy_model_loader.lock` idle first).
   - Run `lake build` (RC=0) AND `$HOME/.local/bin/leanchecker --fresh CoreCertKernelV2` (and each submodule `CoreCertKernelV2.K9`, `CoreCertKernelV2.K11a`, `CoreCertKernelV2.GapRows`, plus `K10` if included) with RC=0!
   - Confirm 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, imports ONLY `Init`, zero custom axioms.
3. **Stage, `apros`-Gate & Open PR on `Foundation-0/math0`:**
   - Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0_corecert_v2` (NEVER `/tmp`), create branch `feat/corecert-kernel-v2-tier1`, place clean study under `studies/corecert-kernel-v2-tier1/` (ZERO `.lake/`, `lake-manifest.json`, `*.olean`, `__pycache__`, `*.log`, or `scratch/` drafts).
   - Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` RC=0).
   - Write `README.md` and PR body passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (`0/0`), zero em dashes, zero `@`-mentions, zero internal IDs/host paths/model names, ending PR body with plain automated-workflow disclosure.
   - Re-verify `lake build && leanchecker --fresh` in a fresh verify clone of the pushed commit, open PR via `gh pr create`, delete `$HOME/.cache/pr_stage/math0_corecert_v2`, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1/MATH0_OPUS_S05_PR_RECEIPT.md`.
