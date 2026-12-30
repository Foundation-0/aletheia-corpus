# Mission: Ship Verified Custom-LUT Fused-Decode Fix (`207/64 -> 0`) & Honest Frozen-LFM3 / Paired-Birth Study to `Moissanite-Labs/kernels` and `Moissanite-Labs/holosphere`

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds. Stage all repo clones strictly under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`), and delete staging directories after fresh-clone verification.

## Source Deliverables (Read Directly)
Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra06_braid23_lfm3_gpu/`
- `ASTRA06_BRAID23_LFM3_GPU_REPORT.md`
- `README.md`, `verify_astra06_braid23.py`, `PREREGISTRATION.json`, `LINEAGE_RECEIPT.json`, `SHA256SUMS`
- `kernel/runtime.py.patch`, `kernel/lut4.py.patch`, `kernel/test_relabel.py`, `kernel/PATCH_CHECK.txt`
- `plans/`, `receipts/`, `r4/`
- Check file sizes first (`du -sh *`); NEVER commit model weights, `.safetensors`, `.bin`, `.pt`, or giant binary archives (`WEIGHTS=0` strictly!). Commit only source code, patches, tests, JSON receipts/plans, exact verifier, `R4.txt`, `SHA256SUMS`, and `README.md`.

## Mandatory External Writing Gate (`apros`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
- Every published `README.md`, staged PR body, and re-fetched live PR body MUST pass:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` failures and `0` warnings!
- **STRICTLY FORBIDDEN** in any public file, commit message, branch name, or PR body:
  - Internal IDs (`ASTRA-6`, `ASTRA-*`, `OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`, `Braid 2`, `Braid 3`, `Door *`, `Savant`)
  - Em dashes (`—` or `–` as prose dashes), `@`-mentions, `/home/<user>` paths, model/vendor/CLI names
  - Overclaiming beyond Law-4 evidence! Be brutally honest about ALL three verdicts:
    1. **LUT buffer routing fix: PASS** (`207/64 -> 0` relabel error, `108/108` bitwise relabel fixtures / `1,728` outputs, `100.217%` median cached throughput retention; disclose honestly that dense CPU-vs-fused arithmetic still differs on `8/64` supplemental outputs outside the basis fixtures).
    2. **Frozen LFM3 local covariance / observer comparison: PARTIAL** (scale-only `M2` reduces pooled forward KL by `15.39%` from `0.173483634` to `0.146780126` nats/target, winning `23/24` windows vs `0/24` for the reflected null across WikiText-2, MBPP Python, and Ibn al-Baytar Arabic pharmacology text; disclose honestly that the contractive quaternion observer `U7` lost to blind-pair and `M2` on aggregate KL, and that merging on the shared model-side tokenizer reduces lineage count from 3 to 1).
    3. **Paired zero-shock capacity birth: PARTIAL** (zero birth shock in `9/9` runs, first-step descent bounds pass, paired joint held-out loss `1.3005937` beats cosine-reset `1.3248602` and unpaired `1.3267606`; disclose honestly that `95.91%` graph accuracy fell short of the exact promotion gate).
- End every PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`

## Step 1 — Ship PR 1 to `Moissanite-Labs/kernels` (Buffer-Aware Custom-LUT4 Fused-Decode Fix & Bitwise Relabel Suite)
1. Clone `https://github.com/Moissanite-Labs/kernels.git` into `$HOME/.cache/pr_stage/kernels_lut4_relabel_fix/`.
2. Inspect existing branches, open PRs (`gh pr list -R Moissanite-Labs/kernels`), and layout (`studies/` or existing LUT4 runtime path; note `PR #82` if open/merged).
3. Create branch `fix/lut4-custom-buffer-routing` off `main`.
4. Add a clean self-contained study directory `studies/lut4-custom-buffer-relabel-fix/` containing:
   - `README.md` (written in clean `apros 0/0` prose, zero internal IDs, honest scope boundary)
   - `runtime.py.patch`, `lut4.py.patch`, `test_relabel.py`, `PATCH_CHECK.txt`
   - Standalone CPU-runnable exact verifier (`verify_lut4_relabel_study.py` or copied `verify_astra06_braid23.py` renamed cleanly without `astra06` in filename or text! Check every filename and string for zero internal IDs!), `PREREGISTRATION.json`, `receipts/` (LUT/kernel receipts only, zero weights!), `R4.txt`, and `SHA256SUMS`.
   - Also check if the live `kernels` repo directly contains the patched `runtime.py` on `main`; if yes, apply `runtime.py.patch` cleanly directly to that file as well; if `runtime.py` only lives on an open PR (`#82`), include the clean patch + verification test in `studies/lut4-custom-buffer-relabel-fix/` and cross-reference PR `#82` explicitly!
5. Run `3x R4` exact parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, 0-byte stderr, byte-identical stdout) on the verifier, save `R4.txt`, generate `SHA256SUMS`, verify `sha256sum -c SHA256SUMS`.
6. Check `apros --dupes --strict 0/0` on `README.md` and staged PR body.
7. Push branch (standalone `git push` command) and open PR on `Moissanite-Labs/kernels` (standalone `gh pr create` command).
8. Fresh-clone verification: clone the pushed branch into a fresh directory under `$HOME/.cache/pr_stage/kernels_verify/`, re-run `sha256sum -c SHA256SUMS` + `3x R4` verifier, fetch live PR body via `gh pr view` and verify `apros --dupes --strict 0/0`, then delete both staging clones!

## Step 2 — Ship PR 2 to `Moissanite-Labs/holosphere` (Honest Frozen-LFM3 Local Covariance & Paired Zero-Shock Birth Study)
1. Clone `https://github.com/Moissanite-Labs/holosphere.git` into `$HOME/.cache/pr_stage/holosphere_cov_birth_study/`.
2. Check open PRs (`gh pr list -R Moissanite-Labs/holosphere`) and study layout (`studies/`).
3. Create branch `feat/lfm3-local-covariance-and-paired-birth` off `main`.
4. Add `studies/lfm3-local-covariance-and-paired-birth/` containing:
   - `README.md` (`apros 0/0`, zero internal IDs, full NVML power/energy tables `W`, `J/tok`, `tok/J`, `Wh` + hardware disclaimer + honest `PARTIAL` disclosures for both parts!)
   - Cleanly named exact verifier (`verify_covariance_and_birth.py`, zero `astra06` / `braid` / internal IDs in code or output!), `PREREGISTRATION.json`, `LINEAGE_RECEIPT.json`, `plans/`, `receipts/`, `R4.txt`, `SHA256SUMS` (`WEIGHTS=0`).
5. Run `3x R4` exact parity (`-I -B`, `-I -O -B`, `-I -B -W error`, 0-byte stderr, byte-identical), verify `sha256sum -c SHA256SUMS`, verify `apros 0/0` on `README.md` and staged PR body.
6. Push branch (standalone `git push`) and open PR on `Moissanite-Labs/holosphere` (standalone `gh pr create`, cross-referencing the `Moissanite-Labs/kernels` LUT4 PR URL!).
7. Fresh-clone verify (`sha256sum -c`, `3x R4`, live `gh pr view` body `apros 0/0`), then delete staging clones!

## Step 3 — Receipt
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra06_braid23_lfm3_gpu/ASTRA06_PR_SHIP_RECEIPT.md` (`<= 35` lines) recording both PR URLs, commit SHAs, file counts, `3x R4` stdout SHA-256s, `SHA256SUMS` checks, and `apros 0/0` results on README + staged PR + live PR bodies.
