# Ship Verified Fused Triton SL(2,C) Spinor-WY & Q4.11 Ewald Kernels PR to Moissanite-Labs/kernels

You are working CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)! Exclusive GPU Slot 1 is busy with another job. ZERO GPU calls, ZERO Lean builds, ZERO cloud spend.

## 1. Mandatory Pre-Read (Voice, Writing Gate, & Sources)
Read in full before writing ANY public prose or code:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE1C_RECEIPT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_STAGE1C_REPORT.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE1C_VERDICT.json`

## 2. Clone & Inspect Repo Conventions (SOP-9 / SOP-14)
1. Clone `Moissanite-Labs/kernels` into a clean temp dir `/tmp/kernels_cs0_pr` (`rm -rf /tmp/kernels_cs0_pr && gh repo clone Moissanite-Labs/kernels /tmp/kernels_cs0_pr`).
2. Inspect `main`, existing directory structure, open PRs (including PR #44 style/structure so we follow repo conventions cleanly and do NOT conflict with open PRs), and `.github/workflows/` (do NOT add duplicate `codeql.yml` if default code-scanning is configured).
3. Create a clean feature branch from `main`, e.g. `feat/crystalspinor-triton-sl2c-ewald-kernels`.

## 3. Package Clean, Self-Contained Verified Kernel Module
Create a clean directory matching `Moissanite-Labs/kernels` conventions (e.g. `crystalspinor_triton/` or `kernels/crystalspinor_triton/` — match existing top-level folders!). Include ONLY clean, public-safe, self-contained verified artifacts (`WEIGHTS=0`, ZERO checkpoints, ZERO internal IDs like `SOP-*`/`Track S*`/`EXP-*`/`CS-*`/`AUDIT-*`/`#8338`/`LPI-*`, ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, ZERO secrets):
1. `triton_crystalspinor_kernels.py` — the verified fused Triton `SL(2,C)` associative-scan Spinor-WY kernel (`pcs_wy_scan_triton`, `1e-30` FTZ-safe norm guard, exact custom reverse-mode autograd backward) + fused SRAM Ewald delta-bank kernel (`ewald_delta_triton`), plus the direct-endpoint `pow2` scaling fix (`0 / 444` poles & `0 / 50.3M` writes) and static `Q4.11` (`[-8, 8 - 2^-11]`, `0 / 258.2B` OOR) helpers!
   - Check and scrub any `/home/` paths, internal IDs, or bare `assert`s before committing!
   - Also check `STAGE1C_ROW_POW2.patch` — if the clean direct-endpoint `pow2` fix belongs in a clean companion helper (or applied cleanly as an opt-in helper while clearly documenting the pre- vs post-patch Stage-1C numbers honestly!), include it cleanly and verify `3x -I`!
2. `crystalspinor_model_v1c.py` and `run_stage1c_rtx3080.py` (or clean reproducible benchmark module scrubbed of any `/home/` paths & internal jargon) so anyone with an RTX 3080 / CUDA GPU can reproduce the exact `211.2K tok/s` (`79.69x`), `86/86` & `24/24` parity (`<=2.80e-6`), `0` NaNs, `0/301B` linear & `0/258.2B` `Q4.11` OOR, and NVML measurements.
3. `test_crystalspinor_cpu.py` — clean standalone CPU-only verification suite combining:
   - The `86` CPU parity & numerical checks (`test_stage1c_kernels.py` CPU subset + `test_stage1c_endpoints.py` direct-endpoint pole verification), AND
   - The independent exact-rational (`fractions.Fraction`) mathematical oracle from `verify_sop27_stage1c.py` (`6/6` exact-Q theorems: Spinor-WY meridian/azimuthal orthogonality `v_mer . v_az = 0`, FP32 reciprocal pole proof `32769/32768`, Hopf-invariant `R = 1 - 2^-14` / `Q2.14` zero-OOR theorem, distractor erasure `(127/128)^960 < 1/1800` vs `(2047/2048)^960 > 62%`, discrete `n=32` quantum, `SO(3)^M` exact isometry + `6/6` mutant kills, `0` floats, `0` bare `assert`s!).
4. `BENCHMARK_RESULTS.json` — clean sanitized summary of the verified RTX 3080 measurements (exact numbers verbatim from `STAGE1C_VERDICT.json`, zero `/home/` paths, zero internal IDs).
5. `README.md` — written strictly following `apros` (`SKILL.md` + `source-examples.md`: Raz's voice, British spelling, causal density, zero stock intros, zero em dashes, zero internal IDs, zero model/CLI names, closing footnote `> Automated posting by agentic team with human oversight.`):
   - Lead with the verified kernel breakthrough (`211,248.88 tok/s` = `79.69x` over naive cuBLAS `bmm` Blelloch scan, `+19.7%` faster and `17.2%` greener than matched RoPE SDPA on RTX 3080 Laptop, `<=2.80e-6` fwd/bwd parity across `86+24` tests, `0` NaN/Inf across 6,750 updates via `1e-30` FTZ guard, `0 / 301B` linear and `0 / 258.2B` static `Q4.11` Ewald saturations, `1,269 MiB` peak VRAM, `0 B` teardown).
   - Report the **honest falsification** of the full architecture benchmark (`Stage-1C` overall falsified on short-context ID gap, zero T2 prefix memory due to label starvation & `(127/128)^960` distractor erasure, `+1.0` pole OOR on sphere/PCS stores, `L4` calibration coupling, and isometric loop exit control) — making clear this PR ships ONLY the verified kernels, quantization bounds, exact-rational oracles, and honest benchmark harness, while the full architectural Stage-2 revision remains held back pending those fixes!
6. `SHA256SUMS` covering every committed file in the new directory (`sha256sum -c SHA256SUMS` verified!).

## 4. Mandatory Verification Gates Before Push
1. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_crystalspinor_cpu.py` with `CUDA_VISIBLE_DEVICES=""` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` — confirm byte-exact pass, `0` warnings, `0` errors, `0` `__pycache__` committed!
2. Run `rg` sanity scan across the entire new directory for `/home/`, `shahid`, `SOP-`, `EXP-`, `Track S`, `LPI-`, `AUDIT-`, `#833`, `codex`, `claude`, `gemini`, `astra`, `neon`, `gpt-`, `opus`, `—` (em dash) -> MUST return `0` matches!
3. Run `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <README.md>` AND on `/tmp/cs0_kernels_pr_body.md` -> MUST exit `0` (`0` errors, `0` warnings)!
4. Verify `sha256sum -c SHA256SUMS` inside the directory passes 100%.

## 5. Push, Open PR, & Re-Verify Live PR Body
1. Commit cleanly, push branch to `origin`, open PR via `gh pr create --repo Moissanite-Labs/kernels ... --body-file /tmp/cs0_kernels_pr_body.md`.
2. Fetch the live PR body (`gh pr view <num> --repo Moissanite-Labs/kernels --json body -q .body > /tmp/cs0_live_pr_body.md`) and re-run `verify_apros_gate.py --dupes /tmp/cs0_live_pr_body.md` -> confirm `exit 0`!
3. Clean up `/tmp/kernels_cs0_pr`, `/tmp/cs0_kernels_pr_body.md`, `/tmp/cs0_live_pr_body.md`.
4. Write a concise `<=25L` receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_KERNELS_PR_RECEIPT.md`
   with: live PR URL, branch, commit SHA, committed file list & `SHA256SUMS` count, `3x -I` test counts, exact `apros` gate results (README + pre/post live PR body), and clean-hygiene scan proof.
