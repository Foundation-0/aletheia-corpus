# Package & Ship `CrystalSpinor-1` (`L6` Parallel Split-Channel) N1 Experimental PR to `Moissanite-Labs/weft`

You are a CPU-only packaging & verification engineer (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean, ZERO `rm -rf`, ZERO non-git `git status`, ZERO touching `chabi/`).

## Mission
Open a clean, self-contained, honest **`N1` Experimental** Pull Request to `Moissanite-Labs/weft` (branch `feat/crystalspinor-l6-split-n1`, subfolder `crystalspinor_l6_split/`) containing the verified `CrystalSpinor-1` (`L6` Parallel Split-Channel: `gamma=0` Hyperbolic Ewald || `gamma!=0` Chiral Precession) model, its exact-Q + live-CPU-autograd zero-leakage causality verifier, its RTX 3080 benchmark runner & sanitized verdict, an `apros`-gated `README.md`, and `SHA256SUMS`.

## Primary Sources (`T^0`) to Inspect First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (MANDATORY before drafting any prose!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_L6_SPLIT_RECEIPT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/L6_SPLIT_VERDICT.json`
6. Source Python files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`:
   - `crystalspinor_l6_split.py`
   - `triton_crystalspinor_kernels.py`
   - `verify_sop27_l6_split.py`
   - `run_l6_split_rtx3080.py`
   - (Check all local imports inside those files! If `crystalspinor_l6_split.py`, `run_l6_split_rtx3080.py`, or `verify_sop27_l6_split.py` imports any sibling helper module from `crystalspinor_v0/`, include the minimal required clean Python module(s) or make paths self-contained relative to `Path(__file__).resolve().parent` so the subfolder runs standalone with ZERO `/home/<user>` paths!)

## Strict Requirements
1. **Fresh Clone & Collision Check:**
   - Check open PRs in `Moissanite-Labs/weft` (`gh pr list -R Moissanite-Labs/weft --state open --limit 10`) to ensure `feat/crystalspinor-l6-split-n1` and `crystalspinor_l6_split/` do not collide.
   - Clone `Moissanite-Labs/weft` to a fresh directory `/tmp/weft_cs1_l6_pr_work` (if it exists, use a timestamp suffix — do NOT use `rm -rf`).
   - Create branch `feat/crystalspinor-l6-split-n1` from default branch (`main`).
2. **Self-Contained Package (`crystalspinor_l6_split/`, `WEIGHTS=0`, ZERO `/home/<user>` paths):**
   - Copy & sanitize `crystalspinor_l6_split.py`, `triton_crystalspinor_kernels.py`, `verify_sop27_l6_split.py`, `run_l6_split_rtx3080.py` (plus any minimal required local sibling imports), and `L6_SPLIT_VERDICT.json` (strip any `/home/<user>` absolute paths or internal IDs while preserving every numeric measurement verbatim).
   - Ensure `verify_sop27_l6_split.py` resolves `L6_SPLIT_VERDICT.json` and `crystalspinor_l6_split.py` via `Path(__file__).resolve().parent` (no hardcoded host paths!) and has ZERO bare `assert`s.
   - Verify with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`) that `verify_sop27_l6_split.py` passes **3x `-I` byte-identical** (and `-I -O -B` and `-I -B -W error`) inside `/tmp/weft_cs1_l6_pr_work/crystalspinor_l6_split/`, confirming `max_future_grad == 0.0`, `future_flip == 0.0`, `6/6` exact-Q checks, and `6/6` mutants killed!
   - Confirm ZERO `.pt`/`.safetensors`/`.bin`/`.gguf` weights, ZERO `__pycache__`, ZERO `/home/` strings (`rg -n '/home/' crystalspinor_l6_split/` must return 0 matches), ZERO secrets, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `LPI-*`, `#45xx`), ZERO model/CLI/vendor names.
3. **Mandatory Honest `N1` Experimental Prose & `apros` Gate (`README.md` + PR Body):**
   - Write `crystalspinor_l6_split/README.md` and the PR body strictly following `apros` (`SKILL.md` + `source-examples.md`: Raz's direct, causally dense, honest voice; British/natural prose; NO em dashes; NO stock intros; NO internal IDs or model/CLI names; end with `> Automated posting by agentic team with human oversight.`).
   - Explicitly frame this as an **`N1` experimental architectural result** (holding any broader `N2` claim) and transparently disclose EVERY audit finding from `SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md`:
     - **Verified Measurements (RTX 3080 Laptop, 3 seeds `{101, 202, 303}`, `813,700` params vs `815,800` RoPE, `1,200` updates):**
       - `1024 bpb`: `2.9240` (`Delta1024 = +0.00210`) vs RoPE `3.8416` (`-0.9176 bpb`).
       - `4x` OOD T2 associative recall gap (`R1 - Perm`): `+62.891 pp` (`69.27%` vs `6.38%`; seeds `101/202/303` = `+96.09 / +91.02 / +1.56 pp`) vs RoPE `+4.948 pp` (`+57.943 pp`, `12.7x` RoPE) and single-stream `L4` `+14.974 pp`.
       - `T3` hierarchical OOD: `93.49%` (seed `303`: `99.22%`) vs RoPE `35.29%` (`+58.203 pp`) and single-stream `L2` `72.79%`.
       - Exact zero-leakage causality: live CPU autograd Jacobian `max_future_grad == 0.00e+00` across all positions and `K=4` loops, `future_flip == 0.00e+00`, Channel A bit-exact under Channel B precession shift.
       - Numerical stability & hardware telemetry: `0 / 547.3B` OOR (`0 / 5.55T` cumulative across the quantization series), `0` NaN, `W8A8` `+0.00010 bpb`, contracting attractor `lambda = -0.7937` (A `-0.8608`, B `-0.9385`), `143,625 tok/s`, `1,679 MiB` peak NVML, `75.87 W` avg NVML, `7.682 Wh` total run (board-level NVML measurement), `0 B` / `0 MiB` teardown.
       - Link companion Triton kernels PR `https://github.com/Moissanite-Labs/kernels/pull/45` cleanly.
     - **Explicit Caveats & Open Ablations (MUST be front-and-center):**
       1. **Seed-303 bimodal truncated grokking:** seed `303` hit `99.22%` on T3 but only `+1.56 pp` on T2 (`lambda_A(T2) = -1.7025`, `4.36x` seed `101`, dropping monotonically to `2.757 < ln 16 = 2.773` right as cosine LR hit `0` at step `400`, while seed `202` itself grokked at steps `300-400`).
       2. **Three architectural differences vs the earlier `L4`/`L2` single-stream baselines:** `264` FFN spins per half (`33/8 = 4.125x` mixer ratio vs `L2`), per-block `SO(3)^32` `clock_exit` (`8x` vs `1x`), and learnable `ewald_qv_conv` — so the super-additive jump combines verified `A (+) B` gradient de-confliction (opposite `lambda_A > lambda_B` on T2 and `lambda_B > lambda_A` on T3 across 3/3 seeds) with those three upgrades.
       3. **`T=256` ID trade-off:** `2.9219 bpb` trails RoPE (`2.9009`, `+0.021 bpb`) and `L4` (`2.7634`) due to splitting into two `96`-dim halves with two Ewald heads each, trading `+0.021 bpb` at `T=256` for `-0.9176 bpb` at `T=1024`.
       4. **Next ablations required before broader claims:** longer `1,800`-update / `10%`-min-LR run across 3/3 seeds and a matched-FFN `L4`/`L2` control to isolate pure split-channel share.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes crystalspinor_l6_split/README.md` (`exit 0`, `0` err / `0` warn) and on the PR body file pre-post!
4. **Seal `SHA256SUMS`, Push, Open PR, & Post-Verify:**
   - Generate `crystalspinor_l6_split/SHA256SUMS` covering every non-SHA256SUMS file in `crystalspinor_l6_split/` and verify `sha256sum -c SHA256SUMS` 100% OK with 0 unlisted files.
   - Commit cleanly, push `feat/crystalspinor-l6-split-n1` to `origin`, and open PR via `gh pr create -R Moissanite-Labs/weft ...`.
   - Fetch the LIVE PR body via `gh pr view <num> -R Moissanite-Labs/weft --json body --jq .body > /tmp/weft_pr_live_body.md` and run `verify_apros_gate.py --dupes /tmp/weft_pr_live_body.md` (`exit 0`, `0` err / `0` warn)!
5. **Write Receipt:**
   - Write concise (`<=35L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_WEFT_PR_RECEIPT.md` with: live PR URL, commit SHA, branch name, file list + `SHA256SUMS` pass count, `3x -I` stdout SHA-256 + `max_future_grad == 0.0`, `apros --dupes` exit 0 pre & post on README & live PR body, and confirmation `WEIGHTS=0`, `PYCACHE=0`, `HOME_LEAKS=0`.
