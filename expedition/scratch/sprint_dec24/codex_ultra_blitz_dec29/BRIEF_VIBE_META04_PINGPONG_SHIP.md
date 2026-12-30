# Vibe Flash Ping-Pong Critic + PR Shipper: META-04 Inference & Compute Grand Braid -> `Foundation-0/math0`

You are a `vibe mistral-5-0-flash` adversarial mathematical critic, ping-pong amplifier, and PR shipper.

## Source Directory
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta04_inference_compute_grand_braid/`

## Part 1 — Ping-Pong Adversarial Critique & Round-2 Amplifier
Read `META04_INFERENCE_COMPUTE_GRAND_BRAID_REPORT.md` thoroughly and write `PINGPONG_CRITIQUE_META04.md` inside the source directory (do NOT commit this critique file into the PR!):
1. **Stress-Test the `38.35×` Latency Claim & All 26 Braid Combinations:** Which exact workload/hardware/accuracy assumptions carry the `38.35×` factor? Which destructive-interference kills are fundamental mathematical obstructions vs mere implementation friction?
2. **Audit the New `4×4×4` Addition-Circuit Record (`317 -> 310` additions):** Confirm exact prior-art baseline (live `dronperminov/FastMatrixMultiplication` / Door 72) and identify whether the EXACT same CSE/basis-change mechanism can immediately push `4×4×4` below `310` or shave additions off `3×3×3`, `2×6×8` (`305`), or `3×8×8` (`486`)!
3. **Surgical Round-2 Ping-Pong Spec:** Write a sharp 12-line Round-2 prompt targeting the single highest-EV refinement uncovered by your critique (for a targeted follow-up Astra/Opus strike once authorized).

## Part 2 — Verified PR Ship to `Foundation-0/math0`
- Repo: `Foundation-0/math0`
- Branch: `feat/inference-compute-grand-braid` (off fresh `origin/main`)
- Study path: `studies/inference-compute-grand-braid/`
- Stage clone ONLY inside `$HOME/.cache/pr_stage/math0-meta04/` (NEVER `/tmp`!). Delete completely after verifying live PR!

### Strict Mandatory Verification Steps
1. Shallow-clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0-meta04/` and copy ONLY clean reproducible source, verifiers, data/witnesses, Lean files, and docs into `studies/inference-compute-grand-braid/` (exclude `.log`, `PINGPONG_CRITIQUE_META04.md`, `__pycache__`, `.pyc`, ELF binaries, `.lake`, `lake-manifest.json`).
2. Rename `META04_INFERENCE_COMPUTE_GRAND_BRAID_REPORT.md` to `REPORT.md` and write a crisp `README.md` in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Strip ALL internal IDs (`META-*`, `Door *`, `Wave *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), `/home/` or `/Users/` paths, model/CLI/vendor names, `@`-mentions, and em dashes (`—`, U+2014) across every committed file, PR title, and PR body!
3. **Lean 4.37.1 Verification (`InferenceGrandBraid.lean`):**
   - Place in `lean/` with standalone `lean-toolchain` (`leanprover/lean4:v4.37.1`) and `lakefile.toml`.
   - Run under Host Resource Guard:
     `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -c 'lake build && lake env leanchecker --fresh InferenceGrandBraid'`
   - Confirm 0 `sorry/admit/axiom/native_decide/unsafe`, single `import Init`. Delete `.lake/` and `lake-manifest.json` before committing!
4. **3x R4 Replay & `SHA256SUMS`:**
   - Run the study's exact verifier in ALL 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` and confirm byte-identical stdout, 0 bare `assert`s, and 100% mutation rejection!
   - Regenerate `SHA256SUMS` over all tracked files in the study directory (excluding `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` exits `0`.
5. **`apros` Gate (`--dupes --strict` 0 failures):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, PR title & PR body file — MUST be 0 failures!
6. **Commit, Push, Open PR, Re-verify Live PR, Clean Stage:**
   - Open PR via `gh pr create --repo Foundation-0/math0 ...`, re-fetch live PR title & body via `gh pr view`, re-run `verify_apros_gate.py --dupes --strict` (`0` failures), delete `$HOME/.cache/pr_stage/math0-meta04/`.
7. **Write Receipt:**
   - `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta04_inference_compute_grand_braid/MATH0_META04_PR_RECEIPT.md` (Live PR URL, Commit SHA, Lean/R4/SHA256SUMS/apros receipts, cleanup confirmation, and a concise pointer to `PINGPONG_CRITIQUE_META04.md`).
