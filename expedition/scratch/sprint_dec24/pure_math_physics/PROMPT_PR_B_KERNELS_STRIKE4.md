You are a PR Packaging & Publication Worker (`rote_packaging` — Aletheia SOP-11b/14/24).
Task: Open a clean, folder-first public PR on `Moissanite-Labs/kernels` shipping the verified Ampere+ (`SM_86`) RNS/CRT INT8 Tensor-Core GEMM, Priest/Rump Two-Pass DD GEMM, Multifrontal Tree-Schur-Inertia Eliminator, and Certified Sylvester Cell Pruner kernels (with real RTX 3080 benchmark receipts, dual R4 exact verifiers, 153-file `nsorbit` CUDA tomography, AND raw T0 Zimmermann/Ozaki `glibc244.pdf` binary64 CUDA 13.3.1 / glibc 2.44 safe-vs-banned transcendental ULP gate summary!).

Source artifacts (DO NOT modify these originals):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike4_nsorbit_gpu_devin/
    - nsorbit_certified_kernels_sm8x.py
    - verify_nsorbit_kernels.py
    - verify_nsorbit_kernels_independent.py
    - NSORBIT_CUDA_ENGINE_TOMOGRAPHY.md
    - RTX3080_SM86_BENCHMARK_RECEIPT.json
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/
    - LPI477_HF_CERT_AND_GLIBC244_RECEIPT.md (ONLY Section 2 & 4.1 raw T0 binary64 ULP safe/banned table for CUDA 13.3.1, glibc 2.44, LLVM 22.1.8 — credit Gladman, Innocente, Mather, Ozaki, Zimmermann Aug 2026 `glibc244.pdf` cleanly!)

MANDATORY HYGIENE & WRITING GATES (SOP-11b / SOP-24 `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow it strictly on ALL prose (`README.md`, `TOMOGRAPHY.md`, `TRANSCENDENTAL_ULP_GATE.md`, PR title & PR body).
2. SCRUB ZERO-LEAK POLICY on EVERY staged file (`.py`, `.json`, `.md`, PR body, commit message):
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local user paths (NOTE: check `RTX3080_SM86_BENCHMARK_RECEIPT.json` and `verify_nsorbit_kernels*.py` carefully — scrub any `[REDACTED_SECRET:unix_home_path]/...` paths in JSON or Python scripts AND make sure the Python scripts work relative to their own folder without requiring local scratch paths, e.g., skip or guard local upstream repo hash check cleanly if the upstream clone isn't present in CI, OR document `--upstream-dir` optional flag while keeping all mathematical checks self-contained and passing!).
   - ZERO internal IDs (`Strike 1..6`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `EXP-Q*`, `Track S*`, `S17`, `S21d`, `AUDIT-*`, `#8888`, `buckmaster-neon-nsorbit`, `buckmaster_nye_strike4*`, `Scout 9A`)
   - ZERO AI model/vendor/CLI names (`Gemini`, `Carbon`, `Neon`, `Claude`, `Opus`, `Codex`, `Astra`, `Mistral`, `Vibe`, `Devin`, `Anthropic`, `OpenAI`, `Google`)
   - ZERO em-dashes (`—`) or en-dashes (`–`) in prose; British spelling; unique URLs only; include the standard automated-posting blockquote from `apros/SKILL.md` at the top of the PR body.
   - NVML laptop telemetry honesty: clearly preserve the `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer alongside the real RTX 3080 Laptop (`SM_86`) measurements (`21.98 W`, `49.51 J`, `0 B` teardown VRAM, honest crossover at `64^3`/`256^3`/`512^3`/`1024^3`, `2.57x` faster `rns62` at `1024^3`, `6.97e19x` tighter `rns84`, `7.11e29x` tighter on `256^3` cancellation, `758.8M` certified cells/s, `5/5` negative controls).

EXACT EXECUTION STEPS:
1. Clone `Moissanite-Labs/kernels` cleanly into `/tmp/pr_stage_kernels_rns_schur` (`gh repo clone Moissanite-Labs/kernels /tmp/pr_stage_kernels_rns_schur -- --depth 1`), inspect top-level folder layout & recent PRs (`ls`, `gh pr list --repo Moissanite-Labs/kernels --limit 5`) to match repo conventions.
2. Create branch `feat/certified-rns-schur-sm8x-kernels` off `main`.
3. Stage clean self-contained folder (e.g. `certified_rns_schur_sm8x/`):
   - `nsorbit_certified_kernels_sm8x.py` (sanitized of any internal IDs/local paths; zero bare asserts!)
   - `verify_nsorbit_kernels.py` (sanitized so it runs standalone in CI/repo root against the staged `RTX3080_SM86_BENCHMARK_RECEIPT.json` without needing `[REDACTED_SECRET:unix_home_path]/...` scratch paths! Keep 0 bare asserts & 0 floats!)
   - `verify_nsorbit_kernels_independent.py` (same — standalone, 0 shared code, 0 bare asserts!)
   - `RTX3080_SM86_BENCHMARK_RECEIPT.json` (sanitized of any `[REDACTED_SECRET:unix_home_path]` paths)
   - `TOMOGRAPHY.md` (sanitized `apros`-verified copy of `NSORBIT_CUDA_ENGINE_TOMOGRAPHY.md`)
   - `TRANSCENDENTAL_ULP_GATE.md` (concise `apros`-verified raw T0 binary64 ULP safe-vs-banned table for CUDA 13.3.1, glibc 2.44, LLVM 22.1.8 from Gladman/Innocente/Mather/Ozaki/Zimmermann Aug 2026 `glibc244.pdf`)
   - `README.md` (`apros`-verified)
   - `SHA256SUMS.txt`
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `TOMOGRAPHY.md`, `TRANSCENDENTAL_ULP_GATE.md`, and `/tmp/pr_stage_kernels_rns_schur/PR_BODY.md` -> MUST return `0 errors, 0 warnings` on every single file!
5. Run final grep hygiene check across ALL staged files for `/home/`, `Strike`, `LPI-`, `SOP-`, `K-06`, `Track S`, `S17`, `S21d`, `Gemini`, `Carbon`, `Neon`, `Opus`, `Astra`, `Codex`, `Mistral`, `Vibe`, `Devin` -> MUST be 0 hits!
6. Test BOTH staged Python verifiers inside `/tmp/pr_stage_kernels_rns_schur/certified_rns_schur_sm8x/` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, with `CUDA_VISIBLE_DEVICES=""`) -> MUST pass byte-identically with `RC=0` and empty stderr! Also run `python3 -I -B -m py_compile nsorbit_certified_kernels_sm8x.py` -> `RC=0`.
7. Commit cleanly, push branch `feat/certified-rns-schur-sm8x-kernels`, open PR via `gh pr create --repo Moissanite-Labs/kernels --base main --head feat/certified-rns-schur-sm8x-kernels --title "..." --body-file /tmp/pr_stage_kernels_rns_schur/PR_BODY.md`.
8. Read back live PR via `gh pr view <num> --repo Moissanite-Labs/kernels --json url,number,state,body` and run `verify_apros_gate.py --dupes --strict` on live read-back body -> `0/0` PASS!
9. Clean up `/tmp/pr_stage_kernels_rns_schur` and write compact receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_B_KERNELS_RNS_SCHUR_RECEIPT.md`.
