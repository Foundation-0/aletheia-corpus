# Brief: Fused Short-`L` + Long-`L` Packed `S_5` Non-Abelian Parallel Prefix Scan CUDA Kernel (`Moissanite-Labs/kernels` PR)

**Engine:** `codex / gpt-6.3-astra` (Zero Claude — H4 compliant)
**Compute:** Local RTX 3080 Laptop (idle, `2 MiB`). **MANDATORY K-06 Guard:** Wrap EVERY GPU benchmark/test command with:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
**Reference Source (READ FIRST):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/scope.cu`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/scope.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/WHY_PEEL_EXEC_BRIEF.md` (Section `3a`)

## 1. Mission
In our HF L4 benchmark, `scope.cu` achieved **`0` errors across `99,287,040` parallel `S_5` prefix-scan outputs**, `166/166` non-commuting pairs distinguished, and **`2.45x` (`L=4096`) -> `8.37x` (`L=16384`) -> `10.71x` (`L=65536`)** speedup over the faster serial control — failing ONLY `L=1024` (`0.61x`) because the 3-pass multi-block scan paid ~`0.38 ms` fixed launch overhead across 3 kernel launches!
1. **Optimize `scope.cu` cleanly:** Add a **fused single-block shared-memory / warp-shuffle `S_5` prefix-scan fast path** for `L <= 1024` (or `L <= 2048` if 1 block handles 2-4 elements/thread in registers + shared memory — 1 single kernel launch instead of 3!), keeping the exact 3-pass multi-block path for longer `L` (`4096..65536`).
2. **Exactness & Adversarial Verification (3 seeds `17, 29, 43`):**
   - Verify **ZERO wrong images** across `L in {1, 2, 7, 32, 33, 64, 256, 512, 1024, 2048, 4096, 8192, 16384, 65536}` against exact CPU reference (`>= 10M+` outputs on GPU).
   - Verify `166/166` ordered non-commuting pairs and `166/166` crossing exits yield non-identity (`retraction requires nesting`).
   - Include **`>= 5` planted-fault tests** (e.g., reversed composition order `a*b` vs `b*a`, missing block-carry propagation, wrong identity permutation, broken inverse on close-bracket, skipped warp barrier) — ALL must be caught!
3. **Honest Benchmark on Local RTX 3080 (with NVML Power/Energy):**
   - Measure synchronized median ms over 25 interleaved batches (5 warmups) for `L in {1024, 2048, 4096, 8192, 16384, 65536}` vs the FASTEST serial CUDA/C++ baseline (report honestly whether fused single-block achieves `>= 1.5x` at `L=1024` or what exact crossover `L*` is on RTX 3080!).
   - Log exact NVML average watts, energy (J), peak VRAM, GPU release (`< 50 MiB`), and `WEIGHTS=0`.
4. **Ship Clean Public PR to `Moissanite-Labs/kernels` (`apros` MANDATORY):**
   - Clone `Moissanite-Labs/kernels` into `/tmp/wt_kernels_s5_scan`, inspect existing repo layout, CI (`check.sh` / workflows), and PR `#40` style so our PR matches repo conventions cleanly!
   - Create clean branch `feat/packed-s5-nonabelian-prefix-scan` off `origin/main` in a clean subfolder (e.g., `s5_nonabelian_scan/` or matching existing repo structure).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md` and the PR body!
   - **STRICT PUBLIC HYGIENE:**
     - ZERO em dashes (`—`), ZERO internal IDs (`Strike *`, `Wave *`, `LPI-*`, `SOP-*`, `K-0*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, ZERO secrets, `WEIGHTS=0`, ZERO `__pycache__`.
     - Honest novelty accounting (`N0` Blelloch parallel prefix scan over finite monoids / Krohn-Rhodes / `S_5` Barrington universality; `N1` concrete packed-byte `S_5` CUDA single-block + multi-block prefix-scan kernel with exact balanced-nesting/crossing retraction checks and measured RTX 3080 crossover profile).
   - Include `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS), run existing repo CI/lint (`check.sh` if present), verify 3-mode R4 parity on the exact CPU verifier, push branch, open PR via `gh pr create`, confirm `OPEN` & `MERGEABLE` via `gh pr view`, and delete `/tmp/wt_kernels_s5_scan` after confirmed push!

## 2. Deliverable Receipt
Write a `<=30L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_s5_scan_pr/SUMMARY_KERNELS_S5_PR.md`
with PR URL, branch, commit SHA, exact RTX 3080 speedups at `L = 1024, 2048, 4096, 8192, 16384, 65536`, error count (`0/...`), planted-fault count, NVML energy, GPU release MiB, `apros` audit result, and `/tmp/wt_kernels_s5_scan` cleanup confirmation.
