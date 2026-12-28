You are shipping an audited unified CUDA SM 86/SM 90 & Apple Silicon Metal kernel deliverable (`SphereMap v4` + `Loxo-Rel` + `ClockGate` + 43 zero-axiom Lean 4.37.1 theorems) to `Moissanite-Labs/kernels`, remediating the exact Gate-7 `cpp/int-overflow` pre-check sites in the isolated PR copy BEFORE pushing so CodeQL passes on the first run!

### Source Deliverable (READ-ONLY — NEVER mutate source!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/deliverable`
- Verified `44/44` SHA256SUMS, `0` leak hits, `0/0` strict `apros` on all 3 `.md` files, `43` zero-axiom Lean 4.37.1 theorems, `nvcc` SM 86 & SM 90 cubins PASS.

### Target Repo & Branch
- Repo: `Moissanite-Labs/kernels`
- Branch: `feat/unified-cuda-metal-spheremap-v4-kernels` (fresh off `origin/main`)
- First inspect `git log -n 8 --stat` and `.github/workflows/` in `Moissanite-Labs/kernels` to match the exact directory convention (e.g. `experiments/unified-cuda-metal-spheremap-v4-kernels/` or matching PR #66's exact top-level folder and any `README.md`/index check!).

### Exact Protocol
1. Clone `Moissanite-Labs/kernels` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr92_kernels_unified_v4`.
2. Verify source baseline `sha256sum -c SHA256SUMS` is `44/44 OK` before copying.
3. Copy ONLY the exact 45 files (44 hashed + `SHA256SUMS`) from `deliverable/` into the canonical target folder inside the clone.
4. **Remediate Gate-7 `cpp/int-overflow` hazards IN THE PR COPY ONLY:**
   Widen all `uint32_t`/`int` operands to `std::size_t` BEFORE multiplication at:
   - `tests/metal_cpu.cpp`: lines 131 (`p[4]*rows*cols/64`), 136 (`batch*cols`), 138 (`batch*rows`), 182-184 & 188 (`n*d`), 187 (`14*n`), 190 (`vector<float> y(n*d)`) — plus any other `int`/`uint32_t` multiplication widened to `size_t` in `tests/metal_cpu.cpp`!
   - `tests/benchmark.hpp`: lines 17 (`x(batch*cols)`), 24 (`(t*experts+route[t])*rows`) — plus any other similar multiply in `tests/benchmark.hpp`!
   - `tests/lanes.cpp`: lines 22 (`4*((base+row)*pitch+t*width+c)`), 33 (`a.meta[(base+row)*ng+k]`) — plus any other similar multiply in `tests/lanes.cpp`!
   - `src/cuda/projection.cuh`: `fetch()` `t*width+col` in `size_t` expression (widen to `std::size_t` before multiply!).
   - Quick scan across all other `tests/*.cpp`, `tests/*.hpp`, `src/**/*.hpp`, `src/**/*.cuh` for any remaining `uint32_t`/`int` multiplication implicitly converted to `size_t` / `ptrdiff_t`!
5. **Full Clean Verification Inside PR Copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`):**
   - Run `./reproduce.sh` inside the copied deliverable folder! Confirm exit 0 (C++17 `-O3` + ASan/UBSan, `1,028` projection cases, `0` bit mismatches, `300` attention cases, `nvcc` SM 86 & SM 90 compile-only, Lean `lake build --wfail` + `leanchecker --fresh -v Certified`).
   - Clean up any build artifacts (`.lake/`, `__pycache__/`, `*.o`, compiled test binaries, `build/` — match the exact 44 source files originally in `SHA256SUMS`!).
   - Recompute `SHA256SUMS` over those exact 44 files (sorted identically) and verify `sha256sum -c SHA256SUMS` passes **44/44 OK**!
6. **Hygiene & Prose Gate:**
   - Case-insensitive grep across all added files for `sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|/home/|\.html|co-authored-by`: must be **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on every `.md` file in the copied deliverable (`0/0` required!).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and draft a crisp, honest PR body `/tmp/pr92_body.md` in Raz's voice (stating exact verified numbers AND honest scope limits: CPU reference + SM 86/SM 90 compile-only here, Apple Silicon Metal shaders + peer fixtures ready for M1 Max verification, zero model weights, 43 zero-axiom Lean theorems). End with exactly one footer line:
     `> Automated posting by agentic team with human oversight.`
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr92_body.md --dupes --strict` passes `0/0`!
7. **Stage, Archive Check, Push & Open PR:**
   - Stage via `git add -f`, commit with `--author="shahid arifuddin <shahid@askaconsult.com>"` (NO `Co-Authored-By` trailer!).
   - Verify `git archive HEAD:<dest_rel_path> | tar -x -C /tmp/pr92_check && (cd /tmp/pr92_check && sha256sum -c SHA256SUMS)` passes **44/44 OK**!
   - Push `git push -u origin feat/unified-cuda-metal-spheremap-v4-kernels` and open PR via `gh pr create --repo Moissanite-Labs/kernels --head feat/unified-cuda-metal-spheremap-v4-kernels --base main --title "..." --body-file /tmp/pr92_body.md`.
   - Re-fetch live PR body (`gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body > /tmp/pr92_live.md`) and run `verify_apros_gate.py /tmp/pr92_live.md --dupes --strict` (`0/0` required!).
8. **Watch ALL CI & CodeQL Checks:**
   - Run `gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels --watch` (up to 6 min). Confirm BOTH Actions CI AND CodeQL pass 100% GREEN with zero `cpp/int-overflow` alerts! If any CodeQL alert remains, patch it, re-run `reproduce.sh`, re-checksum, re-verify archive, push, and re-watch until 100% GREEN!
9. **Clean Teardown & Receipt (`<=35` lines):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr92_kernels_unified_v4` (`chmod -R u+w` first), `/tmp/pr92_*`.
   - Verify source deliverable `sha256sum -c SHA256SUMS` is still `44/44 OK` untouched!
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/NANO_SHIP_LOCAL47_RECEIPT.md`
     with PR URL, commit SHA, exact Gate-7 casts applied, `reproduce.sh` exit 0, `44/44` `git archive` OK, `0/0` live `apros`, and 100% GREEN CI + CodeQL table.
