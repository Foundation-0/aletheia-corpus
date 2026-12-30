# Mission: Ship Exact-Verified AVX-512 Poseidon2 & Post-Quantum Crypto (ML-KEM / ML-DSA) Kernels to Moissanite-Labs/kernels

You are shipping the completed AVX-512 Poseidon2 + NIST FIPS 203/204 (`ML-KEM` / `ML-DSA`) delayed-reduction kernel study from:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door52_poseidon2_pqc_avx512/`
to **`Moissanite-Labs/kernels`** via a clean, branch-protected PR against `main`.

## Mandatory Rules & Constraints
1. **Stage ONLY in `$HOME/.cache/pr_stage/kernels-poseidon2-pqc/`** (NEVER `/tmp`). Delete the staging clone after live PR verification.
2. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first** and follow `apros` strictly on ALL external prose (PR title, PR body, `README.md`, `REPORT.md`, `STAGING.md`): Raz's voice, British spelling where natural, zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`Door 52`, `door52`, `DOOR52`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero duplicate URLs under `--dupes`.
3. **Target directory in `Moissanite-Labs/kernels`:** Inspect existing `main` layout first (e.g. `studies/` or existing PQC/AVX-512 study directory conventions) and place all files under `studies/poseidon2-pqc-avx512/` without modifying unrelated files.
4. **Zero compiled artifacts or logs in Git:** Exclude `*.o`, `*.so`, executable binaries (`door52` / `bench_poseidon2_pqc`), `astra_ultra_door52.log`, `vibe_*.log`, `__pycache__`, `.pyc`, and any file `> 15 MB`.
5. **Public cleanliness renames & consistent source scrub:**
   - Rename `DOOR52_POSEIDON2_PQC_AVX512_REPORT.md` -> `REPORT.md`, `verify_door52_exact.py` -> `verify_exact.py`.
   - Scrub `door52` / `Door 52` / `DOOR52` cleanly in `Makefile`, scripts, headers, `STAGING.md`, `REPORT.md`, and `README.md` (e.g., `libposeidon2_pqc.so`, `poseidon2_pqc_bench`, `PQC_BENCH_CPU`) so all references stay 100% consistent and build cleanly.
   - Preserve the exact recorded benchmark CSVs (`benchmarks/*.csv`) and note honestly in `REPORT.md` and `README.md` BOTH the wins (`ML-KEM-768 1.545x`, `ML-KEM-1024 1.620x`, `ML-DSA-65 1.737x`, `ML-DSA-87 1.864x`, `ML-DSA` rounding pipelines `1.191-1.218x`, `BabyBear` Poseidon2 `12/12` wins up to `1.041x` over eager SIMD / `12.68x` over scalar) AND the falsified regressions (`KoalaBear` `0/8`, `Mersenne31` `0/8`, `g=95232` standalone `MakeHint` `0.986x` where eager SIMD won due to 64-bit ZMM lane doubling).
6. **Full Verification Inside Final Staged Clone (BEFORE committing, then `make clean` before `git add`!):**
   - Run `make all` (`CUDA_VISIBLE_DEVICES=""`) — MUST exit `0`.
   - Run `./run_r4.sh` (`R4` 3-mode Python parity: `-I -B`, `-I -O -B`, `-I -B -W error`) — MUST exit `0` with byte-identical stdout/stderr!
   - Run `python3 -I -B audit.py <built_so>` and `python3 -I -B loop_counts.py` — MUST exit `0` and verify zero stack spills / zero calls in every SIMD permutation!
   - Run `./sanitize.sh` (UBSan differential + full residue sweep) if fast (<120s) — record exact exit code and summary.
   - Run `make clean` (removing `.o`, `.so`, binary, temporary `check.txt` etc.), regenerate `SHA256SUMS` over all committed files (excluding `SHA256SUMS` itself), and verify `sha256sum -c SHA256SUMS` exits `0` with `100% OK`!
   - Check `git grep -iE 'door.?52|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'` across the staged tree -> MUST return ZERO matches!
7. **Mandatory `apros` Gate:**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` on:
     - PR title file
     - PR body file
     - `studies/poseidon2-pqc-avx512/README.md`
     - `studies/poseidon2-pqc-avx512/REPORT.md`
     - `studies/poseidon2-pqc-avx512/STAGING.md`
   - EVERY single check MUST exit `0` with `0` failures and `0` warnings!
8. **Branch, Push & Open PR (`Moissanite-Labs/kernels`):**
   - Branch: `feat/poseidon2-pqc-delayed-avx512` off fresh `origin/main`.
   - Push branch and open PR with `gh pr create --repo Moissanite-Labs/kernels --base main --head feat/poseidon2-pqc-delayed-avx512 ...`.
   - Re-fetch live PR title and body with `gh pr view <num> --repo Moissanite-Labs/kernels --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on the live title and body!
   - Delete `$HOME/.cache/pr_stage/kernels-poseidon2-pqc/` after verification.
9. **Write Receipt:**
   - Save a concise verification receipt to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door52_poseidon2_pqc_avx512/KERNELS_DOOR52_PR_RECEIPT.md`
     including live PR URL, branch, commit SHA, file count, verification outputs (`R4`, `audit.py`, `sanitize.sh`, `sha256sum -c`), `apros` gate outputs, and staging cleanup confirmation.
