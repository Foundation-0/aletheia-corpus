# Ship `Track S202` (`PASS 0H/3M/6L`) Hardening & Verifier PR to `Moissanite-Labs/silikernels` (`shipper-s202-kernels`)

## Mission (`SOP-14` + `SOP-15`, CPU-Only, ZERO GPU/PyTorch/Claude)
Promote our 2-CLI non-Claude R1-audited (`PASS | 0H/3M/6L`, `AUDIT-S202-EXACT16-SECDED-R1.md` `326b5b31...`) `Exact16 U8U8` vs `VPMADDUBSW` guard, `GF(2^61-1)` Freivalds + 2-spare-row compute verifier, and Hsiao `SECDED(72,64)` `<=120`-LUT6 verifier from `$HOME/Projects/expedition/track-s202-exact16-secded/` into a clean public PR on **`Moissanite-Labs/silikernels`**!

## Strict Pre-Flight Checks
1. Verify `gh repo view Moissanite-Labs/silikernels --json isPrivate,defaultBranchRef` (`isPrivate == false`!) and check existing branches/open PRs (`SOP-9`) plus `gh api repos/Moissanite-Labs/silikernels/code-scanning/default-setup --jq .state 2>/dev/null` (if `"configured"`, do NOT add duplicate `codeql.yml`!).
2. Clone fresh into `$HOME/Projects/expedition/scratch/pr_silikernels_s202` (delete cleanly after push or keep zero binaries/pycache).
3. Inspect existing `a16_v2_avx512_swar.c` (or matching AVX-512 fallback files in `Moissanite-Labs/silikernels`) and:
   - Add a crisp, zero-regression **`u <= 128` `VPMADDUBSW` (`U8S8`) overflow guard / invariant documentation & runtime check** on any non-VNNI `_mm512_maddubs_epi16` / `_mm256_maddubs_epi16` fallback path (closing the exact `S202` audit catch where `u > 128` causes `238/256` saturation drift while leaving VNNI `_mm512_dpbusd_epi32` & 4b/3b fast paths untouched!).
   - Add a clean standalone `exact16_freivalds_secded/` verification study directory (`exact16_freivalds_secded_verify.py` + `exact16_probe.c` + `README.md` + CI workflow `.github/workflows/verify-exact16-freivalds-secded.yml`) incorporating the 3 minor non-blocking `M1..M3` polishes from `AUDIT-S202-EXACT16-SECDED-R1.md` (clean `52/52` U8U8 check, clear `2/M` vs `int64 B` notation, and `--check` verifying rendered report!).
4. **HARD PUBLIC HYGIENE GATES (`SOP-13`/`SOP-14`/`SOP-15`):**
   - **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#49xx`, `unix_home_path`) anywhere in commits, PR title/body, code, README, or tracker comments!
   - **ZERO ELFs / binaries / `.o` / `.pyc` / `__pycache__` / weights** (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`).
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical verification + `gcc -O2 -Wall -Wextra -Werror -fsanitize=undefined,address` clean test (delete compiled binary before `git add`!).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS on ALL added/modified files!
   - Use `git commit -s` (NO `--draft`, NO `--admin`, NO `--force`). Wait for ALL GitHub Actions CI + CodeQL checks on the PR to turn GREEN!
   - Update (or open if absent) the `Moissanite-Labs/silikernels` Breakthrough Tracker issue (`SOP-15`, `0` internal IDs, verified remotely!).
   - Never touch `track-s202-exact16-secded/` or `AUDIT_LOG.md`. Remove temporary clone dir after PR + CI GREEN.

## Handoff
Keep context `< 300K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with live PR URL, HEAD OID, CI+CodeQL status, tracker URL, `3x -I` & `audit-check` PASS, AND call `swarm_wait` in the same final turn!
