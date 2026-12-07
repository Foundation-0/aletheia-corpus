# Track S202 (`EXP-Q101a`) — `Exact16 U8U8` vs `VPMADDUBSW` Drift, Freivalds/Spare-Row & `SECDED(72,64)` Parity Probe (CPU-Only)

## Mission
Execute the `#2` CPU-lane Smith-EV (`7.2900`) Wave-23 breakthrough in `$HOME/Projects/expedition/track-s202-exact16-secded/` bridging:
- `P243d` (`colony.technology` / `speedrunpapi` — read `$HOME/Projects/expedition/scratch/PORTALS_P243_MATH_COLONY.md` lines 40–137),
- `P242b` (`alesha-pro/llm.asm #29` Zen 4 `FAST_Q8=1` `VPMADDUBSW` `U8S8` drift — read `$HOME/Projects/expedition/scratch/PORTALS_P242_SILICON_MOE.md` lines 30–115),
- Our own `SiliQuant`/`SiliKernels` `SECDED(72,64)` & AVX-512 GEMV (`read-only` inspection of `$HOME/Projects/expedition/track-s194-siliqwen-v2/` or `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/` `<=120L` slices to compare exact `H` parity matrix & `VPMADDUBSW` saturation risks).
- **HARD RULES:** CPU-only (zero GPU/PyTorch/Claude), pure exact arithmetic (`int`/`Fraction` + optional standalone C11 AVX2/AVX-512 micro-probe compiled with `-O2 -Wall -Wextra -Werror` if `gcc` is present, with strict exact Python reference oracle!), zero bare `assert`s on trust paths, zero edits to existing tracks or ledgers.

## Exact Falsifiable Stage-1 Experiments (`PREREG` Locked)
1. **Part A — Exact `U8U8` (`n <= 33,025`) vs `VPMADDUBSW` (`U8S8` Saturated `int16`) Drift Boundary:**
   - Prove algebraically and verify exhaustively in pure `int` (plus C11 live CPU execution comparing scalar `int64` reference vs `int16`-saturating `VPMADDUBSW` emulation/intrinsics) the exact inner-dimension & pairwise-sum boundary where `VPMADDUBSW` (`u8 * s8 -> sat_i16` pairwise add) saturates (`(-128)*255 + (-128)*255 = -65,280 < -32,768`!) vs exact `U8U8` (non-negative `u8 * u8 <= 65,025`, zero pairwise saturation up to `n <= 33,025` in `uint32` accumulator!).
   - Quantify the exact worst-case and realistic LLM activation-distribution (`q_i in [-128,127]`, `u_i in [0,255]`) drift rate matching `llm.asm #29` (`21/52` failure mode) and test whether our `SiliKernels` AVX-512 kernels are immune or exposed (exact file+line audit of any `vpmaddubsw`/`_mm512_maddubs_epi16` usage!).
2. **Part B — Freivalds Randomized Trace Check & Spare-Row Exact Recovery Overhead:**
   - Benchmark exact `GF(2^61 - 1)` / integer Freivalds verification (`r^T (W x) == (r^T W) x`) vs full recomputation across our real `SiliQwen 2.0` (`1536 x 8960`) and `Silqing` (`2048 x 6144`) shapes: measure exact ops ratio (`O(M+K)` vs `O(MK)`), empirical fault-detection rate across `>= 1,000` single-bit and burst-bit weight/accumulator fault injections (`100%` target on 2-round Freivalds + exact spare-row localized correction), and compare cost vs our existing `fmix32` IRIS + `SECDED(72,64)` stack!
3. **Part C — `SECDED(72,64)` Matrix Equivalence & `120`-LUT6 Gate-Count Exact Proof:**
   - Compare `SiliQuant`'s `SECDED(72,64)` Hsiao/extended-Hamming parity-check matrix `H` (`8 x 72` over `GF(2)`) against minimal odd-weight Hsiao `SECDED(72,64)` (`d_min = 4`, all `72` columns distinct & odd-weight): verify exhaustively in pure `int` ALL `72` single-bit error syndromes (unique, odd-weight -> `100%` exact SEC correction), ALL `C(72,2) = 2,556` double-bit error syndromes (nonzero, even-weight -> `100%` DED detection, `0` miscorrections!), and exact 6-input LUT (`LUT6`) XOR-tree upper bound (`<= 120` LUT6s for encoder + decoder syndrome tree).

## Verification & Deliverables (`track-s202-exact16-secded/`)
- Write `run_s202_exact16_secded.py` (with offline `--check` verifying `rederived == STAGE1_VERDICT.json`, `3x -I` bit-identical: `-I -B`, `-I -O -B`, `-I -B -W error`), optional C11 AVX micro-verifier (`exact16_probe.c`, clean build + zero ELF artifacts committed/left if not needed, or verified cleanly), `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md` (with `N0/N1/N2`, oracle class `exact`/`sampled`, and concrete `SiliKernels`/`SiliQuant`/`HoloEmit` transfer targets).
- Verify `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` leaks, `0` bare asserts).
- End with `<= 12`-line `@coordinator [done]` post (verdict, exact numbers for Parts A/B/C, `3x -I` & `audit-check` PASS, SHA-256s) + `swarm_wait` in the same final turn!
