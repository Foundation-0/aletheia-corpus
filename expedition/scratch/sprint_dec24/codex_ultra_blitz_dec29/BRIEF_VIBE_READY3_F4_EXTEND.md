# Extend `READY-3` $\mathbb{F}_4$ Hermitian Sweep (`n <= 256, k <= 20`, `m=2,3,4` Cuts & Unconditional License Check)

Fantastic first pass! `READY3_SIEVE_REPORT.md` ALREADY found **2 strict improvements over Grassl's live $\mathbb{F}_4$ linear-code table** in the first `1,150` cells (`[98, 16]_4: 61 -> 60` and `[116, 7]_4: 83 -> 82`), verified in 3-mode R4 zero-float `int`/`Fraction` arithmetic!

We have ~50 minutes before our next frontier wave and `vibe-sieve` is idle. Push this goldmine cleanly to completion in <= 25 minutes inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/`:

1. **Unconditional License Verification for `[98, 16]_4` and `[116, 7]_4` (and all new hits!):**
   - Remember Law-4 rigor: the 2D Hermitian cut (`N_r <= 5M/8` when `d` odd and `16 | M`) needs a certificate that NO `[n+1, k, >= d+1]_4` linear code exists (the extension license).
   - For `[98, 16]_4` (`d=61`, license `[99, 16, >=62]_4`) and `[116, 7]_4` (`d=83`, license `[117, 7, >=84]_4`) — and EVERY new strict hit you find — run exact rational Delsarte LP / Griesmer / 1D Hermitian (`3M/4`) / `m`-D Hermitian LP on the license cell `(n+1, k, d+1)` itself to test whether we have a **100% self-contained, unconditional integer Farkas certificate** (not merely table-conditional!) proving `no [n+1, k, >=d+1]_4`! Log honestly which wins are **unconditionally self-contained** vs **Grassl-table-licensed**!
2. **Finish the Full `n <= 256, k <= 20` Sweep (`3,490` open cells, resuming/skipping already screened cells!) + Add `m=3` (`9M/16`) & `m=4` (`17M/32`) Cuts:**
   - First verify by exact exhaustive $\mathbb{F}_4$ enumeration (or algebraic proof + small-$m$ check) the exact `m=3` nondegenerate Hermitian coset split `(28, 36)` giving `N_r <= (36/64) M = 9M/16` (for `d` odd and `64 | M`, with exact extension license / parity conditions!), and `m=4` split `(120, 136)` giving `N_r <= 17M/32`!
   - IMPORTANT: Check the exact linear-algebraic condition required for a nondegenerate `m`-dimensional Hermitian subspace inside a code `C` (or its dual/extension) so there is **ZERO vacuity or missing hypothesis** (e.g., verify whether the existence of an `m`-dim isotropic/nondegenerate Hermitian slice needs `k >= m`, parity of weights, or `C` having no `[n+1, k, d+1]` extension — prove the lemma explicitly and test it on concrete small $\mathbb{F}_4$ codes like Hexacode `[6,3,4]_4`, `[5,2,4]_4`, `[12,6,6]_4`, random linear codes to make sure NO valid known code is ever falsely excluded!!).
   - Run the fast exact sweep over ALL remaining open `n <= 256, k <= 20` cells (`pinned_gf4_grassl.csv`), saving all hits to `f4_hermitian_full_hits.json`.
3. **3-Mode R4 Verification & Report:**
   - Verify EVERY strict hit (and sanity check that 0 known Grassl lower-bound constructions / small exact $\mathbb{F}_4$ codes violate our lemma!) in a zero-float, zero-bare-assert script `verify_f4_hermitian_full.py` across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/READY3_F4_EXTENDED_REPORT.md` with:
     - Explicit theorem statement + counterexample/sanity audit on real $\mathbb{F}_4$ linear codes (`[6,3,4]_4`, random codes, etc.) verifying zero false exclusions!
     - Full table of ALL strict Grassl improvements (`unconditional` vs `extension-licensed`, exact integer Farkas objective & rational margin).
     - 3-mode R4 stdout SHA-256 + manifest ready for pure-`Init` Lean 4.37.1 certification by Opus 5.6 / Astra!
