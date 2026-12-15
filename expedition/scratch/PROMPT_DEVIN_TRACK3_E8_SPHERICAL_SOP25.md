# [FRONTIER_SCIENCE] Track 3 Wave 2 (`SOP-25` Expectation-Mismatch Inversion — `EXP-LPI21-HONE-E8-SPHERICAL-2`): Spherical $E_8$ Shell Shaping ($\Theta_{E_8} = E_4$ / Shifted `E8P`) + Woodbury Traffic Inversion

## Context (`SOP-25` Diagnosis from Stage 1 `track3_hone_e8_scale3/FINDINGS.md`)
Stage 1 (`devin fusion`, `rc=0`) proved:
1. Exact $E_8$ nearest-point oracle (`2,400,000` root checks, `65,536` round-trips) + C11 AVX2/VNNI ASan/UBSan PASS (`6.776 tok/s`, identical greedy token IDs on the trained `130.65M`-param `Hone #6 831c08d` checkpoint).
2. `T=8192/16384` Woodbury recall crushed equal-memory H2O (`46/96` vs `27/96`, `+19/96` = `+70.4%` relative, `0` 4-patch interference, beats `0/96` window & `8/96` shuffled null).
3. **HOWEVER, Stage 1 HONESTLY FALSIFIED two naive assumptions (classic `SOP-25` Expectation-Mismatch!):**
   - **Mismatch A (Shaping Loss):** The Stage-1 16-bit codec used **asymmetric rectangular shaping** (`{-1, 0, 1, 2}` per coordinate in $D_8$ vs `{-1.5, -0.5, 0.5, 1.5}` in $D_8 + \frac{1}{2}\mathbf{1}$), throwing away $\mathbb{R}^8$ spherical shaping gain and yielding `-43.4423%` Gaussian MSE cut vs ternary instead of `TriadFusionCert.lean`'s spherical `991/1920 = -51.6146%` (and adding a `524 KiB` LUT).
   - **Mismatch B (L3 Cache Size & Woodbury Traffic):** `2.0 bpw` core is `29.58 MiB` (`< 32 MiB` server/desktop LLC, `> 24 MiB` laptop LLC — whereas `1.5 bpw` is certified `< 24 MiB`!), and Woodbury missed the `3x` logical traffic target vs H2O.

## Your Mission (`SOP-25` Exact Inversion, `$0` Local CPU + Stage-2 HF Jobs Ready)
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_spherical_w2/` (reusing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_scale3/` baselines with ZERO regressions!).

1. **Test Mismatch A Inversion — True Spherical $E_8$ Shell Codebook (`E8P` Shifted Symmetric $E_8 + \frac{1}{4}\mathbf{1}$ AND Pure $E_8$ Theta-Shell $\Theta_{E_8}(q) = E_4(q)$):**
   - Implement BOTH:
     (a) **Pure $E_8$ Spherical Shell Codebook (`65,536` points):** exact shells $r^2 \in \{0, 2, 4, 6, 8, 10\}$ (`1 + 240 + 2160 + 6720 + 17520 + 30240 = 56,881` points from $E_4(q)$) + `8,655` minimal-$L_\infty$ points on shell $r^2 = 12$ (or exact Conway–Sloane Voronoi-shaped $2 E_8$ / $4 E_8$ coset leaders!).
     (b) **Symmetric Sign-Equivariant `E8P` (`E_8 + \frac{1}{4}\mathbf{1}`):** `256` half-orthant / abs-value codebook centroids × `256` sign patterns (`8` sign bits + `8` centroid bits = **exact `16` bits = `2.0 bpw`**, **LUT = `256 × 8 bytes = 2 KiB` -> FITS IN L1 CACHE!!**, ZERO `524 KiB` LUT overhead, ZERO mean bias!).
   - Compare BOTH spherical codecs head-to-head against Stage-1 rectangular `E8` (`-43.4423%`), ternary, and INT2 on the EXACT SAME 3 Stage-1 laws (Gaussian, Outlier, H16-rotated Outlier; identical seeds `71511`/`71512`) AND on **actual real-weight distributions from a pretrained open layer or `Hone #6`**!
   - **Exact Kill Gate:** Does spherical `E8P` / $E_4$-shell shaping break past **`-50%` / `-51.6146%`** Gaussian MSE cut vs ternary AND shrink the LUT from `524 KiB` to `<= 8 KiB`? Report exact $\mathbb{Q}$ ratios (`Fraction`)!
2. **Test `1.5 bpw` Spherical $E_8$ (`12` bits per 8 weights = `4,096` spherical points: `1 + 240 + 2160 = 2401` shells $r^2 \le 4$ + `1695` minimal points on $r^2=6$, OR `16` abs-centroids × `256` signs = `12` bits!)** for TRUE **`< 24 MiB` local laptop L3 residency** (`122.16M × 1.5 / 8 = 22.90 MiB` + scales `< 23.8 MiB < 24 MiB`!) — measure its exact MSE cut vs `1.67 bpw` ternary! (WAIT: if `1.5 bpw` spherical $E_8$ BEATS `1.67 bpw` ternary in MSE while using **LESS memory AND fitting inside `24 MiB` L3**, that's a DOUBLE WIN!!)
3. **Test Mismatch B Inversion — Woodbury Logical Traffic Breakdown (`3x` Gate):**
   - Diagnose EXACTLY why Stage 1 missed `3x` logical traffic vs H2O (inspect `track3_hone_e8_scale3/recall.py` & `recall.json`), derive the exact byte-traffic equation, and test whether **rank-1 / quantized-Woodbury factor storage** (or lazy batch-rank-$r$ update) hits `>= 3x` traffic reduction WHILE preserving the `+19/96` (`46` vs `27`) recall win!
4. **C11 AVX2/VNNI Verification + Updated HF Jobs Stage-2 Readiness (`< $4` cap):**
   - Benchmark the `2 KiB` L1-LUT `E8P` (`2.0 bpw` AND `1.5 bpw`) C11 kernel under `-O3 -march=native` and `-fsanitize=address,undefined`, verify `3x -I` Python parity, and update the HF Jobs Stage-2 script (`--dry-run` verified) ONLY if spherical shaping passes the strict Stage-1 gate!
5. **Output & Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_spherical_w2/FINDINGS.md` and <=12-line receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_spherical_w2_receipt.txt`.
