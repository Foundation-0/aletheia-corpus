# W15-B2 · Complete 100%-Local Sweep of ALL 1,245 Explicit MatMul Schemes + ALL 516 Budnitz Index Entries + `SOP-27` Quantized MatMul Transfer Peel (`codex/gpt-6.1-terra`)

## Context (`LPI-216`, `SOP-26`/`K-11` Anti-Skim + `ALETHEIA AUTO-SOP27` Trigger)
In `W15-B`, you ALREADY downloaded locally under `scratch/lpi206_ml_campaign/w15b_portals/`:
- ALL `1,245` explicit JSON matrix-multiplication schemes from `aviv-stack/matmul-explicit-schemes` (`head 8fdaf94097`, zero GitHub requests needed!),
- The complete `385,821 B` directory HTML (`516` distinct URLs!) of `https://jacobbudnitz.com/mathematics/` + 5 sampled PDFs!

**DO NOT hit GitHub raw URLs** (avoid HTTP 429) and **DO NOT write large files to `/tmp`** (keep everything under `scratch/lpi206_ml_campaign/w15b_portals/` on `/home` which has 445 GB free!).

## Mission (Finish cleanly in <=6 minutes!)
### Part 1 · 100% Exact Verification & Pareto Frontier Across ALL `1,245/1,245` Explicit MatMul Schemes
1. Write a fast, `0`-bare-assert Python script `scratch/lpi206_ml_campaign/w15b_portals/sweep_all_1245_schemes.py` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) that inspects ALL `1,245` local JSON schemes:
   - Parse every scheme's `(m, n, p, rank R, ring/denominator structure, dyadic?, max |c|, direct additions, Frobenius stability G = ∑ ||U_r||_F ||V_r||_F ||W_r||_F, entrywise stability E, effective exponent ω_eff = 3 log(R) / log(mnp), product saving vs schoolbook 1 - R/(mnp))`.
   - **Exact Verification across ALL `1,245/1,245`:**
     - Run exact arithmetic verification (using exact `int` / `fractions.Fraction` Brent tensor check or exact common-denominator integer check `denom * ∑ u v w = denom * δ` which is **100× faster** than per-entry `Fraction` arithmetic while staying **100% EXACT $\mathbb{Q}$** — verify the fast exact-integer-scaled verifier against your `W15-B` `Fraction` verifier on 20 schemes + corrupted negative controls!).
     - Report exact **`PASS / FAIL / SKIP` counts across ALL `1,245/1,245`** schemes (`0` unchecked)!
   - **Extract the Complete Pareto Frontier:**
     - Top 10 schemes by **lowest $\omega_{\mathrm{eff}}$** (exponent!),
     - Top 10 **pure-dyadic (`±1, ±2`, power-of-2 denominators)** schemes ranked by **lowest stability ratio `G / (mnp)` and lowest addition overhead** (look specifically for small/medium schemes like `<2,2,2>`, `<3,3,3>`, `<2,3,4>`, `<4,4,4>`, `<2,4,4>`, `<2,4,8>`, etc. that actually compete with Strassen on stability AND additions!),
     - Exact comparison against known literature records (Strassen `<2,2,2>:7`, Laderman `<3,3,3>:23`, AlphaTensor / Sedoglavic / Smirnov / Kauers–Moosbauer / AlphaEvolve `<4,4,4>:48` over $\mathbb{C}$ & Dumas–Pernet–Sedoglavic 48 over $\mathbb{Q}$) — classify novelty strictly (`N0`/`N1`/`N2`)!

### Part 2 · `SOP-25 × SOP-27` Peel: Real Quantized-Weight MatMul Error Test (`SiliQuant` / `SiliKernels` / `lxe` Transfer Test!)
Test the **Top 3 most ML-favorable pure-dyadic schemes** (lowest `G/(mnp)` & `max|c|<=2`, plus Strassen `<2,2,2>:7` and `<2,10,12>:184` as controls!) vs schoolbook on BOTH synthetic Gaussian/heavy-tailed matrices AND real tiled weight slices (`B` / `I` `W_down` / `W_o` from pinned local snapshot, or deterministic heavy-tailed Zipfian test matrices if checkpoint load isn't needed — keep total run `<= 30s` CPU!):
- Measure exact **FP32, BF16, INT8-RTN, and INT4-RTN output relative MSE** (quantizing inputs/weights & intermediate products with exact dyadic shift-add vs schoolbook), PLUS **bilinear scaling gauge** $(U_r, V_r, W_r) \mapsto (\alpha_r U_r, \beta_r V_r, (\alpha_r \beta_r)^{-1} W_r)$ minimizing per-rank dynamic range (direct Law-5 operator bridge to our `W14-C` `(c, c⁻²)` / `(c, c⁻¹)` gauge!).
- Apply strict **`T1`–`T4` false-bedrock sieve** (`CERTIFIED_BEDROCK` / `FALSE_BEDROCK_SUSPECT` / `OPEN_BOUNDARY`) to decide honestly whether ANY scheme in `aviv-stack/matmul-explicit-schemes` transfers productively to `SiliKernels` / quantized inference or if stability/addition inflation strictly blocks practical ML transfer!

### Part 3 · Complete Local Index Triage of ALL `516` `jacobbudnitz.com/mathematics/` Links (0 Extra Network Crawl!)
1. Parse the ALREADY-SAVED local `385,821 B` Budnitz HTML (`w15b_portals/`) to extract **EVERY distinct mathematics title, URL, category/tag, and description/excerpt** across all `516` URLs (excluding nav boilerplate — report exact count of unique manuscripts/notes!).
2. Cluster the ENTIRE Budnitz index by bare mathematical operator (`Stage A→B`) and score exact overlaps with our 7 pillars (`math0` / `quotient-lp` / Farkas / Krawtchouk-Delsarte / Conway-99 / spectral graph theory / Strassen-tensors / `abc-lean` Haar-CAT(0) / Schur complements / `SiliQuant` coding-quantization / `transverse-interp`).
3. Fetch & inspect up to **5 highest-signal newly spotted manuscripts** (if any clearly outrank Conway-99 for exact operator transfer; respect public GETs, ZERO CAPTCHA bypass!) and run exact replay check on the **Conway-99 rational dual LP certificate** if its data is in the saved PDF text!

## Engineering & `3× R4` Discipline
- Run `sweep_all_1245_schemes.py` across **`3× R4`** (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s, byte-identical output JSON `scratch/lpi206_ml_campaign/w15b_portals/all_1245_results.json`!
- Strictly READ-ONLY against GitHub.

## Deliverables
1. `scratch/lpi206_ml_campaign/w15b_portals/sweep_all_1245_schemes.py` (`0` bare `assert`s, `3× R4` PASS) & `all_1245_results.json`.
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W15B_MATMUL_AND_BUDNITZ.md` — full `1,245/1,245` exact-$\mathbb{Q}$ verification summary, Pareto frontier tables, quantized INT4/INT8/BF16 stability & bilinear-gauge peel (`T1`–`T4` certificate ledger!), AND complete indexed catalog & top exact-operator hits across ALL unique Budnitz manuscripts!
3. `scratch/lpi206_ml_campaign/RECEIPT_W15B_MATMUL_BUDNITZ.md` (`<=24` lines, overwrite with final complete status: `1,245/1,245` exact-$\mathbb{Q}$ PASS/FAIL, best $\omega_{\mathrm{eff}}$ & best ML-friendly dyadic schemes, quantized transfer `T4` verdict, exact unique Budnitz manuscript count + Top 5 exact-operator hits, and `3× R4` SHA-256!).
