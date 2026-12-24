# SOP-25 x SOP-27 Why-Peel: `LPI-244` Public-Safe Cross-Pollination Probes (`T1-T4` Sieve)

- **Triggered By:** `REPORT_W21_LPI244_PUBLIC_CROSS_POLLINATION.md` (SHA-256 prefix `6ce71c64b2af`, `verify_lpi244_cross_pollination.py` SHA-256 `a521daf3cba17b2f7c9fa7021f575a5a1f79729d2158278050e53cef4ace8bab`, R4 parity PASS across `-I -B`, `-I -O -B`, `-I -B -W error`, common JSON hash `5a4a0ca27d1337edc9af51b20d03bb2a94522ef7a645de99b32b4fd835d2d39c`).
- **Observed Surprises:**
  1. Prime-log frequencies (`ln(p_j)`) cut synthetic `L=4096` frequency-Gram coherence by `63.6x` (`0.015708` vs geometric `0.998618`), yet did NOT consistently improve Tidepool-shaped `32x32` Thomson-Schur pressure conditioning.
  2. Complete equal-block `E_8` product codebook LOST badly to Tidepool's `F_16` RS byte codec on `S^{63}` (`min chord^2 = 1/8` vs `3/2`, at `64` vs `8` fixed bits).
  3. Normalized spherical update order (`S^{d-1}`) with anti-aligned cosine `-0.8` yielded a large `0.231305` associator, while finite-`K` scan slack stayed bounded at `63/1600` for `rho = 1/2` (`delta = 1/100, K = 6`) vs linear growth `3/25` at `rho = 1`.

## Four-Test False-Bedrock Sieve (`T1-T4`)
- **Probe 4 (`E_8` Product vs Tidepool `S^{63}` RS Byte Codec) -> `T4` TRUE BEDROCK (CERTIFIED):**
  - Splitting a unit vector on `S^{63}` across `8` equal norm-`1/sqrt(8)` `E_8` blocks scales each block's squared minimum chord distance (`1` on unit `S^7`, or `1/2` across `E_8 / 2 E_8` cosets) down by `1/8` (`min chord^2 = 1/8` when flipping one block), whereas Tidepool's Reed-Solomon `F_16` byte codec spreads every byte difference across `>= 12` of `16` blocks (`min chord^2 = 3/2`, `12x` larger!).
  - **Law-2b Rescue Boundary (Not `S^{63}` Codec):** `E_8 / 2 E_8` (`256` cosets) applies only to **Euclidean Voronoi weight quantization / shaping** (e.g., W4/8-bit vector quantization of Euclidean weight blocks), NOT as a replacement for Tidepool's `S^{63}` RS byte codec.
- **Probe 5 (Infinite-Horizon Irrational Separation Floor & Fixed-Grid Asymptotic Erasure) -> `T4` TRUE BEDROCK (CERTIFIED):**
  - By Kronecker/Dirichlet equidistribution, irrational frequencies have **zero** positive separation floor as `L -> infty` (arbitrarily close near-collisions always exist for large lags; only exact zero-error collisions vanish). Likewise, factorial ultralimit erasure (`k! -> infty`) does not eliminate fixed-grid finite-`K` quantization error unless the scan operator is strictly contractive (`rho < 1`, geometric bound `2 delta / (1 - rho)`).
- **Probe 1 (Prime-Log RoPE vs Geometric RoPE on Pressure Conditioning) -> `T2` FALSE_BEDROCK_SUSPECT (OPEN BANDWIDTH CONFOUND):**
  - `T1/T2` diagnosis: unscaled `ln(p_j) in [0.693, 4.875]` has a completely different spectral bandwidth than geometric RoPE `10000^{-j/32} in [10^{-4}, 1]` (missing all low-frequency long-range wavelengths `omega << 1`!). Comparing unscaled prime logs to multi-scale geometric RoPE conflates *frequency spacing* with *spectral range*.
  - **Next Exact Test (Held Open for Tidepool v1.2 after Stage-3B v1.1 lands):** Test **bandwidth-matched prime-log / irrational-jittered multi-scale RoPE** (`omega_j = base^{-2j/d} * (1 + eps * frac(log_pi p_j))` or log-spaced prime ratios spanning `[10^{-4}, 1]`) on held-out Tidepool pressure conditioning and real val BPB.
- **Probe 3 (Spherical Non-Associative Update Order vs Layer 24-27 Opposition) -> `T3` OPEN EMPIRICAL HYPOTHESIS:**
  - The `0.231305` order-reversal associator at cosine `-0.8` confirms that **spherical normalization itself** generates `O(1)` non-associativity under anti-aligned sublayer updates (independent of `O1`'s variance-additive cone sum). Testing whether real Layer 24-27 Attention/MLP updates exhibit measurable order-reversal sensitivity on live checkpoints remains an open empirical follow-up (`interp` pillar).
- **RAG Retrieval Hygiene Gap (`T1` Infrastructure Split):**
  - `gpt-6.1-terra` rightly refused to query `epistemic_rag.sqlite` blindly because neither `portal_ingest_interpose.py` nor `caelis_interpose.py` currently supports a `--public-only` provenance filter. Logging as a clean tool-hygiene improvement (no private content ever leaked).
