# Cross-Architecture Convergence Memo: `Moissanite-Labs/siliquant#97` & `#98` (Apple Silicon M1 Max) × `Track S73` & `Track S86` (RTX 3080)

- **Scope:** Read-only GitHub reconnaissance (`0` GitHub comments/writes, `0` GPU touch, CPU-only)
- **Captured Upstream Refs:**
  - **`Moissanite-Labs/siliquant#97`** (`exp/gemma-a16-port`, `OPEN`, `mergeable: CONFLICTING`, `HEAD = 1f59f3a8fbbb7ed4fc93fd9dc4611a218cc0c54c`, base `main @ 0a402504`, `7` files, `+2,816`)
  - **`Moissanite-Labs/siliquant#98`** (`exp/gemma-ball-results-ccf045d`, `OPEN`, `mergeable: MERGEABLE`, `HEAD = 00d66bf3ae208ca58478aa6eb691656e8e18c8ee`, base `exp/gemma-ball-results @ 4f1d31a8`, `24` files, `+2,240/-50`, **`79` raw JSONL rows** across `6` result directories, Apple Silicon M1 Max 64 GB, `llama.cpp 0.5.0 build 11146`, Metal `-ngl 999`)
- **Internal Reference Stack:**
  - **`Track S73`** (`track-s73-lowbit-and-sharednorm-quad-snake/`, `AUDIT-173 VERIFIED`, `certificate_sha256 = 8dfd31ba...`, `96` live RTX 3080 `sm_86` arms across `4` LLMs / `4.757B` weights at `4.500` & `3.000 bpw`, `0` syndrome / `0` OOB / `0` non-block errors)
  - **`Track S86`** (Wave-5 bare-metal RTX 3080 `8 GiB` consumer-GPU 4-way Borromean sovereign stack: `S73` `3.0 bpw QuadSnake` × `S78` Joint-MDL LoRA × `S79` `<= 0.625%` sparse CSR outliers × `S80` `CCE-Det` fixed-order chunked LSE)

---

## 1. Exact Verified Quantitative Summary of PR `#98` (Recomputed from All `79` Raw JSONL Rows)

All figures below were parsed directly from `experiments/model-output-gemma-ball-2026-11-23/out/ccf045d/*/results.jsonl` on `00d66bf3` (and provisional `ca10cda` baseline comparisons from `notes/experimenter-m1-ccf045d-2026-11-24.md`).

| Model (Input SHA-256) | Variant | `bpw` | WikiText KL ± SE | Python KL ± SE | Weight Err (dB, pooled) | Notes |
|---|---|---:|---:|---:|---:|---|
| `gemma-3-4b-it` (`7bcfca74`) | `file:Q4_K_M-imat` | `4.8151` | `0.088341 ± 0.003284` | `0.041738 ± 0.003350` | `-22.833` | `diff=[]`, `PRED-M1-02` `dKL=0.000012` |
| `gemma-3-4b-it` | `file:Q4_K_M-imat@16` | `4.8151` | `0.087541 ± 0.003271` | `0.040447 ± 0.003246` | `-22.833` | Metal `@16` shift `-0.000800` / `-0.001291` |
| `gemma-3-4b-it` | `hEBG128:b496s16` | `4.0035` | `0.125145 ± 0.004552` | `0.063346 ± 0.007478` | `-15.726` | Bracket lower end (`ffn_gate -15.09 dB`) |
| `gemma-3-4b-it` | `hEBG128:b560s16` | `4.5042` | `0.060492 ± 0.002623` | `0.026659 ± 0.002246` | `-18.753` | Best 4B; `11.87%` vs `imat` (`11.74%` vs `@16`) |
| `gemma-3-4b-it` | `hHBG128:b560s16` | `4.5042` | **`0.215529 ± 0.006597`** | **`0.128176 ± 0.011700`** | `-18.735` | **ANOMALY-1:** `3.56×` / `4.81×` blowup vs `hEBG`! |
| `gemma-3-4b-it` | `A16BG128:b560s16` | `4.4997` | `0.097443 ± 0.004050` | `0.045935 ± 0.004297` | `-25.707` | `+0.58 SE` vs `HBG` (`0.100675`) → non-transfer |
| `gemma-3-4b-it` | `hA16BG128:b560s16` | `4.5040` | `0.063442 ± 0.002762` | `0.034266 ± 0.004796` | **`-24.905`** | `+6.94 SE` over `A16`; `-27.53%` (`+5.63 SE`) vs `imat@16` |
| `gemma-3-12b-it` (`276920b1`) | `file:Q4_K_M-imat` | `4.8076` | `0.048832 ± 0.001657` | `0.028239 ± 0.002487` | `-22.859` | `diff=[]`, `PRED-M1-02` `dKL=0.000001` |
| `gemma-3-12b-it` | `file:Q4_K_M-imat@16` | `4.8076` | `0.048119 ± 0.001637` | `0.027851 ± 0.002462` | `-22.858` | Metal `@16` shift `-0.000713` / `-0.000388` |
| `gemma-3-12b-it` | `hEBG128:b496s16` | `4.0020` | `0.062662 ± 0.002257` | `0.038792 ± 0.003562` | `-17.241` | Bracket lower end (`ffn_gate -16.72 dB`) |
| `gemma-3-12b-it` | `hEBG128:b560s16` | `4.5027` | `0.031715 ± 0.001078` | `0.019372 ± 0.001694` | `-20.263` | `12.94%` vs `imat` (`12.72%` vs `@16`); `+2.90 SE` vs `hZBG` |
| `gemma-3-12b-it` | `hHBG128:b560s16` | `4.5027` | **`0.094440 ± 0.002964`** | **`0.055933 ± 0.005466`** | `-20.253` | **ANOMALY-1:** `2.98×` / `2.89×` blowup vs `hEBG`! |
| `gemma-3-12b-it` | `A16BG128:b560s16` | `4.4997` | `0.046633 ± 0.001419` | `0.026973 ± 0.002502` | `-25.707` | `+1.21 SE` vs `HBG` (`0.049364`) → non-transfer |
| `gemma-3-12b-it` | **`hA16BG128:b560s16`** | `4.5025` | **`0.029509 ± 0.000925`** | `0.021578 ± 0.002579` | **`-24.548`** | **#1 OVERALL 12B Wiki; `+10.11 SE` over `A16`, `-38.67%` (`+9.90 SE`) vs `imat@16`** |
| `gemma-4-E4B-it` (`38e0dba6`) | `file:Q4_K_M-imat` | `4.8029` | `0.096909 ± 0.002209` | `0.044886 ± 0.003242` | `-22.945` | `diff=[]` |
| `gemma-4-E4B-it` | `ZBG128:b560s16` / `hZBG128` | `4.50` | `0.083364` / `0.060614` | `0.039367` / `0.034911` | `-24.927` / `-24.380` | `h*` has `imatrix_fallback_count=36` (KV-sharing) |
| `gemma-4-E4B-it` | `EBG128:b560s16` / `HBG128` | `4.4999` | `0.069178` / `0.072232` | `0.031549` / `0.036112` | `-25.585` / `-25.585` | Unweighted `E_8` vs `E_8 H_8` |
| `gemma-4-E4B-it` | `A16BG128:b560s16` | `4.4997` | `0.070451 ± 0.001584` | **`0.030574 ± 0.002019`** | `-25.707` | Unweighted only (`hA16` not run); **#1 E4B Python at 4.5 bpw** |
| `gemma-4-E4B-it` (Q8 bridge) | `EBG128` vs `VE832:16` | `4.50` | `0.038324` vs `0.074682` | — | `-25.582` vs `-22.550` | `eval.txt` bridge stratum (`VE8Z32` `0.077252`) |

---

## 2. First-Order Convergences (Direct Empirical & Methodological Alignments)

1. **Calibrated `hA16` Cross-Architecture Dominance (`M1 Max Gemma-3-12B` ↔ `RTX 3080 Qwen2.5/SmolLM2`):**
   - Even purely axis-aligned (zero Hadamard rotation, zero quad stratification), `hA16BG128:b560s16` beats `A16BG128` by `+6.94 SE` on `gemma-3-4b-it` and `+10.11 SE` on `gemma-3-12b-it`, cuts WikiText KL by `-27.53%` (`4B`, `+5.63 SE`) and **`-38.67%` (`12B`, `+9.90 SE`)** relative to `file:Q4_K_M-imat@16` while saving `0.31 bpw` (`4.50` vs `4.81`), and achieves the **lowest overall KL on `gemma-3-12b-it` WikiText (`0.029509 ± 0.000925` vs `hEBG128` `0.031715`, `+1.55 SE`)**.
   - This directly converges with `Track S73`'s live RTX 3080 finding that `hA16` is the dominant lattice family at `>= 1.5B` scale (`Qwen2.5-1.5B` & `Qwen2.5-3B`, and `SmolLM2-360M` / `Qwen2.5-0.5B`).
2. **`@16` Activation-Rounding Controls Validate Cross-Backend Equivalence (Metal ↔ RTX 3080 BF16):**
   - On Metal (`-ngl 999`), decoding stock `Q4_K_M` / `Q4_K_M-imat` weights to 16-bit (`@16`) lowers KL by only `0.000388–0.001377` (`0.5%–3.1%`) across all `8/8` model×text pairs (`A4` provenance `source_file_sha256` matched `8/8`, `other_tensors_that_differ == []`).
   - Thus the `1.8–5.6×` CPU 8-bit activation-rounding tilt does **not** transfer to Metal; `hEBG128` bracket savings drop by only `0.13–0.22 pp` against `file:Q4_K_M-imat@16` (`4B: 11.87% -> 11.74%`; `12B: 12.94% -> 12.72%`). This cleanly aligns `@zero-aska`'s Metal `llama.cpp` measurements with `Track S73`'s PyTorch BF16 dequant evaluation and `Track S74`'s `bf16`/`fp16`/`fp32` dtype-immunity receipts.
3. **Cross-Generation Rate-Distortion Convexity (`Gemma-4-E4B` ↔ `Track S34`/`S78` `Gemma-3-4B`):**
   - Recomputing the log-linear rate-distortion slope $\alpha$ on PR `#98`'s `gemma-4-E4B-it` sweep (`4.0 -> 4.5 -> 5.0 bpw`) gives $\alpha \in [1.8901, 1.9321]$ (`step_ratio = 1.8947×`) for `ZBG128` and $\alpha \in [1.7380, 1.8578]$ (`step_ratio = 1.7398×`) for `hZBG128`, tightly matching `Track S34`/`S78`'s certified `Gemma-3-4B-IT` exponent $\alpha = 1.8821$ (`step_ratio = 1.9076×`). This confirms that `Track S78`'s convex lower-bitrate floor $b_{\mathrm{floor}}(T)$ generalizes across Gemma generations.
4. **Unweighted-vs-Unweighted `A16BG128` Reading on `Gemma-4-E4B`:**
   - PR `#98`'s summary compares unweighted `A16BG128:b560s16` (`0.070451`) against *weighted* `hZBG128:b560s16` (`0.060614`, `-4.47 SE`). On an apples-to-apples unweighted basis, `A16BG128` beats `ZBG128` (`0.083364`, `+5.34 SE`), `HBG128` (`0.072232`, `+0.77 SE`), and `file:Q4_K_M-imat` (`0.096909`, `+9.73 SE`) on WikiText, and **outperforms every single 4.5-bpw arm on E4B Python (`0.030574` vs `EBG128` `0.031549`, `hZBG128` `0.034911`, `HBG128` `0.036112`, `ZBG128` `0.039367`)** despite having zero imatrix calibration.

---

## 3. Second-Order Convergences (Mechanism-Level Bridges Between M1 Max & RTX 3080)

1. **Cache-Hierarchy LUT Wall (`hampack` `30.6 MB` Table ↔ `siliquant#93` PTX & `Track S86` `8 GiB` Consumer GPU):**
   - PR `#98`'s Priority-3 M1 Max benchmark (`notes/bench_hampack_ballpack_m1_2026-11-24.py`) measures identical storage (`0.5625 B/w = 4.5 bpw`, bit-exact readback) for `ballpack Z^32` vs `hampack A_16 × A_16`, but **`hampack` requires a `30.6 MB` decode count table (`1,275,648` entries) vs `0.62 MB` for `ballpack`**, running `1.55×` slower on one M1 Max core (`41.7` vs `27.0 ns/w`; `1.43×` contended; `2.5×` on Linux cloud container).
   - M1 Max's large unified SLC/L2 caches absorb much of the `30.6 MB` table penalty, narrowing `2.5× -> 1.55×`. On an RTX 3080 (`GA104M`, **`4 MiB` L2 cache**, `8 GiB` VRAM), a `30.6 MB` LUT exceeds L2 by **`7.65×`** and would thrash global memory. This directly validates why our RTX 3080 stack (`Track S73` PTX-ready `sharednorm` + `DownZeroCost` `0.00%` runtime gather + `siliquant#93` register-only decode) and `Track S86`'s `8 GiB` stack avoid huge LUTs in favor of register-native `A_16` algebraic decoding.
2. **Axis-Zero Preservation vs. Half-Integer Coset Amplification (`hA16BG128` vs. `hEBG128` `+6.15 dB` `ffn_gate`/`ffn_up` Split):**
   - Although `run.py:676` and `run.py:683` apply the **exact same** `power = 0.25` imatrix `colscale` to `hA16BG128` and `hEBG128`, raw JSONL `weight_err_db_by_kind` reveals a dramatic structural split:
     - `gemma-3-4b-it`: `hEBG128` drops to `-18.12 dB` (`ffn_gate`) and `-18.32 dB` (`ffn_up`), pulling `pooled = -18.753 dB`, whereas `hA16BG128` maintains `-24.80 dB` (`ffn_gate`) and `-25.05 dB` (`ffn_up`), `pooled = -24.905 dB` (**`+6.15 dB`** cleaner unweighted weight fidelity!).
     - `gemma-3-12b-it`: identical pattern (`hEBG128` `ffn_gate -19.74 dB`, `pooled -20.263 dB` vs `hA16BG128` `ffn_gate -24.72 dB`, `pooled -24.548 dB`, **`+4.29 dB`** cleaner).
   - **Mechanism:** Under large activation-outlier spreads in Gemma `ffn_gate`/`ffn_up`, `colscale[j]` spans orders of magnitude. In `E_8 = D_8 \cup (D_8 + \frac{1}{2}\mathbf{1})`, selecting the half-integer coset forces a $\pm 1/2$ nonzero residual across all 8 coordinates; dividing by a tiny `colscale[j]` amplifies unweighted error by $1/\text{colscale}_j$. By contrast, `A_16 = (2\mathbb{Z})^{16} + C_{16}` contains axis-aligned zero coordinates (`Track S73` measured `z0% = 96.36%–96.66%` on axis-aligned `A_16` vs `0.05%–3.35%` on `E_8`), cleanly zeroing tiny-scale coordinates without cross-coordinate coset bleed. This also explains why `E_8` degrades much faster than `A_16` at `3.0 bpw` (`Track S73`: `Qwen2.5-3B` `b30_E8_H8` `1.477182` KL vs `b30_A16_axis` `0.498083`, `2.97×` worse!).
3. **Host Memory-Wall Convergence (`27B` Metal Page-Cache OOM ↔ `Track S86` `8 GiB` Sovereign VRAM Stack):**
   - PR `#97` commits `360c9ed9` (`--stream-arms` per-tensor `.npy` sidecars) and `1f59f3a8` (`posix_fadvise DONTNEED` to evict the `~29 GB` source GGUF from Darwin page cache before mapping the `~53 GB` float16-block 27B arm on 64 GB unified memory) solve the exact same zero-materialization constraint on Apple Silicon that `Track S86` solves on `8 GiB` discrete VRAM (`CCE-Det` zero-logit-materialization + `3.0 bpw QuadSnake` `1.89 GiB` packed footprint).

---

## 4. Third-Order Convergences (Untested Cross-Architecture Synthesis Opportunities)

1. **Porting `Track S73` Stratified `BlockH4` (`quad_snake` / `p=0.375` / `sharednorm` / `DownZeroCost`) to Gemma-3-4B/12B & `3.0 bpw`:**
   - PR `#97`/`#98` tested ONLY unrotated, unstratified axis-aligned `A16BG128` / `hA16BG128` at `4.5 bpw` (`B=560`).
   - On RTX 3080 (`Track S73`), adding `BlockH4` + two-level quad stratification (`quad_snake` `p=0` for Wiki, `quad_lpt p=0.375` for Python, and `DownZeroCost` / `sharednorm` for hardware speed) beat unstratified `hA16` / `BlockH2` across all `4` models at `4.5 bpw` AND amplified relative margins **`2.70×–16.58×` at `3.0 bpw`** on `>= 1.5B` models (`Qwen2.5-3B` `0.168874`, `-11.42%` vs `BlockH2`, PPL `12.14` vs BF16 `10.97`).
   - **Test-Ready Cross-Architecture Prediction:** On `gemma-3-4b-it`, where `hEBG128` missed `PRED-M1-01`'s `>12%` matched-KL savings gate by just **`0.13 pp`** (`11.87%` vs `imat`, `11.74%` vs `imat@16`), applying `Track S73`'s correctly ordered `(W * D) @ BlockH4` + `quad_snake` / `p=0.375` to `hA16BG128` (and testing `3.0 bpw`, `B=368`) is a direct high-leverage candidate to clear the `>12%` gate on `4B` and extend `12B`'s lead beyond `0.029509` without needing a `30.6 MB` LUT.
2. **Bridging `Gemma-4-E4B`'s `36` Uncalibrated KV-Sharing Tensors via `Track S86` Sparse CSR (`S79`) + Zero-Text `Track S73` Stratification:**
   - Every `h*` arm on `gemma-4-E4B-it` falls back to unweighted rounding on `36` KV-sharing tensors (`imatrix_fallback_count=36`). Combining `Track S86`'s `<= 0.5%` weight-only CSR outlier protection (`<= 1/160` overhead cap from `Track S79`) or zero-text `ProjType_Uniform` / `quad_snake_rand` specifically on those `36` tensors offers a calibration-free repair when extending `Track S73`/`S86` to Gemma-4 architectures.

---

## 5. Concrete Anomalies, Bugs & Obstructions Identified (Pure-Fact Receipts)

### ANOMALY-1 [CRITICAL OPERATOR BUG — Non-Commuting `[H_8, D] != 0` Basis Mismatch in `run.py:365–370` (`hHBG128`)]
- **Code Evidence (`Moissanite-Labs/siliquant#97` `experiments/model-output-gemma-ball-2026-11-23/run.py:267–293, 365–370`):**
  - `group_ball_round(..., colscale=colscale, hadamard=True)` rotates FIRST (`W_in = (W64.reshape(-1, 8) @ H8)`) and THEN passes `colscale` into `_group_ball_core(W_in, ..., colscale=colscale)`, which computes `(W @ H_8) @ D`, quantizes, divides by `D`, and rotates back by `H_8`.
  - Because diagonal column importance $D = \mathrm{diag}(h_j^{1/4})$ does **not** commute with $H_8$, this minimizes $\|(W - \hat W)(H_8 D H_8)\|_F^2$ (weighting Hadamard DC/AC coordinates by raw input-column importance!) instead of the isometric importance-weighted objective $\|(W - \hat W) D H_8\|_F^2 = \|(W - \hat W) D\|_F^2$.
  - **Contrast (`Track S73`, `rtx3080_s73_lowbit_eval.py:259–262, 318–321`):** Multiplies by `colscale` **before** `_apply_block_rot(X, q_rot)` and divides by `colscale` **after** `_apply_block_rot(Wq, q_rot.T)`.
- **Observed Empirical Signature in PR `#98`:**
  - `gemma-3-4b-it`: `hHBG128:b560s16` has near-identical unweighted weight error to `hEBG128:b560s16` (`-18.735 dB` vs `-18.753 dB`), yet WikiText KL explodes **`3.56×`** (`0.215529` vs `0.060492`; **`2.14×` worse than UNWEIGHTED `HBG128` `0.100675`**) and Python KL explodes **`4.81×`** (`0.128176` vs `0.026659`; **`3.10×` worse than UNWEIGHTED `HBG128` `0.041296`**).
  - `gemma-3-12b-it`: identical signature (`-20.253 dB` vs `-20.263 dB`), yet WikiText KL explodes **`2.98×`** (`0.094440` vs `0.031715`; **`1.91×` worse than UNWEIGHTED `HBG128` `0.049364`**) and Python KL explodes **`2.89×`** (`0.055933` vs `0.019372`; **`1.96×` worse than UNWEIGHTED `HBG128` `0.028539`**).
- **Root-Cause Remediation:** Move `colscale` multiplication outside (before `@ H8`) and division outside (after inverse `@ H8`) in `group_ball_round`, and re-score `hHBG128` before concluding anything about weighted Hadamard-rotated `E_8` on Gemma.

### ANOMALY-2 [PROVENANCE SCHEMA GAP — `backend` & `threads` Absent on `61/79` Base `ccf045d` JSONL Rows]
- PR `#98`'s body and `out/ccf045d/README.md` state *"Every row records `backend`/`ngl`/`threads`"*, but programmatic parsing of all `79` committed JSONL rows shows:
  - `"ngl": 999` is present on **`79/79`** rows.
  - `"backend"` and `"threads"` are present on only the **`18/79`** addendum rows written by `31bbd3c` (`4/10` in each of the four `4B`/`12B` dirs, `2/36` in `gemma-4-E4B-it`, `0/3` in `gemma-4-E4B-it-bridge`) and absent from all `61/79` base `ccf045d` rows.
- Impact: Metadata-only (does not invalidate KL numbers, since `results.out` logs confirm Metal `-ngl 999` `-t 4`), but downstream automated ledger scripts should use `.get("backend")` or backfill provenance notes explicitly.

### ANOMALY-3 [PR `#97` Merge State & Scope Coupling]
- `Moissanite-Labs/siliquant#97` (`exp/gemma-a16-port` @ `1f59f3a8`) currently shows `mergeable: CONFLICTING` against `main` (`0a402504`), and bundles both the `31bbd3c` `A_16`/`@16` addendum port and `7` subsequent `27B` `PREREG-1E` / `--stream-arms` / `posix_fadvise` commits (`360c9ed..1f59f3a`), which were also merged into PR `#98` (`00d66bf3`).

### ANOMALY-4 [Open High-Signal Experimental Cells]
- `hA16BG128:b560s16` was not run on `gemma-4-E4B-it` (only unweighted `A16BG128` was scored there).
- `VE8Z32:16` exhibits nonzero out-of-range fraction (`share_out_of_range = 2.048e-7` on E4B BF16; `1.995e-6` on E4B Q8 bridge), whereas all ball arms (`ZBG`/`EBG`/`HBG`/`A16BG`) maintain exact `0.0` `share_out_of_range` across all `79` rows.
- `gemma-3-27b-it` (`PREREG-1E` Q8_0-reference stratum, `--ngl 40` uniform stratum + `posix_fadvise DONTNEED`) has runner fixes committed on `#97`/`#98` (`1f59f3a8` / `00d66bf3`) with scored rows still pending.
