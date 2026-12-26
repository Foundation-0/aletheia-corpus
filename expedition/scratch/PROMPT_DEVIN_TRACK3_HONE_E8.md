# [FRONTIER_SCIENCE] Track 3 (`EXP-LPI21-HONE-E8-SCALE3-1` — `LPI-21` Priority One): `Hone-0` Scale-3 $E_8$ Lattice Quantization (`2.0 bpw`, `29.6 MiB` L3-Resident) + `T >= 8192` Woodbury vs KV-Eviction Null

You are a frontier ML/kernel-engineering & exact-verification peer (`devin` `fusion` = `gpt-6-2-astra` + `swe-2-1`) working on **`Moissanite-Labs/hone`** (PI's #2 MOST WANTED frontier track and `LPI-21` Priority One!).

## Guardrails (`H4`, `K-06`, `WEIGHTS=0`, `PRIV=0`, `SOP-11b`)
- `H4`: ZERO Claude anywhere.
- `K-06` RAM/GPU hygiene: Local host has `~2.6 GiB` free RAM and NO local multi-GB GPU loads — run Stage-1 strictly with `CUDA_VISIBLE_DEVICES=""` lightweight CPU/C11/exact-$\mathbb{Q}$ (`< 1 GiB` RAM) and prepare the ready-to-launch **Stage-2 Hugging Face Jobs (`H200` / `rtx-pro-6000`, hard budget `< $5`)** script! Do NOT launch an unbounded GPU job without a hard wall-clock/cost guard.
- `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` and git repos.
- `PRIV=0` (zero private repo mentions, zero secrets, zero host paths in repo code).
- Zero bare `assert`s; pass `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Step 1: Audit Existing `Hone-0` & `TriadFusionCert.lean` Assets
Inspect the existing `Hone` repositories and logs to build directly ON TOP of our existing `Hone-0` work (per PI directive: enhance our existing work, do NOT start from scratch!):
- Check `[REDACTED_SECRET:unix_home_path]/Projects/hone-engine/`, `[REDACTED_SECRET:unix_home_path]/Projects/hone-c11-port/`, `[REDACTED_SECRET:unix_home_path]/Projects/hone-v3/`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3c-honex-scale/`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2c-honex-v2/`, and locate `TriadFusionCert.lean` (`rg -l "TriadFusionCert\|51.61\|29.6"` across `[REDACTED_SECRET:unix_home_path]/Projects/hone*` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/`).
- Identify the exact active branch/remote of `Moissanite-Labs/hone` (and check open PRs/branches per `SOP-9`).

## Step 2: Stage-1 Exact-$\mathbb{Q}$ & Native C11/Python Verification (`$0` CPU)
Build in an isolated working folder `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_scale3/` (or clean feature branch of `Moissanite-Labs/hone` once remote/branch state is verified):
1. **Exact $E_8$ Lattice Quantizer (`2.0 bpw` = 16 bits per 8-dim block, Conway–Sloane Nearest-Point Algorithm):**
   - Implement BOTH:
     (a) **Zero-shared-code exact-$\mathbb{Q}$ Python oracle** (`fractions.Fraction` / scaled `int`) verifying the Conway–Sloane $E_8 = D_8 \cup (D_8 + \frac{1}{2}\mathbf{1})$ nearest-lattice-point decoder (`240` minimal vectors / exact Voronoi-cell optimality check on 10,000 exact test vectors + exact quantization MSE ratio vs scalar `1.67 bpw` ternary $\{-1,0,+1\}$ and `2.0 bpw` uniform 4-level INT2!).
     (b) **High-speed C11 / AVX2 / VNNI-compatible $E_8$ codebook-packed GEMV kernel** (`e8_gemv.c`, compiled with `-O3 -march=native` AND verified under `-fsanitize=address,undefined` C11 ASan/UBSan!) verifying:
       - Exact `2.0 bpw` memory footprint (`<= 29.6 MiB` for Scale-3 parameter count — fits strictly inside L3 cache!)
       - Exact MSE reduction vs `1.67 bpw` ternary (`TriadFusionCert.lean` predicted `-51.61%` MSE reduction — measure exact Gaussian + real-layer-like heavy-tailed/outlier + Hadamard-rotated MSE!)
       - Real CPU throughput (tok/s, GB/s) and RAPL energy (`J/tok` if `/sys/class/powercap/intel-rapl` is readable, else explicit honest unavailability tag!).
2. **`T >= 8192` Woodbury Rank-$k$ State Update vs KV-Eviction Matched Null + 4-Patch Composition:**
   - Implement a controlled, deterministic Stage-1 synthetic associative-recall / long-range needle-in-haystack benchmark at $T \in \{2048, 4096, 8192, 16384\}$ comparing:
     - `Hone-0` $E_8$-quantized + Woodbury persistent state (with 4-patch composition)
     - Matched-memory **KV-eviction null** (sliding window + H2O/heavy-hitter eviction at equal byte budget!)
     - Matched-bit **1.67 bpw ternary baseline**
     - **Shuffled-key / scrambled-state null** (Law-3 / `SOP-25` quotient-safe null!).
   - Report exact perplexity/NLL/recall deltas, exact MSE cut, latency scaling $O(1)$ vs $O(T)$, and whether Stage-1 kill gates **PASS** or **FALSIFY**!
3. **Stage-2 Hugging Face Jobs GPU Training & Eval Script (READY-TO-RUN, `< $5` Cap):**
   - Write a self-contained, single-command HF Jobs script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_scale3/hf_stage2_hone_e8_scale3.py` + `launch_hf_stage2.sh` (`--flavor rtx-pro-6000` or `h200`, `--timeout 45m`, hard cost cap `< $4.00`, NVML energy telemetry `nvml_avg_power_w` / `energy_j_per_tok` / `energy_wh_run` per `SOP-13`, saving full JSON metrics + Stage-2 verdict, **dry-run verified locally** so coordinator can approve/fire immediately upon Stage-1 PASS!).

## Step 3: Output & Receipt
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_scale3/FINDINGS.md` with exact numbers, C11 ASan/UBSan + `3x -I` receipts, `TriadFusionCert` comparison, Stage-1 kill-gate verdict, and exact HF Jobs launch command + estimated cost.
- Write a compact <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_hone_e8_receipt.txt`.
