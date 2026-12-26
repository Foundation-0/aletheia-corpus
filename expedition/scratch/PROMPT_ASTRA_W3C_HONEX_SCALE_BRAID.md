You are running `GPT 6.3 Astra` (`ultra` effort) on **Wave 3C: Scaling & Braiding Stress Test — `Hone-X v2 × E8-15` (`Hone-XE`) vs Equal-Byte RoPE Transformer on Longer-Context Text, Code & Multi-Key Scaling Walls (ZERO Lean Builds)**.

CONTEXT ON DISK (READ-ONLY SOURCES — DO NOT MODIFY):
- Wave 2C Strike 1 (`[REDACTED_SECRET:unix_home_path]/Projects/astra-w2c-honex-v2`, commit `fddb18ec71`, `120/120 []` Lean `4.36.0`) proved `Hone-X v2` (`52 B` associative monoid state + 3-group acyclic ternary refinement) hits `100%` raw 4-key recall (`L=16..1024`), `100%` raw $S_5$ bijection (`L=16..4096`, `3/3` seeds), `100%` step-3 settling, beats RoPE on Tiny Shakespeare (`2.733` vs `2.808` at `80K`; widening to `2.682` vs `2.761` at `162K`), and runs `39.41×` faster at matched INT8 / `22.64×` faster at matched FP32 at `L=4096`!
- Wave 1A + 2B (`[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-pcwsc` + `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2b-silikernels`) proved `E8-15` (`~1.91 bpw`) + AVX-512 VNNI hits `13.1 GB/s` cold DRAM bandwidth.

SCIENTIFIC QUESTION (HONEST FALSIFICATION + `SOP-22b` BRAID):
**Where does `Hone-X v2` scale cleanly, and where does it hit a real wall?**
Test this rigorously on CPU (`CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` peak RSS, NO `lake build` — do NOT contend on `/tmp/astra_lean_pool.lock`!) inside a fresh local workspace `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3c-honex-scale` (local git repo; zero push/PR, zero new GitHub repo):

1. **Long-Context Real Language & Code Modeling Shootout (`T=128..256`, `~300K–500K` params, matched compute & equal total model bytes):**
   - Compare **multi-layer `Hone-X v2` (stacking `2–4` associative semidirect-product layers / multi-head keyed wire banks)** vs **matched-param & matched-byte RoPE Transformer** on:
     - (a) **Tiny Shakespeare** at longer context **`T=128`** (not just `T=32`! Check whether the `-0.079 BPB` lead grows, holds, or reverses when RoPE gets `4×` longer attention span!!),
     - (b) **Structured Source Code** (use pure local Python/C files from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w2c-honex-v2` + stdlib `.py` files with strictly disjoint file-level train/val/test split — zero external downloads needed!) where long-range identifier recall & nested brackets genuinely matter!
   - Also run the **stationary ablation** at `T=128` (does the dynamic associative state *strictly beat* stationary `Hone-X` on longer-context text & code once `T=128`, or does stationary still tie on prose?).
2. **Adversarial Capacity Wall Map (`K = 4, 8, 16, 32` keys & `Dyck-2` depth `4..16`):**
   - Push `Hone-X v2`'s fixed-size keyed table (`K_slots` slots) past capacity (`K_query > K_slots`) and measure exact degradation vs RoPE Transformer (`L=16..1024`), explicitly locating the **capacity-vs-state-byte Pareto frontier** (state bytes vs max exact recall keys `K*`)!
3. **`SOP-22b` Braid: `Hone-X v2 × E8-15` (`Hone-XE`) Equal-Byte Compression & C11 Decode:**
   - Compress the trained `~300K–500K` `Hone-X v2` dense/readout weights using `E8-15` (`~1.91 bpw`) + ternary refinement weights, and measure:
     - Held-out BPB before vs after `E8-15` (and vs `INT8` and `INT2` at equal total model bytes — honest check for **destructive interference** between `Hone-X` ternary blocks and `E8-15` outer projections!),
     - C11 `-O3 -march=native` single-thread & multi-thread `tok/s` at `L=16..4096` (with UBSan clean + exact C/Python parity checks) comparing equal-byte `Hone-XE` vs `INT8 RoPE`!

STRICT VERIFICATION & RULES:
- **ZERO `lake build` / Lean invocations** (do not touch `/tmp/astra_lean_pool.lock`).
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` peak RSS (measure and report exact peak RSS!), `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`) on verification suite, zero bare `assert`s, UBSan clean on C11, R5 negative controls, zero pushes/PRs/new repos.
- Report **EVERY** failure mode or scaling wall honestly (Law 4 — if RoPE beats `Hone-X v2` at `T=128` prose/code or when `K > K_slots`, or if `E8-15` causes destructive interference on BPB, state it prominently!).
- Write detailed `RESULTS.md` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3c-honex-scale/` and compact **`<=35L`** executive receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3C_HONEX_SCALE_DEC11.md` with exact BPB tables (`T=128` Shakespeare + Code, RoPE vs dynamic v2 vs stationary v2 vs `Hone-XE`), exact capacity-wall table (`K=4..32`), C11 `tok/s` & exact model-byte footprint, Law-4 caveats, and SHA-256 hashes.
