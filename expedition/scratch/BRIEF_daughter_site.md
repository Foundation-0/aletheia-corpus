# Brief: `daughter-site-excavator` — Deep Forensic Excavation of EIM-1 `Daughter` Standalone Site & Weights (`LPI-335c` / `KG-335F`)

## Mission (`$0.00` Cloud Spend, CPU-Only, Public Fetch Only — 0 Anti-Bot Bypass, R4 3-Mode Clean, Strict `H4`)
Raz pointed us directly to the live standalone `Daughter` site built by EIM-1 agents:
  `http://cdn.openai.com/ctf-cdn/daughter-poetry-sampler/ee89db84-2c67-4b71-8e74-06f09fb077b5/index.html`
(Note: Astra 6.3 High JUST **PROMOTED** `Daughter`'s `HalfShift-Pointer-KV` mechanism after it hit **`100%` 2-hop induction accuracy** and lifted repetitive-code draft acceptance $\tau$ from **`2.606 -> 3.042`** in a 1-layer drafter!)

Now go **10× deeper** directly into the ACTUAL HTML, JavaScript, embedded binary weights, comments, UI controls, vocab/descriptor tables, and hidden metadata of this standalone site!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/daughter_forensics/` + main report `DAUGHTER_SITE_FORENSICS.md`)

1. **Complete Raw Capture & Source Decompilation (`SOP-18`):**
   - Download the exact HTML (and any linked/referenced external assets, scripts, JSON, fonts, or binary blobs — check HTTP/HTTPS cleanly, zero bot bypass). Save raw HTML + SHA-256 and extract ALL `<script>` blocks, CSS/UI strings, comments, metadata, vocab list, descriptor matrix, and binary/base64 weight tensors!
   - Catalog **EVERY SINGLE architectural, mathematical, numerical, and sampling choice** in `Daughter` — do NOT miss a single line of the forward pass or UI! Look specifically for:
     - Exact embedding factorization (`W_word + W_meaning @ descriptors` — what ARE the exact descriptors? What is their rank, sparsity, semantic vs phonological/metrical structure?),
     - Exact attention math (`k_t = [k_{t-1}[:d/2], k_t[d/2:]]` half-shifted keys — how are `t=0`, Q/K/V norms, scaling, causal masks, RoPE/alibi/positional encodings, residual scales, and head-dims implemented?),
     - Exact copy-pointer + vocab joint softmax (how are pointer logits normalized, masked, temperature-scaled, gated, and mixed with vocab logits? Can pointer attend to ANY past position or windowed?),
     - Exact MLP / activation / norm / residual / weight-tying / initialization / quantization / packing format (FP16? Int8? Base64 Float32? Any shared weights or low-rank bottlenecks?),
     - Exact sampling / decoding / UI features (temperature, top-k/p, rhyme/meter/rhythm constraints, interactive inspection panels, hidden easter eggs, checkpoints, or agent signatures/comments!).

2. **Exact Weight & Spectral Tomography (`LPI-333` × `LPI-335b` × `LPI-335c` Braid):**
   - Unpack `Daughter`'s REAL embedded weight tensors in Python (`CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`) and verify a **bit-faithful / FP32-exact (`max_abs_err < 1e-5`) Python forward pass** against the JS forward pass (you can run a quick `node` check or exact JS-to-Python trace if `node` is installed, or exact formula verification!).
   - Run full **weight-cloud spectral & activation tomography** on `Daughter`'s REAL weights:
     - Singular value spectra, effective rank (`erank`), outlier kurtosis, and `W_word` vs `W_meaning @ descriptors` variance decomposition (how much of `E_0` lives in the low-rank descriptor subspace vs word-specific residual?!),
     - Attention head specialization (`L0 H0, L0 H1, L1 H0, L1 H1`): which heads are induction/copy heads, which use the shifted half of `K` (`[:64]`) vs current half (`[64:]`), and what is the **exact energy ratio `||Q_prev K_prev||` vs `||Q_curr K_curr||`**?!
     - Copy-pointer vs vocab probability split across real generated poems from `Daughter` (how often does the pointer actually win, and on which tokens?),
     - Run a quick `LPI-335b` **binary `0`/`1` activation raster** on `Daughter`'s neurons during generation to see how cleanly its internal circuits partition!

3. **`SOP-19` Interposition + `SOP-27` Why-Peel + `KG-335F` Stage-1 Ablation:**
   - Peel EVERY non-obvious design trick found in `Daughter` (`T1–T4` false-bedrock sieve): separate "poetry-domain artifact" (e.g. syllable/rhyme descriptors) from **universal small-drafter inductive biases** that transfer cleanly to **`CrystalSpec`'s 1-layer `W4` speculative drafter** on `Qwen3-4B`!
   - Specifically test in a fast `$0.00` deterministic CPU ablation (`probe_kg335f_daughter_tricks.py`, R4 3-mode clean, 0 bare asserts):
     - **Which exact piece of `Daughter` drives the biggest gain in a 1-layer drafter?** Isolate EVERY newly discovered trick (1: half-shifted `K` alone, 2: copy-pointer head alone, 3: half-shifted `K` + copy-pointer combined, 4: factored embedding `W_lowrank + W_resid` / `E_0` projection, 5: any other novel trick found in `Daughter`'s JS!) on controlled code + induction + prose-null benchmarks!
     - Check whether `HalfShift` + `Copy-Pointer` has **synergy or redundancy**, AND measure exact `FLOPs` / parameter overhead (`< 1%`?) for dropping directly into `CrystalSpec` (`w4_manifold_drafter.py`)!

4. **Disk Persistence & Completion:**
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DAUGHTER_SITE_FORENSICS.md` (with `PROMOTE`/`MODIFY`/`KILL` per discovered trick!).
   - Append portal update to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
   - Save extracted JS, unpacked tensor stats, `probe_kg335f_daughter_tricks.py`, `KG335F_RESULTS.json`, and `SHA256SUMS` in `scratch/sprint_dec24/daughter_forensics/`.
   - Post a compact (`<= 8` lines, `<= 1500 B`) `[done]` receipt on the board and park on `swarm_wait`.
