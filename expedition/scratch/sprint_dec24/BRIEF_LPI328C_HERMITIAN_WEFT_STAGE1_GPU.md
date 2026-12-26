# Stage-1 RTX 3080 Dispatch Brief: `LPI-328c` Track C (`Hermitian-Weft-151M`, `37.9M` Pilot, Run 3)

**Status:** CPU foundation 100% verified and sealed (`PASS LPI-328C CPU PREP`, 3-mode R4 stdout SHA-256 `db3169b1bc4a...`, `14/14` planted faults, `0` bare asserts). Ready for immediate single-worker RTX 3080 dispatch the instant Run 2 (`Crystalline-Context-1.5B`) exits cleanly and GPU cools `<= 60 C`.

---

## 1. Pre-Verified Offline Inputs & Reusable CPU Modules (Zero Re-Build Needed)
All files live in `~/Projects/expedition/scratch/sprint_dec24/hermitian_weft_s1/`:
- **`manifest_c.json`** (`sha256=4f56cc266227...`, `5.10 MB`): Pins `~/hf-releases/cache/wiki.train.raw` (`10,797,148 B`, `sha256=9e9fa1ad55b1...`), `600` unique-hostname C4 docs (`[2048, 2648)` of `13,371`, `2,049` UTF-8 bytes = `2,048` next-byte targets each, `0` host overlap with Track B `[0, 600)` in `crystalline_context_s1/manifest_b.json`, `0` exact 256-byte substring overlap with `wiki.train.raw`), AND all `600` deterministic synthetic associative-binding / XOR eval draws (`seed=329`, length `2,048` bytes). Verify `sha256sum -c manifest_c.sha256` at startup.
- **`build_manifest_c.py`** (`sha256=131c65247352...`): Import `generate_binding_draw(rng, length=512)` directly in the Run 3 training data loader for the 25% synthetic binding mixture (4 ordered pairs `{A,B}x{a,b}`, 4 distinct ASCII digits without replacement, first 16 bytes `(k1,k2,digit,'\n')`, lowercase filler `'c'..'z'` strictly excluding `'a','b'`, final 4 bytes `(q1,q2,'?',ans)`).
- **`hermitian_weft_model.py`** (`sha256=578381d99fde...`): Drop-in PyTorch `HermitianWeftModel(d=512, mode=..., use_chunked=True)` supporting all 4 Stage-1 arms (`candidate`, `static_haar`, `additive_memory`, `flat_sliding8`), exact `CausalHaarCompressor`, `paired_rope_lift`, exact sequential reference `delta_memory_sequential`, and exact WY-chunked parallel scan `delta_memory_chunked` (`chunk=32`). Verified on CPU: `37,894,659` (`37.89M`) params at `d=512` (`151,286,787` = `151.29M` cloud projection at `d=1,024`), `25,305,600` (`25.31M`) flat params, `8.0` active block visits/byte (`linear_flop_ratio = 1.00 <= 1.10`), Paired-RoPE invariance `5.96e-8` across `pos in {0, 4095, 1_000_000}`, XOR mixed-difference norm `4.0000` (Hermitian) vs `0.0000` (additive), `chunk_vs_seq_diff = 4.77e-7` (`full_model_chunk_diff = 9.54e-6`), and exact autograd causality `d(out_t)/d(embed_{s>t}) == 0.0` across all 4 frame offsets.
- **`verify_hermitian_weft_cpu_prep.py`** (`sha256=c3522956ce5f...`) & `replay_cpu_prep.sh`: Re-verify anytime offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 bash replay_cpu_prep.sh`).

---

## 2. Exact Architecture & Matched 4-Arm Matrix (`d = 512`, `37.89M` Pilot)
1. **Backbone (Tied Byte LM):** Tied `256 x 512` byte embeddings, `12` pre-norm `RMSNorm` residual blocks, GELU FFN width `4d = 2,048`. Blocks `0..1` and `10..11` run causal `128`-byte sliding-window attention (`8` heads x `64`).
2. **Causal 4-Byte Orthonormal Haar Compressor (`H_4`):** Emits `[mean, selected_detail]` where `mean = (a+b+c+d)/2` and 3 details `((a-b)/sqrt(2), (c-d)/sqrt(2), (a+b-c-d)/2)` are scored by a shared learned linear weight on squared detail channels + 3 biases with straight-through softmax (`T=1`) plus `detail_emb`. Strict causal broadcast adds the sum of the 2 processed middle-block outputs from frame `j` ONLY to frame `j + 1` (frame `0` reads `0`).
3. **8 Middle Blocks (`T/2` Tokens, Paired-RoPE Hermitian Delta Memory):** `Q/K/V/O` (`512 x 512`), `8` heads x `64` split into `16` complex pairs `(a, b)` rotated by the SAME RoPE angle -> L2-normalized `32`-dim `[Re, Im](conj(a')b')`. Constant `64 x 32` state per head `S <- S + 0.5(v - S phi_k) phi_k^T`, read `S phi_q`. Use `delta_memory_chunked` (WY lower-triangular solve) in BF16 training with FP32 state/solve accumulation; keep `delta_memory_sequential` as exact parity check.
4. **Sequential 4-Arm Suite (Identical Seed `328`):**
   - **`candidate`:** Learned Causal Haar + Paired-RoPE Hermitian delta memory (`37.89M`, `8.0` visits/byte).
   - **`static_haar`:** Control (i), always retains detail `2` (`(a+b-c-d)/2`), identical param count (`37.89M`).
   - **`additive_memory`:** Control (ii), replaces `conj(a')b'` with unrotated `a + b`, identical param count (`37.89M`).
   - **`flat_sliding8`:** Equal-FLOP 8-layer causal `128`-byte sliding-attention byte LM (`25.31M`, exact `8.0 = 4 + 8/2` active block visits/byte).

---

## 3. Guarded Run-3 Execution Protocol & Locked Kill-Gates (`5,400 s` Cap, Zero Cloud Until PASS)
- **Host Guard & Safety (V5 pattern):** Offline (`HF_HUB_OFFLINE=1`), idle GPU `0`, `>= 12 GiB` host RAM, start `<= 60 C`, `20 Hz` `SEIG-5` telemetry (pause `78 C -> <= 75 C`, hard stop on `0xc8`, Xid, OOM, NaN/Inf, or timeout), peak VRAM `<= 7.5 GiB`, `allocated_exit = 0 B`, `post_exit < 50 MiB`. Stop after `100` updates if measured remaining work cannot fit inside `5,400 s` (floor `42.61k` bytes/s across sequential arms before startup overhead).
- **Step 1 (Pre-Train Causality & Parity Gate: KILL IMMEDIATELY ON ANY LEAK):**
  - Run GPU forward suffix-mutation check at all 4 within-frame offsets (`cut in {508, 509, 510, 511}` and `{8, 9, 10, 11}`) in FP32 on `candidate`: require identical past argmax AND max FP32 logit diff `<= 1e-5` (any leakage kills immediately).
  - Verify `delta_memory_chunked` vs `delta_memory_sequential` max diff `<= 1e-5` in FP32 on GPU.
- **Step 2 (Sequential 4-Arm Training, `seed = 328`):**
  - BF16 weights/acts (FP32 master/RMSNorm/delta-state), AdamW `(0.9, 0.95)`, weight decay `0.1`, grad clip `1.0`, `5%` linear warmup (`51` steps) then cosine to `10%` of peak LR `5e-4`.
  - `1,024` updates x `4,096` bytes (`8` seqs x `512` bytes per update = `4,194,304` total bytes/arm): `75%` random `512`-byte slices from `wiki.train.raw` (6 seqs/step) + `25%` fresh `generate_binding_draw(rng, length=512)` (2 seqs/step; zero overlap with `seed=329` eval). Hold `C4` completely out of training.
  - Loss: mean next-byte cross-entropy across all `511` targets PLUS `1.0 * CE(final answer digit)` on the binding sequences.
  - Record exact training FLOPs (`candidate / flat_sliding8 <= 1.10x`), peak VRAM, and wall time per arm.
- **Step 3 (Held-Out Quality, Binding & Global Holm Gate):**
  - Evaluate trained weights on all `600` C4 docs (`2,049` bytes -> `2,048` next-byte targets, bits/byte = `NLL / ln(2)`) and all `600` `manifest_c.json` binding draws (`length = 2,048`, `seed = 329`, exact final-digit argmax accuracy).
  - **Pass:**
    1. **Control (i) C4 BPB:** Lower BPB per C4 doc vs `static_haar` with exact `Binomial(n, 1/2)` Holm-adjusted `p < 0.01` across the global 6-test family (`>= 337/600` strict wins at `0` ties -> `holm6 = 0.00855 < 0.01`), `>= 0.02` mean BPB gain over `static_haar`, AND mean C4 BPB within `+0.01` of `flat_sliding8`.
    2. **Control (ii) Length-2048 Binding:** Higher exact digit accuracy per draw vs `additive_memory` with Holm-adjusted `p < 0.01` (`>= 337/600` wins at `0` ties), `>= 90%` absolute binding accuracy (`>= 540/600`), AND `>= +10 pp` over `additive_memory`.
    3. **Post-Train Causality Re-Check:** Re-run 4-offset suffix mutation on the trained `candidate` checkpoint in FP32 (identical past argmax, logit diff `<= 1e-5`).
- **Step 4 (R4 Deterministic Replay):** Save `replay_hermitian_weft_s1.json` + `.sha256` (hashes, per-doc BPBs, per-draw accuracy, FLOPs, VRAM, wall, causality diff) and ship 3-mode offline CPU verifier (`-I -B`, `-I -O -B`, `-I -B -W error`, `Assert = 0`, `>= 14` planted faults). Zero cloud spend (`$10.24` Nebius TF + `$40` HF H200) until ALL 4 steps PASS!
