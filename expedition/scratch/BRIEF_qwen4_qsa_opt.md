# Brief: PI Insight Cave-Expedition (`SOP-12` Auto-Dispatch) — Synthesizing & Upgrading `Qwen4-35B-A3B`'s QSA (Qwen Sparse Attention) MQA Indexer With Our Tech

## PI Insight
*"lets also look at their qwen sparse attention system. their mqa indexer can be improved/synthesized with our tech"*

## Hard Guardrails (`SOP-12`, `Law 2`, `Law 2b`, `Law 3`, `Law 4`, `Law 5`, `H4`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **HARD `H4` ZERO-CLAUDE RULE:** Zero Claude anywhere!
- **STRICT `WEIGHTS=0` LOCALLY, CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO bare `assert`s, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`).**
- **STRICT ZERO-PEEKING SELECTION:** Select hyperparams ONLY on primary seeds (`0..4`), evaluate ONCE on held-out blind (`10..14`) and fresh blind (`20..24`). Report ALL honest kills/trade-offs!
- **SOP-12 Disk Capture:** Append preregistered card `EXP-SILIQWEN4-QSA-INDEXER` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration Amendment + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`!

## Exact Research & Experimental Plan
1. **Exact Live Inspection of `Qwen/Qwen4-35B-A3B`'s Actual QSA + MQA Indexer (`WEIGHTS=0`!):**
   - Inspect `$HOME/Projects/expedition/scratch/qwen4_meta/` (`config.json`, `model.safetensors.index.json`) + HF `README.md` / `transformers` / `Qwen4` modeling PRs via `tools/tavily_client.py` (never print keys!) to get the **EXACT** `QSA` MQA indexer architecture:
     - Exact tensor names, shapes, head count, head dim, `indexer_top_k`, activation (`ReLU`/`SwiGLU`/weight scaling), RoPE handling, FP8/BF16 cache format, and exact bytes/token of BOTH the `10` QSA KV caches AND the `10` MQA indexer key caches across `32K / 64K / 128K / 256K` context!
   - Inspect our own repos (`Moissanite-Labs/siliqwen`, `silikernels`, `holoemit`, `siliquant`) for any existing sparse-attention / indexer / `Cataglyphis` / `Hodge-Curl` / `DetReduce` hooks we can synthesize cleanly!

2. **Live `$0` CPU Controlled Benchmark (`scratch/probe_qwen4_qsa_indexer.py`, `15` seeds: `0..4` primary → `10..14` & `20..24` blind):**
   Reproduce `Qwen4`'s exact MQA Lightning Indexer scoring formula at long context (`T = 1024..4096` synthetic multi-needle + distractor-cluster + topic-shift trajectories) and benchmark **6 arms** (measuring Top-`K` needle recall, exact Top-`K` set flip rate under split/batch permutations, indexer key VRAM bytes/tok, and indexer FLOPs/HBM scan reduction!):
   - **(Q0) Standard QSA MQA Indexer (FP32/BF16 reference & naive INT4/FP8 scalar):** Baseline recall, VRAM bytes/tok, and exact Top-`K` boundary flip rate under FP16/BF16 split-K drift!
   - **(Q1) + `DetReduce-Core` Fix A (`Q_safe` `int64` `0`-ULP Indexer Scoring):** Test whether Fix A eliminates `100%` of batch-/split-K Top-`K` boundary flips (`1/20` unique Top-`K` sets vs naive `>1` flips!) with zero recall loss!
   - **(Q2) + `T3` `D₄`/`E₈ + H64` Lattice-Quantized MQA Indexer Keys (`2.0 bpw` & `4.0 bpw`, `D³=0`):** Compare `2.0 bpw` `D₄+H64` vs `2.0/4.0 bpw` scalar `ℤ¹` on Top-`K` recall, attention-output error (`L2`/KL), AND exact `8 GiB` VRAM max-context expansion (`64K → 128K/256K` on `B2 Pro`!)!
   - **(Q3) + `D³` Query-Jerk Adaptive Indexer Caching (`M₃`/`||Δ³q_t||` Triggered Refresh):** Re-run full `O(T)` MQA scan ONLY when `D³` query-jerk fires a topic/reasoning shift (or periodic stride), reusing + incrementally appending recent tokens on smooth decode steps! Compare **`D¹` vs `D²` vs `D³` vs fixed stride** at iso-scan-budget (`2×–5×` fewer full `O(T)` scans!) on recall & attention error!
   - **(Q4) + `Cataglyphis` `S¹/T^k` `O(1)` Ring Summary + `P429` Snowflake `β=0.55` / Asymmetric Distractor Rejection (Zero-Retrain vs Tiny Calibration):** Test honestly whether non-Euclidean / Snowflake / `Cataglyphis` summary features help zero-shot on pretrained MQA weights OR require tiny Brev calibration (report honest kill if zero-shot hurts pretrained MQA dot products!).
   - **(Q5) Full Drop-In Zero-Retrain Synthesis (`Q1 + Q2 + Q3`):** Exact zero-retrain drop-in upgrade for `SiliQwen-4 B2 Pro` — quantify combined `0`-ULP Top-`K` stability + `2–4×` indexer VRAM reduction (new max context on `8 GiB`!) + `2–4×` indexer scan speedup at `<1%` attention error!

3. **Deliverables & Hygiene Gate:**
   - Script: `$HOME/Projects/expedition/scratch/probe_qwen4_qsa_indexer.py` (`3x -I` bit-exact, `0` bare `assert`s, `15` seeds).
   - Report: `$HOME/Projects/expedition/scratch/QWEN4_QSA_INDEXER_SYNTHESIS.md` (exact `Qwen4` QSA MQA anatomy, `Q0..Q5` blind verdicts, honest zero-retrain vs tiny-cal split, updated `B2 Pro` max context & speed KPIs, and clean `.slqw v4` integration spec!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/QWEN4_QSA_INDEXER_SYNTHESIS.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, exact `Q0..Q5` blind verdicts, and updated `B2 Pro` max-context/speed gain, then call `swarm_wait`.
