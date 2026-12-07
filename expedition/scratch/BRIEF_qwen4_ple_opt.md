# Brief: PI Insight Cave-Expedition (`SOP-12` Auto-Dispatch) — Optimizing `Qwen4-35B-A3B`'s `38.15 GiB` Per-Layer Embedding (`PLE`) Lookup Table

## PI Directive & Insight
*"B2 pro is definitely the way to go. definitely interesting in exploring the sililoop application. btw the qwen4 lookup table seems inefficient and likely is a good optimization target"*

## Hard Guardrails (`SOP-12`, `Law 2`, `Law 2b`, `Law 3`, `Law 4`, `Law 5`, `H4`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **HARD `H4` ZERO-CLAUDE RULE:** Zero Claude anywhere!
- **STRICT `WEIGHTS=0` LOCALLY, CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO bare `assert`s, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`).**
- **STRICT ZERO-PEEKING SELECTION:** Select hyperparams ONLY on primary seeds (`0..4`), evaluate ONCE on held-out blind (`10..14`) and fresh blind (`20..24`). Report honest failure modes (e.g., if real PLE has high cross-layer rank, automatic fallback to frequency-tiered + lattice + token-major!).
- **SOP-12 Disk Capture:** Append preregistered card `EXP-SILIQWEN4-PLE-OPT` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration Amendment + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`!

## Exact Research & Experimental Plan
1. **Exact Integer (`int`/`fractions.Fraction`) Anatomy of `Qwen/Qwen4-35B-A3B`'s `38.15 GiB` PLE Table:**
   - Read `$HOME/Projects/expedition/scratch/qwen4_meta/` & `qwen4_8gb_budget_verified.json` (already fetched — `WEIGHTS=0`!) to extract EVERY PLE tensor name, exact shape `(V, d_ple)` across all `40` layers, projection matrices (`ple_proj` / `per_layer_model_projection` / norms), exact `GL(d_ple)` gauge symmetry DOFs (`262k`!), and exact memory-access geometry:
     - **Layout Inefficiency Proof:** Layer-major `[L, V, d]` causes `40` separate random 4KB-page/TLB misses per token (`40 × 64B..512B` scattered DRAM bursts + `40` PCIe transfers if unbatched!) vs **Token-Major `[V, L, d]` contiguous packing** (`1` single contiguous cache-line burst per token!).
     - **Exact GPU Hot-Vocab Cache Math:** Compute exact byte sizes for keeping **Top-`8K` / `16K` / `32K` Zipf-hot tokens** directly inside GPU VRAM (at `BF16`, `INT8`, `4-bit E₈`, `2-bit D₄`) — proving `>90–95%` of token lookups can stay **100% ON-GPU (`<100–250 MB` VRAM, ZERO CPU→GPU PCIe latency!)**!
2. **Live `$0` CPU Controlled Benchmark (`scratch/probe_qwen4_ple_opt.py`, `15` seeds: `0..4` primary → `10..14` & `20..24` blind):**
   Test **5 PLE Compression Operators** under BOTH **(A) Correlated/Smooth Cross-Layer PLE Regime** AND **(B) High-Rank Uncorrelated Adversarial PLE Regime** (honest kill-gate stress test so we don't assume cross-layer low-rank before seeing Brev's live SVD spectrum!):
   - **(P0) Naive Baseline:** Uniform `INT8` (`19.07 GiB` equivalent) & Uniform `ℤ¹` `4-bit` / `2-bit` (no gauge whitening, no Zipf tiering).
   - **(P1) `GL(d)` Gauge-Whitened (`T2` `Δf₀ < 1e-13` exact invariance!) + `D₄`/`E₈ + H64` (`T3` `D³=0`) Lattice PLE:** Exact `Δf₀` verification + `wMSE`/logit error at `2.0 / 4.0 bpw`!
   - **(P2) Cross-Layer SVD/Tucker Low-Rank (`U_tok @ V_layer`) + `D₄`/`E₈` Residual Coding:** Measure massive compression gain in Regime A AND honest degradation / kill threshold in Regime B (high-rank adversarial)!
   - **(P3) Zipf Frequency-Tiered + Token-Major `[V, L, d]` + Hot-`16K` On-GPU Cache (`4-bit E₈` hot / `2-bit D₄` warm / `1.5-bit` tail):** Measure **frequency-weighted expected logit/NLL error** (what users actually experience!) AND total VRAM/RAM/Disk footprint AND PCIe transfer cut (`>92%` PCIe bytes eliminated)!
   - **(P4) Combined `GL(d)`-Whitened + Zipf-Tiered + Adaptive Low-Rank/Lattice Hybrid (`B2 Pro + PLE-Opt`):** Automatically blends `P1 + P2 + P3` gated by measured cross-layer SVD singular-value decay!
3. **Turnkey Brev `sm_120` 3-Minute Live PLE Diagnostic Script (`diagnose_real_qwen4_ple.py` spec):**
   - Specify exact `<3 min` Brev diagnostic that inspects REAL `Qwen/Qwen4-35B-A3B` PLE tensors (`singular value spectrum` across `40` layers, `Δ³e_l` depth-jerk energy, Zipf token norm distribution, `GL(d)` condition number `κ`) and auto-selects the mathematically optimal `P1`/`P3`/`P4` codec with zero guesswork!
4. **Deliverables & Hygiene Gate:**
   - Script: `$HOME/Projects/expedition/scratch/probe_qwen4_ple_opt.py` (`3x -I` bit-exact, `0` bare `assert`s, `15` seeds).
   - Report: `$HOME/Projects/expedition/scratch/QWEN4_PLE_OPTIMIZATION_EXPEDITION.md` (with exact `B2 Pro + PLE-Opt` updated KPIs: VRAM, Host RAM drop from `12.56 GiB` down to `~5–7 GiB`, disk drop, zero-PCIe hit rate, and honest Regime-A vs Regime-B verdicts!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/QWEN4_PLE_OPTIMIZATION_EXPEDITION.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, exact `P0..P4` blind verdicts across Regime A & B, and updated `B2 Pro + PLE-Opt` RAM/VRAM/PCIe KPIs, then call `swarm_wait`.
