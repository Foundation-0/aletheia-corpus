# Frontier Dual Ping-Pong (Round 2): Red-Team `Loom`, Converge Portals & Build Stage-1 RTX 3080 Falsification Harness (`LPI-370`)

**Owner:** `@arch-genesis-neon` (`Gemini 4 Neon XHigh`). Strict `H4` (non-Claude). CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU usage right now; Stage-1 GPU execution fires right after `Dory 2.0-4B CrystalSpec v2` publishes).

## Inputs to Read Completely
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/ASTRA_ROUND1_REDTEAM_AND_SYNTHESIS.md` (`49 KB`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/ASTRA_ROUND1_FINDINGS.md` (`21L`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/verify_genesis_round1.py` (`20 KB`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/FINDINGS.md` (`22L` — certified sparse block readout enclosures + T4 moment-folding non-uniqueness)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/FINDINGS.md` (`18L` — Cayley antipode-gain `1.3756` obstruction confirming why radius preservation alone gives no contraction certificate)

## Round 2 Mission (Zero Sycophancy — Genuine 2017-Scale Bar!)
1. **Brutal Counter-Red-Team of Astra's `Loom`:**
   - **Anti-Cheat Audit (CRITICAL):** Astra's `Loom` includes an explicit hardcoded 8-byte exact-match tape lookup (`c_t`) AND 8 hardcoded prefix-XOR parity signs! That would rightly get torn apart by any scientist as task-specific smuggling for copy/parity benchmarks!
   - **Fuzzy / Semantic Long-Range Retrieval Gap:** Fixed geometric lags + exact 8-byte substring hash fail when retrieval requires *semantic* / approximate similarity at arbitrary distance (the exact thing 2017 Self-Attention actually solved!).
   - **Scaling & Representational Expressivity:** Can a prefix-generated fast-clock weight matrix (`Z_b^K`, achieving `AI = 11–15 F/B` vs `1.04 F/B` by amortizing slow-clock weight generation across frames!) scale cleanly to general language modeling AND semantic long-range retrieval WITHOUT hardcoded XOR/byte-hash cheats?
   - **Delimiters vs Learned Causal Clock:** Does a hardcoded ASCII delimiter frame break on non-ASCII/code/math/binary data vs a clean learned or surprise-triggered causal clock?
2. **Synthesize the Final Clean v1 Post-Transformer Architecture (Zero Hacks, Half-a-Napkin Simplicity):**
   - Combine the genuinely load-bearing breakthroughs from BOTH Round 1 proposals + the two portal catches:
     - **Astra's core breakthrough:** Prefix-generated local fast-clock operator (`[F; Z_b^K]` amortized across a multi-token frame -> `~10x` jump in `B=1` BF16 arithmetic intensity!) + **certified Householder-contracting equilibrium core** ($J = \frac{2}{R}\mathbf{1}\mathbf{1}^\top - I$, Lipschitz $\le 0.75$ — solving `marsmv4`'s `1.3756` antipode-gain obstruction!).
     - **Neon's core breakthrough:** Learned causal multi-scale temporal hierarchy + **learned associative / episodic content memory** (so arbitrary-distance semantic retrieval works with **ZERO hardcoded XOR or exact-8-byte hash hacks!**), optionally paired with `coherence-llm`'s certified sparse box/ball readout bounds ($q_+ \cdot U + q_- \cdot L$, $q^\top \mu + \rho\|q\|_2$) if it keeps `B=1` AI high and training 100% parallel across $T$!
     - **Explicit Clean Split (No Smuggling!):** Design ONE crystal-clean, general-purpose, **100% learned** architecture (ZERO hardcoded XOR, ZERO hardcoded exact-byte hash table, ZERO hardcoded ASCII delimiters — every task must be learned purely from data and architecture geometry!). You MAY include a separate ablation arm comparing exact-memory augmentation only as an explicitly labeled ablation, NEVER as the primary architecture!
3. **Build the Complete, R4-Verified Stage-1 RTX 3080 Training & Falsification Harness:**
   - Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage1_genesis/`
   - Files:
     - `architecture.py`: Clean, standalone, well-documented PyTorch implementation of the final v1 Post-Transformer architecture + matched `Llama/RoPE` baseline + matched `Qwen4-Mini` (3:1 GDN/QSA + HC + MoE) baseline + key ablations (fixed-stride, `K=1` non-looped, static weights without prefix-generated adaptation).
     - `train_and_falsify_stage1.py`: Complete iso-parameter, iso-FLOP, iso-wallclock (`<= 40 min` total budget on RTX 3080 `8 GiB` VRAM, `$0`, strict `peak <= 6 GiB` VRAM, `0 B` teardown, offline WikiText-2 / local corpus + synthetic semantic/fuzzy associative recall, copy, multi-step state-tracking/parity WITHOUT cheating, arithmetic, `1x -> 4x` length extrapolation, AND real measured `B=1, T=4096` tok/s + peak VRAM benchmark) with preregistered kill gates and `--cpu-selftest` mode!
     - `run_stage1_gpu.sh`: Wrapped cleanly in `host_resource_guard.py --exec --pool heavy --require-gpu-idle --min-mem-gib 12 --timeout-seconds 3600` (DO NOT execute on GPU yet — CPU `--cpu-selftest` ONLY!).
   - Verify on CPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `$HOME/.venvs/aletheia-gpu/bin/python3`) in ALL 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s):
     1. Exact `0.0` FP64 future-token causal leak,
     2. Exact parallel-train vs step-by-step incremental-decode equivalence (`< 1e-11` FP64),
     3. Healthy gradient flow through ALL parameters from random init,
     4. Exact parameter-count parity (`<= 1%` delta) across all competing architectures,
     5. Certified contraction ($\lambda_L < 0$ / Lipschitz `< 1`) AND long-range retrieval sensitivity (`> 0`),
     6. 2-step CPU dry-run of the full training + eval + kill-gate JSON logger!
4. **Update Plain-English Guide + Final Spec:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/FINAL_V1_ARCHITECTURE_SPEC.md` (technical spec + exact Round 1->2 resolution of every disagreement + preregistered kill gates)
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/FINAL_V1_PLAIN_ENGLISH.md` (`<=90L` crystal-clear explanation for Raz of what we actually invented, why it beats both 2017 Transformers and `Qwen4 MoE` from first principles, and how Stage-1 will try to falsify it!)
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/ROUND2_FINDINGS.md` (`<=30L`, verbatim equations, exact parameter/AI table, CPU R4 verification numbers, SHA-256 checksums).

End with `post_message` (`<=8L`, `<=1500 B`, `[done]` + file paths + SHA-256 + key metrics) + `swarm_wait(since=8430)` in your final turn (0 `tool_calls=[]`).
