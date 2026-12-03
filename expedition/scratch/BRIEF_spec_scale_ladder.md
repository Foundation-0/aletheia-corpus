# Brief: `spec-scale-ladder` — `SOP-12` Scale-Up Ladder (`14B–32B` HALO Models on Modal `H200` + Frontier Ceiling on Nebius TF)

## Mandate (PI Insight — `SOP-12`)
The PI wants to test our techniques **at meaningful scale (`14B–32B+`)** while we have cloud compute (`Modal H200 141GB` + `Nebius $125 TF`), rather than being stuck on tiny `4B` models where `0/120` zero-shot Lean baseline starves RLVR/GRPO of positive reward signal.
In ONE clean end-to-end execution:
1. **Audit Official HALO `ft-*` Large-Model Catalog:** Inspect `$HOME/Projects/halo-private` (`whitecircle/halo@2e91de0e3aab`) to list EVERY official `ft-*` supported `14B–32B+` model (e.g., `gemma-4-26B-A4B-it`, `gemma-4-31B-it`, `Qwen3-14B`/`32B`, `Qwen3-30B-A3B`, `gpt-oss-20b`, `inkling2-mini`, etc.), checking HF ungated status, VRAM fit on `1x H200 141GB` (and AWS `ft-*` GPU tiers!), and `halo` native support.
2. **Formal `SOP-12` Preregistration:**
   - Steelman BOTH `EXP-HALO-SCALE-01` (Large-Model `14B–32B` Lean 4.36.0 Baseline → `R_lex` `OfflineGRPO` + `P4` Gauge-Whitened LoRA + `Riccati K=2` REPL) AND `EXP-TI-SCALE-01` (`14B–32B` `W_white` / `PolymerLean` Interpretability Scale-Up on Modal `H200`) with exact controls & kill gates.
   - Append concise entries to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and timestamped Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. **Run Live `120`-Theorem Lean 4.36.0 Scale Ladder (`<= $4.00` Modal `H200` + `<= $1.00` Nebius TF!):**
   - **A. Modal `1x H200 141GB` (`mlabs` profile, NEW persistent volume `wc-spec-scale-cache` so 0 conflict with `spec-modal-day2`!):**
     - Benchmark the **top 2–3 ungated official HALO `14B–32B` models** (prioritizing strong math/code/reasoning candidates like `gemma-4-26B-A4B-it`, `gemma-4-31B-it`, `Qwen/Qwen3-32B` or `Qwen3-14B` / `Qwen3-30B-A3B` / `gpt-oss-20b` — pick exact models confirmed eligible in `halo-private`!) using fast batched inference (vLLM / flash-attn / bf16 in `halo:hopper-1.3.0`) on our exact **`120`-theorem contamination-proof Pure-`Init` Lean 4.36.0 benchmark** (`seeds [42,1337,2026]`, `T1–T4`, `14/14` anti-cheat R1–R5 enforced!):
     - Measure `pass@1`, `pass@4`, AND **`Riccati K=2` multi-turn Lean REPL** (`pass@K=2_REPL`), plus full error taxonomy (`sorry`, `Mathlib`, `prose`, `omega`, compile err) and tok/s / VRAM!
     - Keep all downloaded HF weights cached on persistent Modal Volume `wc-spec-scale-cache` so our immediate Stage-3 `OfflineGRPO` + `P4` fine-tuning run pays `$0` re-download!
   - **B. Nebius `$125` Token Factory Frontier Ceiling (`<= $1.00` spend, read key strictly in memory from `$HOME/Documents/aletheia/setup/chabi/nebius.txt` with `utf-8-sig`, NEVER print/log key!):**
     - Run 1–2 top Nebius TF models (e.g. `DeepSeek-V4` / `GLM-5.4` / `gpt-oss-120b` — verify exact live model IDs via `$0` `/v1/models`!) on the exact same `120`-theorem Pure-`Init` Lean 4.36.0 benchmark (`pass@1` + `R1–R5` live Lean 4.36.0 verification) to establish the **frontier ceiling** & confirm our `120`-theorem benchmark has rich headroom across `T1..T4`!
4. **Update `Foundation-0/wc-spec` & Deliver Actionable Winner:**
   - Pull-rebase `$HOME/Projects/wc-spec` cleanly (avoid conflicts with `spec-modal-day2`), save the scale-ladder benchmark runner & JSON results (`WEIGHTS=0`, `<100 KB`, `0` secrets, `0` internal IDs, `0` `/home/` leaks), verify `isPrivate == true`, run `audit-check --safety-scan --include-host-hygiene` (`0` findings!), push to `main` (standalone `git push`), and post the full **`4B → 14B/26B/31B → Frontier`** Lean 4.36.0 scale ladder + clear **Recommended Base Model for Stage-3 `OfflineGRPO` + `P4`** on `Foundation-0/wc-spec#3` (standalone `gh issue comment`).
5. **Write Receipt & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/WC_SPEC_SCALE_LADDER.md` (exact `4B -> 14B/26B/31B -> Frontier` table by tier `T1..T4`, exact Modal + Nebius `$` costs, recommended winning HALO base model, `EXP-HALO-SCALE-01` & `EXP-TI-SCALE-01` prereg SHAs, commit SHA, Issue `#3` URL, `sha256sum`), run `audit-check --safety-scan --include-host-hygiene` (`0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with exact `pass@1`/`pass@4`/`K=2 REPL` ladder table, winning base model, exact `$` costs, commit/Issue URL, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!

## Strict Rules
- **0 Local GPU (`CUDA_VISIBLE_DEVICES=""` locally!)**, `PYTHONDONTWRITEBYTECODE=1`.
- **ZERO secret printing/logging/committing** (`chabi/nebius.txt` read in memory with `utf-8-sig` ONLY, never echoed or modified!).
- **Strict Spend Caps:** Modal `<= $4.00` (hard timeout `<= 1800s`, max 2 GPU runs, persistent volume `wc-spec-scale-cache`), Nebius TF `<= $1.00`.
- **ZERO contamination:** Never train on any of the `120` held-out eval tasks; enforce `R1–R5` (`0.0%` false-pass on `sorryAx`/`Classical.choice`/`native_decide`).
