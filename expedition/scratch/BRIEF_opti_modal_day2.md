# Brief: `opti-modal-day2` — Frugal Live Modal `H200` Day-2 Waterfall (`P1 + P2a + P2b + P3`) on `Foundation-0/wc-opti`

## Mandate
`opti-synth-v2` just landed modular Day-2 `P1` (`arrow_tok_pack.py`), `P2a` (`frozen_bank_v2.py`, `-75%` dequants), `P2b` (`tiled_attnres.py`, Triton `8x` buffer cut), and `P3` (`grpo_tree_plan.py`, `2.40x` GRPO shared-prefix cut) in **`Foundation-0/wc-opti`** (`main@e764fc5049fc`, `isPrivate == true`).
Run a **frugal live Modal `H200 141GB` Day-2 waterfall** (`<= $4.00` strict spend cap, reusing the existing warm `wc-opti-cache` persistent Modal Volume + `halo:hopper-1.3.0` image!) benchmarking `P1`, `P2a`, `P2b`, and `P3` stacked with Day-1 `+glu+head` (`3,062.9 tok/s`, `1.1153x`, `-17.0 GiB` VRAM) against stock **`whitecircle/halo@competition` (`2e91de0e3aab`, `v1.3.0`)**, verify exact loss/logit parity, push results to `Foundation-0/wc-opti` `main`, and update `wc-opti#2`!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules & Cost Guardrails
- **0 Local GPU (`CUDA_VISIBLE_DEVICES=""` locally!)**, `PYTHONDONTWRITEBYTECODE=1`.
- **Frugal Modal Cap (`mlabs` profile, `[REDACTED_SECRET:unix_home_path]/.local/bin/modal`):**
  - Strictly **`<= $4.00`** total spend (`<= 2` GPU container runs max, hard container timeout `<= 1200s` per run!).
  - Reuse existing persistent `modal.Volume` `wc-opti-cache` (already holds `whitecircle/halo@2e91de0e3aab`, model weights, & datasets — `$0` re-download!).
  - Run CPU-only `P1` (`*-cpu16`) timing in a cheap CPU container (or before GPU allocation) if helpful, and batch ALL GPU benchmarks (`P2a`, `P2b`, `P3`, and stacked E2E `inkling2-mini-sft-lora-1gpu` `8192x1` + `1024x1`!) into **ONE clean H200 container run**!
- **Verify `isPrivate == true`** on `Foundation-0/wc-opti`; standalone `git push` & `gh` commands; `0` internal IDs, `0` `/home/` leaks, `0` secrets, `WEIGHTS=0`.
- **Honest Accounting:** Report EVERY regression honestly (just like Day-1 caught `-5.82%` head at `1k` and added `MIN_TOKENS=4096`!). Guard any kernel that regresses at small `T` or specific shapes; never cherry-pick!

## Exact Day-2 Modal Benchmark Matrix
1. **Inspect `$HOME/Projects/wc-opti`** (`main@e764fc5049fc`, existing `modal/` runner scripts from `9d77c37b3e39` + new `P1/P2a/P2b/P3` modules + `scratch/WC_OPTI_MODAL_DAY1_RECEIPT.md`).
2. **Pre-Flight Local CPU Check (0 GPU cost):** Verify `tests/test_opti_v1.py` & `tests/test_opti_synth_v2.py` pass locally and verify Triton kernel syntax & shapes before submitting to Modal!
3. **Live Modal `1x H200 141GB` Run (1 bundled run + at most 1 retry if a Triton/shape bug surfaces):**
   - **A. Stacked E2E `inkling2-mini-sft-lora-1gpu` (`8192x1` & `1024x1`):**
     - Warm baseline (`HALO 2e91de0e3aab`) vs Day-1 (`+glu+head`) vs Day-2 stacked (`+glu+head+P2a FrozenBank v2` + `+P2b tiled_attnres` where applicable on Inkling-2!). Measure `tok/s`, `ms/step`, peak/reserved VRAM (`GiB`), NVML `J/step`, and exact `dLoss` parity (`step1` & mean `dLoss`)!
   - **B. Live H200 Kernel Waterfall (`P2a`, `P2b`, `P3`):**
     - `P2a` `FrozenBank v2` (`24L` Inkling-2 NVFP4 6-pass / 3x-loop Kirchhoff): real H200 speedup vs uncached & Day-1 `FrozenBank`, VRAM delta, `Δ=0` parity!
     - `P2b` `tiled_attnres` (real Triton GPU kernel!): real H200 speedup + VRAM savings vs eager PyTorch `AttnRes`/`MsgGate`, exact `Δfwd`/`Δbwd` parity!
     - `P3` `grpo_tree_plan` (`G=8, P=1024, L=512` real H200 forward+logprob!): real H200 wall-clock speedup + VRAM cut vs naive expanded batch, exact `Δlogit`/`Δlogp` & `0.0` sibling leak!
   - **C. Real `*-cpu16` `P1` (`arrow_tok_pack.py`) Benchmark:** Measure real 16-vCPU (or pinned-1T + 16T) throughput vs stock HALO `tokenize_dataset` with bit-exact SHA parity!
4. **Update Repo, Gates, & Issues:**
   - Save clean Modal Day-2 runner & JSON benchmark results (no weights, `<100 KB`) in `$HOME/Projects/wc-opti`, update any guard thresholds if needed, run `3x -I -B` local tests + `scripts/check_submission_readiness.py` + `aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene` (0 findings!).
   - Commit cleanly and push to `Foundation-0/wc-opti` `main` (standalone `git push`), post full Day-2 H200 waterfall table + exact cost on `Foundation-0/wc-opti#2` (standalone `gh issue comment`).
5. **Write Receipt & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/WC_OPTI_MODAL_DAY2_RECEIPT.md` (commit SHA, GPU/CPU timing, exact `$` cost, E2E + kernel waterfall numbers, parity checks, Issue `#2` URL, `sha256sum`) and append 1 concise line to `verification/AUDIT_LOG.md`.
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with commit SHA, exact E2E speedup/VRAM/energy & `P1/P2a/P2b/P3` live H200 numbers, cost, Issue `#2` URL, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
