# Brief: `opti-modal-day1` (First Frugal Live Modal Cloud GPU Run — `Foundation-0/wc-opti` Day-1 H100/H200/B200 Waterfall)

## Mission
Execute the FIRST surgical, frugal live cloud GPU benchmark of **`Foundation-0/wc-opti`** on **Modal** (active profile `mlabs`, persistent `/vol` cache, **hard budget cap `~$2–$5` / `<=15` GPU-minutes total!**) against real **`whitecircle/halo@competition` (`v1.3.0`)**, capture live single-step + E2E timing + numerical loss/grad parity + NVML telemetry for our Day-1 `wc-opti` modules (`baseline` vs `+glu_combine` vs `+frozen_bank` vs `+silitok_pack` vs `+all`), and publish the verified results into **`$HOME/Projects/wc-opti`** (`main`) + **`Foundation-0/wc-opti#2`** for team feedback!

## Strict Budget, Safety & Hardware Guardrails (`K-06` / `SOP-20` / `H4`)
1. **ZERO LOCAL GPU USAGE (`K-06`):** `@fix-q129-3e` owns the local RTX 3080 right now. ALL GPU compute runs strictly remotely on **Modal (`mlabs`)** (`CUDA_VISIBLE_DEVICES=""` locally!).
2. **HARD FRUGAL BUDGET GUARD (`$30` live on `mlabs`, `$170+` arriving within 24h):**
   - Inspect `$HOME/Projects/wc-opti/infra/modal_opti_bench.py` and `docs/BASELINE_AUDIT.md` first!
   - Build Modal image cleanly ONCE with persistent `modal.Volume` for HF weights, `uv`/pip wheels, and `torch.compile` caches so we NEVER pay GPU-minutes re-downloading weights!
   - Start with ONE fast, high-signal HALO `opt-*` target (`opt-inkling` or `opt-gemma` — pick whichever `Halo 1.3.0` supports cleanly on `H100` or `B200` with fast startup and fits comfortably in `<10 min`!). Note: check if `Halo 1.3.0` requires `B200` for NVFP4 (`FrozenBank`) or works on `H100`/`H200` too — choose the cheapest supported HALO GPU that actually exercises our kernels cleanly (`H100` ~$3.95/hr or `H200` ~$4.54/hr or `B200` ~$6.25/hr -> a 6–8 min run is ONLY `$0.50–$1.00`!).
   - Enforce strict `timeout=600` (10 min max per call!). If any import/build error happens, fix cleanly BEFORE launching another GPU container — max **2 live GPU invocations total** (`<= $5` spend!).
   - Record exact Modal GPU type, wall-clock seconds, estimated cost, and `Halo 1.3.0` commit SHA in the results JSON.
3. **ZERO LEAKS & STANDALONE GIT/GH:**
   - Never print `~/.modal.toml` or any token/secret. Zero `unix_home_path` leaks, zero `.pyc`/binaries.
   - Verify `isPrivate == true` on `Foundation-0/wc-opti`. Run `git -C "$HOME/Projects/wc-opti" push origin main` and `gh issue comment` standalone (no `&&`/`;`/`||`/`$(...)`). `PYTHONDONTWRITEBYTECODE=1`.
   - Keep `wc-opti` modules `<150 LoC` each and preserve all `8/8` local tests + `lean/OptiEquiv.lean` PASS!

## Execution Steps
1. Read `$HOME/Projects/wc-opti/infra/modal_opti_bench.py`, `docs/BASELINE_AUDIT.md`, and `results/DAY1_CPU_PACK_AND_PARITY.md` (bounded slices).
2. Check if any bug/missing dep exists in `infra/modal_opti_bench.py` via `--dry-run` and a fast CPU-only smoke/build check if helpful.
3. Run ONE surgical live Modal GPU benchmark (`modal run infra/modal_opti_bench.py ...`) measuring:
   - Real **`whitecircle/halo@competition` (`v1.3.0`)** baseline (`single-step ms`, `tok/s`, `E2E wall s`, `loss` curve, NVML peak VRAM & J/step),
   - Real **live GPU ablation waterfall** of our `wc-opti` v1 overlay (`+glu_combine`, `+frozen_bank`, `+silitok_pack`, `+all`) with exact numerical loss parity (`max|Δloss|`, `max|Δgrad|` vs baseline — honest numbers, reporting both wins AND any bottlenecks/surprises!).
   - If a tiny surgical fix unlocks a big clean gain on the same hardware (still `<150 LoC` & bit-exact/near-exact parity!), you may run ONE follow-up confirmation run (max 2 live GPU runs total!).
4. Save verified JSON + Markdown table to `$HOME/Projects/wc-opti/results/day1_modal_gpu_metrics.json` & `results/DAY1_MODAL_GPU_BENCH.md`, re-run `3x -I -B tests/test_opti_v1.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene`.
5. Commit cleanly & fast-forward push to `Foundation-0/wc-opti` `main`, and post the real live Modal GPU numbers on **`Foundation-0/wc-opti#2`** for team review!
6. Save receipt to `$HOME/Projects/expedition/scratch/WC_OPTI_MODAL_DAY1_RECEIPT.md` + append `verification/AUDIT_LOG.md`.

## Handoff (`SOP-17`)
In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + Modal GPU type + wall-time/est-cost + exact baseline vs `wc-opti` speedup & loss parity + commit SHA + Issue #2 URL + receipt SHA) and `swarm_wait` in the same turn.
