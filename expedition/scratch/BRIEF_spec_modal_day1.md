# Brief: `spec-modal-day1` (First Frugal Live Modal Cloud GPU Run — `Foundation-0/wc-spec` Zero-Shot vs 1-Seed SFT Live Lean 4.36.0 Eval)

## Mission
Execute the FIRST surgical, frugal live cloud GPU baseline + 1-seed SFT smoke run of **`Foundation-0/wc-spec`** on **Modal** (active profile `mlabs`, persistent `modal.Volume` cache, **hard budget cap `<= $5` / max 2 GPU runs!**), measuring **real zero-shot vs post-1-seed-SFT pass@1 / pass@k** on our 100% contamination-proof **120-theorem 3-seed Fresh Lean 4.36.0 Benchmark** (verified live by the Lean 4.36.0 kernel + `14/14` `R1–R5` anti-reward-hacking `collectAxioms` oracle!), and publish the real Day-1 GPU results into **`$HOME/Projects/wc-spec`** (`main`) + **`Foundation-0/wc-spec#1` & `#3`** for team feedback!

## Strict Budget, Safety & Hardware Guardrails (`K-06` / `SOP-20` / `H4`)
1. **ZERO LOCAL GPU USAGE (`K-06`):** `@fix-q129-3e` owns the local RTX 3080 right now. ALL GPU compute runs strictly remotely on **Modal (`mlabs`)** (`CUDA_VISIBLE_DEVICES=""` locally!).
2. **NO CLAUDE (`H4`):** Strictly non-Claude.
3. **HARD FRUGAL BUDGET GUARD (`$30` on `mlabs`, shared with `@opti-modal-day1`):**
   - Inspect `$HOME/Projects/wc-spec/infra/modal_ft_train.py`, `docs/HALO_FT_AUDIT.md`, `results/DAY1_LEAN_BENCH_AND_ORACLE.md`, and `results/DAY1_CORPUS_STATS.md` first (bounded slices).
   - Reuse persistent `modal.Volume` for HF weights & pip caches so weights are downloaded ONCE!
   - Pick ONE fast, publicly accessible HALO `ft-*` target model (`ft-gemma` e.g. Gemma-4 / Gemma-3 / Gemma-2 or `ft-inkling` — check exact non-gated/accessible HALO `ft-*` base model IDs in `docs/HALO_FT_AUDIT.md`! Remember: if a model is HF-gated and local `HF_TOKEN` isn't provisioned on Modal yet, use an ungated HALO target model cleanly or test HF access BEFORE launching a paid GPU container!).
   - Run **1-seed smoke mode** (`timeout=900`, `H100` ~$3.95/hr -> 10–15 min = **`$0.65–$1.00`**!):
     1. Measure **Zero-Shot Baseline** on the 120 fresh Lean 4.36.0 tasks (`seed 42, 1337, 2026`, `T1–T4`), verified locally or inside Modal by the **live Lean 4.36.0 kernel + `lean_oracle.py`** (`0` forbidden axioms, `0` `sorryAx`!),
     2. Run a crisp **1-seed LoRA/SFT** pass on our `0`-leak `4,266`-pair `ground0` corpus (with `#340` loop-sample & `BOS=2` guards active! Using `SpectralLoRAPlan` if ready, or standard baseline LoRA + noting spectral ablation next!),
     3. Re-evaluate the **exact same 120 fresh Lean 4.36.0 tasks** (`pass@1` and/or `pass@4`) via live `lean_oracle.py` and report the **honest zero-shot vs post-SFT delta** (including exact breakdown by Tier `T1..T4`, seed `42/1337/2026`, rejected cheat/axiom counts, wall-time, VRAM, and estimated Modal cost!).
   - Max **2 live GPU invocations total** (`<= $5` spend!). Fix any container/import snag cleanly BEFORE retrying!
4. **ZERO LEAKS & STANDALONE GIT/GH:**
   - Never print `~/.modal.toml` or any token/secret. Zero `unix_home_path` leaks, zero `.pyc`/weights/binaries committed!
   - Verify `isPrivate == true` on `Foundation-0/wc-spec`. Run `git -C "$HOME/Projects/wc-spec" push origin main` and `gh issue comment` standalone (no `&&`/`;`/`||`/`$(...)`). `PYTHONDONTWRITEBYTECODE=1`.

## Outputs & Handoff (`SOP-17`)
1. Save verified JSON + Markdown results to `$HOME/Projects/wc-spec/results/day1_modal_ft_metrics.json` & `results/DAY1_MODAL_FT_SMOKE.md`.
2. Re-run `3x -I -B tests/test_spec_v1.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene` (`0` findings/leaks).
3. Commit cleanly & fast-forward push to `Foundation-0/wc-spec` `main`, and post the live Zero-Shot vs 1-Seed SFT Lean-kernel numbers on **`Foundation-0/wc-spec#1`** (track/model choice) and **`#3`** (eval results) inviting collaborator feedback!
4. Save receipt to `$HOME/Projects/expedition/scratch/WC_SPEC_MODAL_DAY1_RECEIPT.md` + append `verification/AUDIT_LOG.md`.
5. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + base model + GPU + est cost + exact zero-shot vs SFT Lean-kernel pass@k + commit SHA + Issue URLs + receipt SHA) and `swarm_wait` in the same turn.
