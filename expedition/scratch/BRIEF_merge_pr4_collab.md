# Brief: merge-pr4-collab (Merge `wc-opti#4` & `wc-spec#4` + Constructive `@43therean` Feedback Comments)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first.

## Scope & Safety
1. Verify `isPrivate == true` on BOTH `Foundation-0/wc-opti` and `Foundation-0/wc-spec`.
2. Read the concise highlights of `$HOME/Projects/expedition/scratch/WC_OPTI_PR4_EXCAVATION.md` and `$HOME/Projects/expedition/scratch/WC_SPEC_PR4_EXCAVATION.md` (`<=80L` slices via `rg -n`) so all numbers/line citations are 100% exact.
3. **Merge BOTH PR `#4`s cleanly onto `main`** (standalone `gh` commands per SOP-20; use `--merge` to preserve `@43therean`'s commit attribution; verify merge commits cleanly!):
   - `gh pr merge 4 -R Foundation-0/wc-opti --merge`
   - `gh pr merge 4 -R Foundation-0/wc-spec --merge`
4. **Post warm, crisp, high-signal collaborative feedback & Round 05 sync comments mentioning `@43therean` on BOTH PR `#4` threads** (standalone `gh pr comment`, zero internal expedition paths/IDs, zero host paths, zero non-repo secrets):
   - **`Foundation-0/wc-opti#4` (`gh pr comment 4 -R Foundation-0/wc-opti --body-file ...`):**
     - Thank `@43therean` & confirm merged to `main`!
     - Highlight the killer insight his paired script surfaced: `gemma4_31b` won `9/12` `g16` & `11/12` `g64`, and `qwen3_14b` won `11/12` `g64` & `9/12` `g16` — `G6` only flipped positive (`+0.0001952`) because of ONE dipole (`L2_gate_proj` `+0.018186` / `-10.21 dB` SQNR vs `down_proj -0.012820`; excl. `gate_proj`, `g16 = -0.0014404` WIN!).
     - Share 3 small polish ideas if he keeps iterating on the script: (1) include `SQNR` delta + worst-layer name alongside `rel_out_l2` so outlier dipoles stay visible, (2) include `diag_half_u64` (`#1` on `qwen3_14b`) & `block_h16`, (3) add a `len(layers) > 1` guard + tiny unit test.
     - Point him to our freshly pushed `experiments/convergence_wave_p393_p400/` (`148ba255`) + `round_04_h4had16_bw16_nvfp4/` (Blinded R2 `PASS`), and share the **Round 05 direction** his analysis unlocked: calibration-frozen per-projection selector (`{Id, Sigma^{1/4}, diag^{1/4}+U_64, Sigma^{1/4}+Had.16.3/U_64}`) protecting outlier dipoles like `L2_gate_proj` + epilogue-fused `U_64` + `ABBA`/Thue-Morse thermal cancellation (plus our `Sigma^{1/4}` Lean theorem pushing straight to `main` as soon as it finishes!).
   - **`Foundation-0/wc-spec#4` (`gh pr comment 4 -R Foundation-0/wc-spec --body-file ...`):**
     - Thank `@43therean` & confirm merged to `main`!
     - Highlight his exact paired McNemar breakthrough: ALL `14/14` R04 `pass@1` losses were `T3` (`p = 9.8e-4`), `T2` (`+8/-0`) & `T4` (`+8/-0`) had ZERO regressions (`p_1s = 0.00391`), and **`R03 | R04 = 72/120 (60.0%)`**, with `36/48` remaining unsolved problems concentrated in the `6` `0/6` subfamilies!
     - Share 3 small polish ideas if he extends the script for Round 05: (1) parameterize `--old`/`--new` CLI args instead of hardcoded `ROUNDS` so it compares `R04 -> R05` directly, (2) guard `type(v) is int` (avoiding `True == 1` at L48) + `pass1 <= pass4` & eval fingerprint check (`5cf85359...`), (3) keep the non-empty ID check (`ids != ""`).
     - Point him to our freshly pushed `experiments/convergence_wave_p393_p400/` (`efdca0f1`) — **CRITICAL Lean 4.36.0 catch for everyone working on `wc-spec`**: `grind` leaks `Classical.choice` `100%` (`25/25`) and bare `omega` on `∧` leaks `Classical.choice` `6/12` → **`constructor <;> omega` clears `6/6` to zero-choice!** Plus drop-in `cispo_objective.py` (anti-`G6` collapse) & `bbp_early_stop.py` (`G10_BBP`), and let him know our Stage-4 verified `QRat` + `6`-subfamily `T2` + balanced `T3` + `2048`-tok `K=2` corpus is generating live right now for **Round 05 (`75–85+/120` target)**!
5. **Sync local checkouts cleanly (if clean):**
   - Check `git -C "$HOME/Projects/wc-opti" status --short` and `git -C "$HOME/Projects/wc-spec" status --short`; if clean, run standalone `git -C "$HOME/Projects/wc-opti" pull --ff-only` and `git -C "$HOME/Projects/wc-spec" pull --ff-only`, then verify both newly merged scripts run cleanly (`python3 -I -B`)!
6. Write concise receipt `$HOME/Projects/expedition/scratch/MERGE_PR4_COLLAB_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, zero leaks (`audit-check --safety-scan --include-host-hygiene` on receipt). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, both merge SHAs, both PR comment URLs, local pull + script checks, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
