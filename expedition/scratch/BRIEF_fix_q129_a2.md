# Remediation Brief: `fix-q129-a2` — Honest Full Remediation of ALL `4 P1 + 11 P2` Findings in `Track S261 / EXP-Q129` Arm 2

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow Aletheia Method Laws 1–5 + SOP-11 (`H4` non-Claude ML!) + SOP-17 + SOP-20.
Keep total context `<280K` (`rg -n` and `<=120L` slices only; **CPU-only `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`**, `<2 GiB` RAM, ZERO HF weights, ZERO `.pt`/`.npy` files on disk!).

## Exact Audit Report to Remediate (100% Closure Required — `0 P0 / 0 P1 / 0 P2`)
Read `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM2_R1.md` (`sha256:67bee7f6404cfd6afddc129c92dd3f11db36e97325e8afbe1290474daf061a1c`) AND `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` in bounded slices (`<=120L`), and fix EVERY SINGLE `[P1-A..P1-D]` and `[P2-1..P2-11]` defect in `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm2_superposition_grokking/`:

1. **`[P1-A]` Restore Exact Preregistered `2A` Dimensions (`d ∈ {8, 16, 32}`):**
   - Run full `d ∈ {8, 16, 32}` matching `PREREG_Q129.md:72` verbatim (zero silent omissions!).
2. **`[P1-B]` Restore Exact Preregistered `2B` Moduli (`p ∈ {97, 113}`):**
   - Replace `p=53` with exact preregistered `p ∈ {97, 113}` (`PREREG_Q129.md:73`, zero silent substitution!). Optimize cleanly on CPU (fast vectorized PyTorch, `<=5` min total wall time, `VmHWM < 2 GiB`).
3. **`[P1-C]` Fix Statistical Testing (NO Bogus One-Sided `ctrl_std`-Only `z`-Scores!):**
   - Replace `z_score_vs_ctrl` (which ignored `grok_delta_std`!) with **proper two-sample Welch's $t$-statistic, Welch–Satterthwaite degrees of freedom, exact two-sided Welch $p$-value, Hedges' $g$, AND per-seed delta list + sign-consistency count**!
   - Include **BOTH ReLU AND GELU** inside `KG_2_3` evaluation!
4. **`[P1-D]` Complete Control Matrix & ZERO Post-Hoc `OR` Escape Hatches:**
   - Run ALL 3 controls (`rand`, `zero_wd`, `frozen_parallel`) for **BOTH ReLU AND GELU** on BOTH architectures (`MLP97` and `TX113`)!
   - Remove ALL post-hoc `OR` clauses in `KG_2_3` gating!
   - **CRITICAL RADICAL HONESTY MANDATE (`Law 2` & `Law 4`):** Do **NOT** force `KG_2_3 = true` if honest two-sample Welch's $t$-test / per-seed sign consistency fails on a real condition! Report the **EXACT truthful pass/fail/partial status** of every sub-gate in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`! An honest `PARTIAL` or `FAIL` on grokking `kappa2` under Welch's test (alongside rock-solid `2A` Superposition wins) is FAR more scientifically valuable than an inflated metric!
5. **`[P2-1..P2-11]` Close ALL 11 P2 Findings Cleanly:**
   - Fix variance floor / `p=0` branch, surrogate/big-int/unwrapped error handling, stale `220/150` comment, `curv_jump_ratio`, `A4` OLS rescale/threshold, `A5` linear-only forward, transparent exact FLOPs accounting (and disclose exact oracle/query access parity between TDT and SAE!), ancestor `O_DIRECTORY|O_NOFOLLOW` + atomic write, prose parity, SAE `f32`/`b_dec`, and `kappa2` 2nd-derivative docstring!
6. **Re-Verify Cleanly (`SOP-11` / `SOP-20`):**
   - Run `3x` `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm2_verify.py --check --test` (confirm bit-identical `STAGE1_VERDICT.json` & `STAGE1_REPORT.md`, ALL R5 tamper controls PASS, zero hardcoded `True`!).
   - Verify `WEIGHTS=0 / NPY=0 / PT=0 / PYC=0 / ELF=0 / CRLF=0 / SYMLINKS=0`, and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan --include-host-hygiene --strict-ancestors` (1 path per call, `0` findings!).

## Closing Protocol (`SOP-17` — MANDATORY)
Post a concise `<=8`-line / `<=1,500 B` `[done]` summary to the swarm board listing `P1-A..P1-D` + `P2-1..P2-11` closures, exact honest `2A` (`d ∈ {8,16,32}`) & `2B` (`p ∈ {97,113}`, Welch $p$/Hedges' $g$/per-seed signs) outcomes, truthful `KG_2_1..KG_2_4` verdicts, and updated SHAs (`arm2_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`), and call `swarm_wait(since=<last_seq>)` in the **SAME final turn**. Never end with `tool_calls=[]`.
