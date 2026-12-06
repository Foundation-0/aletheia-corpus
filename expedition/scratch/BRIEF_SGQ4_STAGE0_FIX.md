# Brief: `sgq4-stage0-fixer` (`EXP-SGQ4-V1` — Close ALL 4 P0 + 6 P1 Findings + Build Real Modal H200 `Qwen/Qwen4-35B-A3B` Stage-0/1 Runner, `$0` Live Spend)

## Mission
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/verification/reports/AUDIT_SGQ4_STAGE0_PRESPEND_DEC06.md` (bounded `<=120L` slices) + `studies/siligoedel-qwen4/` (`<=120L` slices).

Close **ALL 4 P0s and ALL 6 P1s** caught in the blinded pre-spend audit (`$0.00` live Modal spend — ZERO live deployments until R2 `CLEAR_FOR_LIVE_SPEND (0|0)`!). **Respect Erlang K-06: serialize `lean`/`leanchecker` 1 process at a time!**

## Active External-CLI Peer Collaboration (`SOP-11` — Use `devin` `fusion` / `qwen4-max`!)
Actively collaborate with **1 frontier external CLI peer** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4`: **ZERO Claude**! Use freshly-reset **`devin` `fusion`** or free `swe-2-1-*` for the live Modal H200 `Qwen/Qwen4-35B-A3B` CPU-PLE/vLLM/LoRA runner & anti-RCE sandbox hardening, OR **`qwen` `qwen4-max`** for the Lean `4.36.0` alpha-equivalence dedup & anti-reward-hack lexer!) and record the peer's exact contributions in your receipt!

## Mandatory Closures for ALL 4 P0s + ALL 6 P1s
1. **`P0-1` (REAL Live Modal H200 Code — NOT an `exit 2` Stub!):**
   - Implement the genuine, complete Modal H200 (`--profile ahraz-arifuddin`, 1× H200 141 GiB, `Qwen/Qwen4-35B-A3B` Apache-2.0) Stage-0 baseline eval (`$4` hard cap) & Stage-1 rejection-SFT / router-aware MoE LoRA pilot (`$18` hard cap) inside `modal_sgq4_stage01.py`!
   - Include: real HF Hub volume caching, explicit `layers.1.ple` CPU offload + BF16 core loading (or `vLLM` / `transformers` verified API for `Qwen/Qwen4-35B-A3B`), real multi-turn compiler-feedback repair (incorporating our **F1 TJI multi-jet orthogonal proof seeding** & **F1 Co-State $\lambda^*$ repair-turn allocation** cleanly as configurable Stage-1 switches!), real Lean `4.36.0` + `leanchecker --fresh` inside the Modal container image, sustained NVML power/energy telemetry (`>=30` samples), crash-proof `try/finally` spend-receipt flushing (`$4/$18/$65/$20` + global `$107` total cap across stages!), AND full `--cpu-selftest` exercising the real pipeline on a tiny mock model (`$0` spend)!
2. **`P0-2` (KILL `open System in #eval` RCE Reward Hack + Audit `context_prefix` + Sandbox `$HOME`!):**
   - Fix `sgq4_lean_verifier.py` so `open System in #eval` (and ANY `#eval`, `#reduce`, `#check`, `open System`, `IO`, `System`, `set_option`, `macro`, `elab`, `syntax`, `notation`, `unsafe`, `extern`, `implemented_by`, `meta`, `partial`, `axiom`, `opaque`, `sorry`, `admit`, `local instance`, `Classical`) is strictly rejected BEFORE invoking `lean` — BOTH in `proof_body` AND in `context_prefix`!
   - Run `lean` & `leanchecker --fresh` in a strict isolated temp `HOME` / `TMPDIR` sandbox (`env -i` with minimal clean `PATH`, `HOME=<tempdir>`, `rlimit` CPU/RAM/nofile, NO access to real `$HOME`!) AND bind the verified `.olean` theorem signature + `#print axioms == []` strictly to the immutable target statement!
   - Add an explicit R5 regression test reproducing the exact `open System in #eval` RCE exploit and confirming `verified=False`, `reward_bp=0`, and zero code execution!
3. **`P0-3` (Strict Fail-Closed `query_modal_zero_deployments`):**
   - Make `query_modal_zero_deployments` parse structured JSON (`modal --profile ahraz-arifuddin app list --json`) and FAIL CLOSED (`RC != 0`) on empty stdout, banner text, non-list JSON, parse error, non-zero return code, or any non-empty app list!
   - Enforce active profile check on EVERY entrypoint (not only `--check-profile-guard`!).
4. **`P0-4` (Zero Train/Val/Test Alpha-Renaming Leaks):**
   - Upgrade `sgq4_dataset.py` deduplication to normalize alpha-equivalent binder names (`∀ x y, ...` == `∀ a b, ...`), whitespace, comments, and theorem names across `train` / `val` / `test_pure_init`, confirming **0/0 exact AND 0/0 alpha-equivalent cross-split leaks** (eliminating all 51 leaks caught in audit!).
5. **ALL 6 P1s:**
   - Active profile guard on every CLI path;
   - Require explicit verified SPDX `Apache-2.0` / `MIT` `LICENSE` file in EVERY source repo (never skip missing `LICENSE` — reject any unlicensed repo cleanly!);
   - Extend corpus ban scanner to reject `#eval`/`set_option`/`macro`/`elab`/`unsafe`/`extern`/`IO`;
   - Remove/fix the undocumented `500bp` partial-reward loophole (`:= 0` on `1=2` MUST score `0bp` — zero reward for ill-typed/broken proofs!);
   - Fix `NvmlEnergyMonitor` `thr_fail==0` fragility;
   - Enforce full cumulative `$107` multi-stage budget cap + `stage3` guard + crash-proof `try/finally` spend receipt.

## Hardened Verification (`$0.00` Live Spend, Serialized Lean `1` Proc at a Time)
- Confirm `modal --profile ahraz-arifuddin app list == []` (`0` deployments!).
- Re-run `3x -I` bit-exact dataset (`0` alpha leaks!), `modal_sgq4_stage01.py --cpu-selftest`, `test_sgq4_stage0.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, including ALL new R5 controls for `open System in #eval` RCE, `context_prefix`, fail-closed `app list`, alpha-dedup, missing `LICENSE`, `0bp` on `1=2`!), live `leanchecker --fresh RC=0`, `SHA256SUMS`, `aletheia audit-check studies/siligoedel-qwen4 --safety-scan --safety-max-file-bytes 8388608` PASS, `0` `.lake/`/`__pycache__`/host paths.
- Write concise receipt to `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_FIX_RECEIPT.md`.
- End FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, peer CLI used, all 4 P0 + 6 P1 closed, new clean theorem split count, `0` alpha leaks, receipt path + SHA-256) + `swarm_wait`.
