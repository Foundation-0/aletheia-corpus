# Brief: `council-sgq4-stage0` (Blinded 2-Arch H4 Pre-Spend Audit of `EXP-SGQ4-V1` Stage 0)

## Mission
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and run a **blinded, 2-architecture, STRICT-H4 pre-spend audit** of `$HOME/Projects/expedition/studies/siligoedel-qwen4/` (**`$0.00` live spend, ZERO Modal runs/deployments, ZERO edits to the study directory!**).

## Strict H4 & Snapshot Protocol
- **H4 RULE (ZERO CLAUDE):** This is RL/post-training + LLM prover + Modal H200 spend (`EXP-SGQ4-V1`). **NEVER invoke Claude (`claude -p` or any Claude route).**
- Route to **2 independent non-Claude architectures** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`, 0 bash)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO, `--max-wall-time 600` — fallback `devin` `swe-2-1-*` RO `--config` only if `hermes` fails).
- Stage a single clean read-only snapshot under `$HOME/.cache/aletheia-snaps/sgq4_stage0_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `0` model/vendor/tier/CLI names inside the prompt given to external CLIs, clean up snapshot `chmod -R u+w` + `rm -rf` + `rmdir` before finishing so `SNAP_GONE=1`!).

## High-Priority Pre-Spend Adversarial Audit Targets
Ask the blinded external auditors (neutral prompt, zero vendor/CLI names!) to aggressively try to **break** `studies/siligoedel-qwen4/` before any Modal H200 spend:
1. **ToS & Data-Cleanliness Gate (`P0` if violated):** Verify `sgq4_dataset.py` CANNOT ingest any `HOLD_PRIVATE_TOS` / `0600` / Meta / `CC BY-SA 4.0` / `AGPL` / `license:other` / `aletheia-corpus` tainted files, verify ZERO train/val/test leakage (including statement-normalization/alpha-renaming/substring duplicates), and verify the `4,444` theorems genuinely come from clean Apache-2.0/MIT Pure-`Init` Lean `4.36.0` sources.
2. **Anti-Reward-Hack Verifier & GRPO Gate (`P0` if exploitable):** Try to craft adversarial Lean `4.36.0` proofs that steal reward (`>0 bp`) from `sgq4_lean_verifier.py` via:
   - `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `meta`, `#eval`, `elab`, `macro`, `notation`, `set_option`, `local instance`, `open Classical`, `propext`/`funext`/`Quot.sound`, unicode homoglyphs/confusables, nested block comments `/- ... -/`, string/raw-string escapes, theorem statement mutation / shadow re-declaration (`theorem foo` twice, `namespace` escape, `private theorem`), or subprocess/timeout/HTTP DoS!
   - Check whether `leanchecker --fresh` is ACTUALLY executed on the compiled `.olean` with strict `[]` axiom set verification (not skipped or mocked in live mode!).
3. **Modal H200 Billing, Profile, & Runtime Feasibility Gate (`P0` if violated):**
   - Verify `modal_sgq4_stage01.py` fails closed (`RC != 0`) on `mlabs` (CLI flag, env vars, default Modal profile), fails closed if `modal --profile ahraz-arifuddin app list` is non-empty OR errors (never fail-open!), enforces `$4/$18/$65/$20` hard budget caps + crash-proof `try/finally` spend receipt flushing, and is actually **runtime/VRAM/disk feasible** on 1× 141 GiB Modal H200 for `Qwen/Qwen4-35B-A3B` (56.82B tot = 35B MoE + 20.48B `layers.1.ple` + 2B MTP: check exact `transformers`/`vLLM`/CPU-PLE offload code, HF download size/volume caching, multi-turn Lean subprocess throughput inside Modal container, real NVML telemetry sample count, and whether Stage 0 `$4` cap / `1800s` timeout is realistic or will silently truncate!).
4. **Determinism, Host Hygiene, & `R5` Parity:** Independently verify on the host (without modifying the study!):
   - `SHA256SUMS` (`14/14 OK`), `3x -I` bit-exact `sgq4_dataset.py` + `modal_sgq4_stage01.py` dry-run + `test_sgq4_stage0.py` (`-I -B`, `-I -O -B`, `-I -B -W error`), live `leanchecker --fresh RC=0`, `modal --profile ahraz-arifuddin app list == []`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `aletheia audit-check` PASS.
   - Independently reproduce in `/tmp` any P0/P1 exploit claimed by external auditors before reporting it!

## Deliverables & Mandatory Final Turn (`SOP-17`)
- Write full blinded report to `$HOME/Projects/expedition/verification/reports/AUDIT_SGQ4_STAGE0_PRESPEND_DEC06.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SGQ4_STAGE0_CRITIQUES.md`.
- Append audit entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Run `aletheia audit-check` on report & critiques (`--include-host-hygiene`).
- Verdict MUST be one of `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD (P0: X | P1: Y | P2: Z)`.
- End your FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, verdict, panel breakdown, exact P0/P1 list, report+critique paths + SHA-256, `SNAP_GONE=1`) + `swarm_wait` in the same turn.
