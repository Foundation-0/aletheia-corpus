# 2-CLI Non-Claude Adversarial Audit (`council-s203-s205`) — `Track S203` & `Track S205`

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude!)
Run independent blinded adversarial verification via TWO distinct non-Claude external CLIs (**Muse Code `muse-wonder-full-1.0`** AND **Mistral Vibe `mistral-large-4-0`**) over:
1. **`Track S203` (`EXP-Q101b`):** `$HOME/Projects/expedition/track-s203-petersen-lean/` (`PetersenAndDials.lean`, `VerifyAxioms.lean`, `verify_s203_exact.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `axiom_audit.log`) — pre-PR audit for `Foundation-0/math0`.
2. **`Track S205` (`EXP-Q102b` + `P242c`):** `$HOME/Projects/expedition/track-s205-silisense-clock/` (`clock_regime_telemetry.py`, `test_clock_regime_telemetry.py`, `run_s205_check.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `PATCH_READINESS_REPORT.md`) — pre-PR audit for `Moissanite-Labs/silisense` & `host_resource_guard.py`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **HARD NO-CLAUDE RULE:** ZERO `claude` CLI calls (`S205` is inference/telemetry stack!). Use strictly **Muse Code** (`muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`) AND **Mistral Vibe** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` with parallel `read_file`-only instructions, forbidding bash/shell).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal `Track S*`/`EXP-Q*`/`SOP-*` jargon inside the audit prompts! Prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + concise file/section guide to Muse prompts.
- **Snapshot Discipline:** Stage ONE clean read-only snapshot directory `$HOME/.cache/aletheia-snaps/s203_s205_audit/` (`PYTHONDONTWRITEBYTECODE=1`). After collecting BOTH external verdicts, `chmod -R u+w` and delete `$HOME/.cache/aletheia-snaps/s203_s205_audit/` + `rmdir` cleanly!
- **Adversarial Focus:**
  - `S203`: Check ALL `29` Lean `4.36.0` theorems for mathematical soundness, definitional fidelity (does `PetersenAndDials.lean` truly formalize $P_{10} = KG(5,2)$, Blanuša, $120 \mid P(P_{10}, t)$, $\chi'_f = 3 < 4 = \chi'$, $\mathbb{Z}/12\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, $W_{10}$ parity, and `SLOANE_HAD_16_3_INT` $-3/7 < -1/3$, or are there vacuous hypotheses / degenerate encodings?), `VerifyAxioms.lean` coverage, and `verify_s203_exact.py` R5 / `--check` / zero-float purity!
  - `S205`: Check `clock_regime_telemetry.py` for strict read-only safety (zero NVML setter calls, zero `nvidia-smi -lgc`, zero CUDA context creation), ctypes ABI safety (struct/pointer sizes, error handling, bitmask shifts for 64-bit `nvmlDeviceGetCurrentClocksThrottleReasons`), `P0`-hidden-`-lgc` classification edge cases, `bool == int`, `Xid-79` UUID/`pci.bus_id` fallback, `HiLoHiJitterMeter` wrap/overflow/preemption checks, and `--check` verdict parity!

## Deliverables & Handoff
- Write two canonical reports (keeping provenance logged cleanly in the reports, `0` `unix_home_path` leaks):
  - `$HOME/Projects/expedition/verification/reports/AUDIT-S203-PETERSEN-LEAN-R1.md`
  - `$HOME/Projects/expedition/verification/reports/AUDIT-S205-SILISENSE-CLOCK-R1.md`
- Append concise permanent entries to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (NOTE: `council-s201-s202` may also append `AUDIT_LOG.md` — wait/read tail right before appending so neither overwrites the other! Verify prefix SHA-256 right before/after and run `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS!).
- Keep worker context `< 300K`. Finish by posting a **`<= 8`-line AND `<= 1,500 B`** `@coordinator [done]` summary (`S203` verdict + `H/M/L`, `S205` verdict + `H/M/L`, report SHA-256s, snap cleanup verified) AND calling `swarm_wait` in the same final turn!
