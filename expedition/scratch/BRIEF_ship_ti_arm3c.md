# Brief: `@ship-ti-arm3c` — Push Sealed `Arm 3C` (`qwen4-max` R2 PASS `0 P0 | 0 P1`) to `Moissanite-Labs/transverse-interp`

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (and `AGENTS.md` Rules 4, 14, 15, 20).

## Sealed Source (DO NOT MUTATE `expedition/`!)
- Source: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/`
- Audit verdict: **`qwen / qwen4-max` R2 PASS (`0 P0 | 0 P1 | 2 cosmetic P2`)** (`0/0/0/0` C2 overlaps across `480/96/128` prompts & `4,440/928/1,120` tokens, `31/31` R5 PASS, `3x -I` bit-identical, `audit-check` PASS).
- Export clean public copy into `Moissanite-Labs/transverse-interp` under `cross-family-stitching/` (strip any internal expedition IDs `Track S*`/`EXP-Q*`/`KG_*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#5xxx` and local host paths in public docs/README while preserving exact honest metrics, scripts, verdict/report parity, and zero weights/`.npy`/`.pt`/`__pycache__`!).
- Update root `README.md` cleanly: replace the old "pending audit" `tr_eap` steering confound note with the sealed `cross-family-stitching/` results (C1 `tr_eap` leak catch: EAP-free `tdt_skew_curl` `0.0-8.3%`, EAP clears 3 IOI cells `p=0.0045`; leak-free C2 `Gemma-4-E2B <-> Qwen2.5-1.5B`: `sR` `R^2=0.1956/0.1938` vs `W_lin` `0.9292/0.6630`, strict `k<m` `P_obl` `0.8800/0.5086`, FP self-swap `100%` vs LT `3.1%`, `Q->G` `d13` KL `0.17 / 93.0%` Top-1, `mKNN` vs swap `rho=-0.479/-0.397` with NW-HAC/block-perm/circ-shift p-values).
- Verify `isPrivate == false` & `code-scanning/default-setup` (standalone `gh` commands with `BypassSandbox: true`, zero chaining!), run `audit-check --safety-scan --include-host-hygiene` on staged repo copy, commit & push to `main`, verify **GitHub Actions CI + CodeQL GREEN**, and post a concise verified update comment on `Moissanite-Labs/transverse-interp#1` (0 internal IDs/host paths/secrets!).
- Save receipt to `$HOME/Projects/expedition/scratch/PR_TI_ARM3C_RECEIPT.md` (`audit-check` PASS), append `verification/AUDIT_LOG.md`, and close via `post_message` (`<=8L`) + `swarm_wait`.
