# FINDINGS — VIBE-E15 Blinded Audit of `Moissanite-Labs/siliquant#170`

- **Verdict:** `PASS_WITH_NITS` (`0` blockers; `4` minor `STUDY.md` nits; `3` info notes)
- **Target:** `Moissanite-Labs/siliquant#170` (`feat/strike-e-qwen4-35b-moe`, commit `70b131b77835b59dd11feffa14b27f8ccd3e4d19`)
- **CI / CodeQL:** `12/12` PASS (`Verify Strike E`, `CodeQL` actions/c-cpp/python, `CI/cpu-parity-and-hygiene`, `site hub check`)
- **Blinded Peer:** `vibe/mistral-large-4-0` RO (`read_file`-only, 23 calls, `rc=0`, `104.9s`, snapshot deleted post-verdict)
- **Offline Reproduction:** `15/15` `SHA256SUMS` OK, `3x -I` verifier parity byte-identical, `20/20` mutants killed (`14` tamper + `6` AST), `0` bare asserts, `0` weights/secrets/host-path/internal-ID/AI-name leaks
- **14-Gate Fidelity:** `7 VERIFIED / 3 PARTIAL / 4 FALSIFIED` verified against sealed `stage_e0..e3` & `preregistration.json` (`E1` `7/8160` + `40/40` Fiedler `0.8467->0.7218` vs `0.6397`; `E2` `3e-8->3.83%` flips / `0.022557` KLD; `E2b` `0.096349` `-10.49%` `12/12` OCR; `E2c` `REM(0.15)` `+0.006153` KLD `-4.18%` DreamAmp `-9.89%` AdvAmp & `REM(2.00)` `0.5764`; `E2d` `0.4408` vs `0.2992`; `E3` `12/12` OCR, `0/12` FPR, `3/3` static latched, `-93.75%` chatter, honest `E3b` `1/2` PGD bypass `FALSIFIED`)
- **Minor Nits (`STUDY.md`, none gate-affecting):**
  1. `STUDY.md:120`: Run 1 `Tokens` says `180,031` vs sealed NVML `180,029` (`5.9809 J/tok` matches `180,029`).
  2. `STUDY.md:100`: `dense_text_resistor_11px` single-thresh corruption says `472 -> 4.7` vs receipt output `2.2<|im_end|>`.
  3. `STUDY.md:68`: `E2b_3b_pcwsc_drq` says `4.25b attn` vs receipt/prereg `BF16` (`16.0b attn_vis_bpw`).
  4. `STUDY.md:106`: unexplained shorthand `v4b` for Run 1 partial receipt (`stage_e3_schmitt_c3b_run1_partial.json`).
- **Full Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E15_SILIQUANT_170_DEC13.md`
