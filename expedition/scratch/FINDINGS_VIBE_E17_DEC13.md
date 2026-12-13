# VIBE-E17 Digest — Moissanite-Labs/siliquant#171 (`82347b3`)
- **Verdict:** `PASS_WITH_NITS` (`0` blockers; `1` minor CI rounding drift; `4` info notes).
- **Live CI:** `12/12` checks PASS (`CodeQL`, `Verify Goedel-Prover-V2-8B`, `CI/cpu-parity-and-hygiene`, `hub-check`).
- **Offline Check (`check.sh` 5/5):** `0` bare asserts, `20/20` `SHA256SUMS` OK, `3`-mode parity OK, `13/13` mutants killed (`100%`), `WEIGHTS=0`, `0` host/internal-ID/AI/`WC_PRIV` leaks.
- **Exact Claims Verified:** `2,400` proofs (`160` D0 + `2,240` D1–D2), `0` accepted axiom violations (`2` disallowed-axiom rejections in `Arm5`/`Arm5b`), `Arm5` `9/80` `Pass@1` (`+3/-0` vs `Arm0`) & `11/80` `Pass@4`, `Arm3 ⊂ Arm2 ⊂ Arm1 ⊂ Arm0` (`5⊂6⊂8⊂10/80`), `Arm3` `73.89x` KLD / `14.27x` loop cliff, `Arm5b` `7/80 == 7/80` collapse, `$5.2448/$5.30` spend & honest `Arm6..8`/teardown budget-stop framing.
- **Minor Nit (`STUDY.md:35`):** `Arm5` `Pass@4` Wilson 95% CI printed as `[7.86%, 22.97%]`, whereas exact `wilson_ci_95(11, 80)` is `(0.078547, 0.229671)` -> `[7.85%, 22.97%]` (`+0.01 pp` lower-bound rounding drift).
- **Info Notes:** Theorem names in `STUDY.md:35,45-47,53` map via `by_module` counts (`record_id` only in JSON); `63` in `STUDY.md:17` is `117 - 54`; `8.19B` (`STUDY.md:3`) is external metadata; `site/build_hub.py` is outside PR diff (CI green).
- **Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E17_SILIQUANT_171_DEC13.md`
