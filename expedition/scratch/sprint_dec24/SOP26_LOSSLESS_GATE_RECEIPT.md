# SOP-26 lossless gate receipt · LPI-346 · 2026-12-25

## SHA-256

- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` — `6c1070c27b8d931785750e32aeeac64d7f0194838cf9cca2bcbd42823d4110e4`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tests/test_lossless_coverage_gate.py` — `419ba2371b0f66bed963a1b7b99d69cc3ace283a2454c600ca7e4cbb4f11f9a6`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` — `57e3d4aab6cfc5d9f5b923b0420cec47a155d29f29ae0b3e2747363faec3b145`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` — `3bfd1b3ee50f1cd43f4f3ee9a4d295157f2e15420a639cc5fa537c892db6e52d`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` — `5bef50267aad069abba1e69d43a60a78240c2651c84f115981fdbe79ec4e1bbd`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` — `cea926f7b05bcebb0d05c3362eac063a49bbb10d4e1317379d6f92970fbe7234`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/tests/test_ext_worker_pgroup.py` — `b80a342ee603743758f58dfd575214f115e046107d6e82a0055bb728f4804bdf`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` — `56841842a7740444e70f065f1ef96683d0f36b97f9c29477b4914b6ef533500d`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` — `daee1011fa4f3696ae4e5e7fc0461b6275f4379c415a6d2a93866d352927d962`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` — `d85a5fbfb62f7c6659e2637da2db02208fd7771e6a016250a0323862e8d4d33d`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/lossless_coverage_gate.py` — symlink to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py`; target SHA-256 above.

## Verification

- `AGENTS.md` is 23,464 B (<24,000 B). `py_compile` 6/6. Zero bare asserts in production and zero Python warnings.
- `-I -B`, `-I -O -B`, `-I -B -W error` each passed gate 12/12, worker 7/7 and selector 28/28 + live DB 9/9. Identical gate test stdout SHA-256 `32a4a791dc19126a2624382e5c3cfd15ac879f8f49234cf3610991b1471dae09`.
- EIM-1 full sources (3 Lean files, `retro_checks.py`, `DAUGHTER_SITE_FORENSICS.md`): harvested=128, matched=7, `SILENTLY_DROPPED=121` (rc=1). With fixture accounting, `SILENTLY_DROPPED=0` (rc=0). Ledger SHA-256 `5b87b0917ae99b42bf042e95ad38a967a6bfecc206d2463bca4da4eca064a1aa`.
- Focused Lean pair: harvested=35, matched=7, `SILENTLY_DROPPED=28` (rc=1); accounted=28, drops=0 (rc=0). `/tmp/eim1_t0_test.jsonl` SHA-256 `ac3e3743a53bd6fe6d78e57977aa8a2cbaebbacb0ba4b565e6fc609684308f84`.
- Both runs used `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`. Full failing JSON SHA-256 `8b68c1ec4759dc2dbce8a9d8eae84855a37fb54783465469d3622801d58829e6` (identical across three modes).
- Selector: fast-engineering #1 `commandcode/tencent-hy4.1-flash` P1, with Hermes fallback verified; mega-context #1 `opencode-go/subq-savant-1.5` P1. `opencode models` lists Savant 1.5.
- Worker rc=2: `[ROUTING-GUARD] opencode-go/hy4-flash is retired (LPI-346).` Other legacy variants also rc=2.
- Worker rc=0: CommandCode `tencent/hy4.1-flash` dry run printed `route=PASS h4=PASS`. Bare `hy4.1-flash` and Hermes `tencent/hy4.1-flash` also passed.
- Worker rc=0: OpenCode `opencode-go/subq-savant-1.5 --sweep-4m` dry run printed `route=PASS h4=PASS`. Missing sweep opt-in or using Nous returned rc=2.
- Process-group tests verified SIGTERM/SIGHUP, timeout rc=124, normal-exit cleanup and Devin auth preflight cancellation.
- `kaizen_mechanical_sync.py --skip-corpus --dry-run` rc=0, `conservation=n/a ledgers=0 unpaired=0`; existing epistemic check reported `ALERT a1/w1`. Paired telemetry fixtures verified `OK` and `DROPPED:1`.
- `agy plugin validate --strict` PASS. `aletheia diagnose [REDACTED_SECRET:unix_home_path]/Projects/expedition` HEALTHY 100.0, 0 alerts, 0 warnings.
- Verification logs and exact dropped-claim reports are in `/tmp/sop26-verify.ZI16gx`. Worker routing checks used dry runs and a catalog lookup.
