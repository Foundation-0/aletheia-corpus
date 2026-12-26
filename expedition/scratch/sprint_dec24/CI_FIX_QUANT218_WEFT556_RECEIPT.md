# CI fix receipt — `Moissanite-Labs/quant#218` + `Moissanite-Labs/weft#556`

- NO `git push` performed here; both worktrees stay intact until coordinator pushes and removes them.
- `quant#218`: worktree `/tmp/quant_fix218_wt` (from `[REDACTED_SECRET:unix_home_path]/Projects/siliquant`, `Moissanite-Labs/quant`, branch `feat/dory2-exact-parallel-rollback-and-wy`), old HEAD `c3599e3776d123fd604911810224b4cd74ede364`, new HEAD `1abc84acf6efc76b9c6b0713492615b8913ac5df` (`Signed-off-by:`).
- `quant#218` commit: `chore(hub): refresh docs/data.json for Dory-2.0 Stage 2B PR` updating `docs/data.json` and `docs/hub.html`.
- `quant#218` local tests PASS: `python3 -I -B site/build_hub.py` (RC=0), `python3 -I -B site/build_hub.py --check` (RC=0), full `cpu-parity-and-hygiene` (`make test-3mode` -> `R4_3X_ISOLATED_PARITY_PASS=1`, `perm/test_permlib.py` 46 tests OK, `--check` OK, `site/test_build_hub.py` 43 tests OK, `make clean`), `site-hub-check` equivalent PASS.
- `weft#556`: worktree `/tmp/weft_fix556_wt` (from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_paired_rope_pr`, `Moissanite-Labs/weft`, local branch `fix556-dco`, PR branch `feat/crystalspinor-v2-a3-causal-quant-fploss`), old HEAD `466c648cd0cc23941b51e68754c1d0554614fecf`, new DCO-signed HEAD `03746e68b6471be83656193af0b1b766a44c0810`.
- `weft#556` local tests PASS: `1/1` PR commit has matching `Signed-off-by:`, `.github/scripts/test_check_dco.sh` 15/15 PASS, `.github/scripts/check-dco.sh` "All commits are signed off.", lane/test-coverage checks PASS; tree SHA `70f298e3...` identical to `466c648c` (torch verifier not re-run locally; torch absent in system Python 3.14).
- Receipt notes fixed: `DEC25_WAVE2_SEAL_RECEIPT.md` (`b15dd1e01` pushed to `origin/corpus/sync-2026-12-24-clean`) and `WEFT_AND_E1_STEIN_RECEIPT.md` (`790aef0490` -> `466c648c` -> `03746e68`).
- Coordinator standalone pushes (run in order, then remove `/tmp/quant_fix218_wt` and `/tmp/weft_fix556_wt`):
  1. `git -C /tmp/quant_fix218_wt push origin HEAD:feat/dory2-exact-parallel-rollback-and-wy`
  2. `git -C /tmp/weft_fix556_wt push --force-with-lease=feat/crystalspinor-v2-a3-causal-quant-fploss:466c648cd0cc23941b51e68754c1d0554614fecf origin HEAD:feat/crystalspinor-v2-a3-causal-quant-fploss`
