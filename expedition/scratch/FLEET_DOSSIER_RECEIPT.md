# Track S254 (`EXP-Q122`) — Unified 6-Model Fleet Dossier & M6-v2 R2 Closure Receipt

- **Date:** `2026-12-01` · **Mode:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU, `WEIGHTS=0`/`ELF=0` in `expedition/`)
- **M6-v2 `muse` R2 Audit (`M6_V2_R2_AUDIT_MUSE_SUMMARY.md`):** **`CONDITIONAL`** (log `sha256:ff0c936c260238e7`; `0` P0; `1` P1 CLI `p50`/`p99` mean duplicate + `3` P2 report drifts/unsealed prose); matches `vibe` R2 (`sha256:2b79cfb8a1babeed`, `CONDITIONAL`).
- **M6-v2 R2 Closure (`4/4` CLOSED, ZERO retrain):** synced `STAGE_M6_REPORT.md` (`train_wall_seconds=7.61 s` [`7.606534 s`], `max=1.4720 ms` [`1.471954 ms`]), removed unsealed per-seed R5 AUROC / MoE val-parity prose, implemented stdlib `_percentile()` per-prompt timing in `oracle_infer.py` + regression check in `test_harness_oracle.py`.
- **M6-v2 Re-Verification:** `test_build_oracle_corpus.py` (`14/14 ×3 -I`) PASS · `test_harness_oracle.py` (`25/25 ×3 -I`) PASS · `sha256sum -c SHA256SUMS` (`6/6`) OK · `audit-check --safety-scan` PASS (`4/4` files, `0` leaks/asserts/paths).
- **Combined 6-Model Fleet Totals (`M1`–`M6`):** **`2,116,343`** promoted params · **`2,589,997 B` (`2.4700 MiB`)** INT8 weights (`2,609,813 B` = `2.4889 MiB` incl. M1 `libhoming_cx.so`) · CPU `p50` **`0.2021–3.0611 ms`** (sum `4.9300 ms`) · `p99` **`0.2096–7.2306 ms`** (sum `11.4566 ms`) · train wall sum **`131.94 s`** · **`194`** tests (`×3 -I` = `582` runs) · **`36/36`** release `SHA256SUMS` OK.
- **Fleet Dossier Gate:** `aletheia audit-check FLEET_SCIENTIFIC_REPORT.md --safety-scan` **`PASS`** (`0` leaks, `0` bare asserts, `0` raw home paths; `46/46` embedded 64-char SHA-256 hashes disk-verified).
- **`FLEET_SCIENTIFIC_REPORT.md`:** `c3d009aaa20286a6e895f88317e480e35bb5250171e082c3b11d9cb27ef080fc` (`49,908 B`)
- **`M6_V2_R2_AUDIT_MUSE_SUMMARY.md`:** `512d460f59bc7e95d77baf1e28054905167eae8cbc7c939198bbf9ff918627f7` (`1,779 B`)
- **`STAGE_M6_REPORT.md`:** `603b4dd1546e2ba39d1668ebf6bc629116e6a8323c598238b436c101f89a6bcb` (`10,073 B`)
- **`oracle_infer.py`:** `2ce344d7b84bfbbc268a0347726b1f102df97cd8ccc018b24428d30693d054ed` (`19,867 B`)
- **`test_harness_oracle.py`:** `bca23a7eac3cdce14346b51a386925aee1b5278f93a0b0dffdcdced619ced7cc` (`27,554 B`)
- **Authority Boundary:** Strictly advisory; Tier-0 symbolic hygiene (`H1`–`H4`), `audit-check`, and Lean 4 kernel remain sole accept authority.
