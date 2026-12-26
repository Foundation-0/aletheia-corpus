# LPI-318 receipt: Aletheia systems pass (2026-12-24)
Status: done, all gates green. Nothing committed or pushed. `AGENTS.md` untouched (23,994 B). Details and full SHA-256s: `ALETHEIA_EVOLUTION_REPORT.md`.

| Median latency | Before | After |
|---|---:|---:|
| `aletheia diagnose` | 4,336 ms | 1,158 ms |
| `reanchor_receipt.py` (earlier baseline) | 4,522 ms | 1,320 ms |
| `kaizen_mechanical_sync --dry-run --skip-corpus` (earlier baseline) | 5.1 s | 2.0 s |
| `epistemic_health_check.py` | 454 ms | 192 ms |
| Hooks before every model turn (sum of 4) | 443 ms | 161 ms |
| `portal_ingest_interpose.py` | 269 ms | unchanged (no worthwhile gain) |

**Fixed:** autopeel erased `--mark-peeled` made during a scan; closing a terminal orphaned workers; a heavy job always cut the pool to 2 (now up to 4 when memory allows,
not yet seen with a real GPU job); clock-dependent `test_surprise_baseline`; `members.json` misread by `sop12_guard.py`.
**New:** `schur_eig_router.py` 862f0ce324a4c067 (exact, cost-normalised experiment ranking); `runtime_doctor.py` 276af729230a3fbd (hook latency, orphaned slots).
**Correction to the brief:** SEIG-4 self-shielding does not hold for a fixed list of candidates (a counterexample keeps 2% of the signal). The router takes a noise range and flags sensitive choices.
**Changed scripts (SHA-256, first 16):** autopeel 2af8a00d05f989af, epistemic 40d91a310b69fa44, ext_worker_run 00e1927bc123bdc4,
host_resource_guard a0c0136dfe1e7778, post_compaction 32af396e0699426f, sop12 c8ac5841f562e3c6, sop26 e4ae96269e5642fa,
deterministic_safety_pre 4bc338407c6799d0, lean_stop_guard 34350da47e8d85d9; engine: `__init__` f9d276996251799a, audit_check c8174acc8a8080d1, cli 0e155a93da83ba03, diagnose cc570efe7a6f8786.

**Gates:** the original 9/9 plugin test files pass, 12/12 with new ones (161 tests) in each of 3 modes; engine 317/317; `agy plugin validate --strict` RC=0; diagnose HEALTHY 100.0;
reanchor RC=0; sync self-test RC=0; 0 bare asserts, 0 `__pycache__`.
**Still failing, not from today:** `select_pareto_model.py --selftest` 23/28; it tests the live provider database and needs a frozen fixture.
**Backup:** `~/.cache/aletheia-kaizen/backups/lpi318-opus56-evolution/` (restore `ext_worker_run.py` from `post-nous/`, or the Nous migration is lost).

**Next, for approval:** (1) claims linked to recorded runs and artifact hashes in SQLite, since `HEALTHY` does not verify claims today; (2) log every external worker's outcome, then route on
measured success; (3) run workers under systemd so timeouts survive a killed launcher, and replay 20 past decisions through the router before relying on it.
