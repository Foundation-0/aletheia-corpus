# Aletheia evolution report (LPI-318, 2026-12-24)

Scope: systems only, no ML and no GPU. `rules/AGENTS.md` was not touched (23,994 B, same hash as the backup).
Nothing was committed or pushed. The engine repo (`feat/claims-lock-and-planted-faults`) also holds other sessions' uncommitted edits.

## 1. What shipped, with measurements

### Latency (median wall clock)

| Command | Before | After | How compared |
|---|---:|---:|---|
| `aletheia diagnose` on the expedition | 4,336 ms | 1,158 ms | old and new run alternately, n=3 each |
| `epistemic_health_check.py` | 454 ms | 192 ms | back to back, n=7 |
| Hooks before every model turn (4 hooks, sum) | 443 ms | 161 ms | back to back, n=7 |
| Hooks after a command that touches `scratch/` (2, sum) | 308 ms | 92 ms | back to back, n=7 |
| Hooks before a `run_command` call (2, sum) | 46 ms | 37 ms | back to back, n=7 |
| `reanchor_receipt.py` | 4,522 ms | 1,320 ms | baseline taken hours earlier, not alternated |
| `kaizen_mechanical_sync.py --dry-run --skip-corpus` | 5.1 s | 2.0 s | baseline is one earlier run |
| `aletheia --help` (what every subcommand pays) | 217 ms | 63 ms | back to back, n=5 |
| `portal_ingest_interpose.py`, real 15 kB input | 269 ms | unchanged | best idea gave 5% of one step; reverted |

The sync figure excludes the index rebuild that a real run does when inputs changed (web index 2.5-2.8 s, RAG 1.1 s).
An incremental index was considered and **rejected**: it would save at most about 3.5 s per compaction, at the price of a second code path that can drift from the full build.

Results are unchanged by the speedups. Old and new were compared on the live expedition, 520 synthetic expeditions, 400,000 fuzzed table rows,
85,757 counted `assert` statements (3,133 files), 150 synthetic scratch trees and 6 autopeel configurations: no differences.

### Bugs fixed

1. **Autopeel lost updates.** The hook read its state, scanned, then wrote the old copy back, so a `--mark-peeled` made during a scan was erased.
   State is now re-read under a lock. The new test fails on the old code.
2. **Closing a terminal orphaned workers.** `ext_worker_run.py` ignored SIGHUP while its worker ran in a separate session, so the launcher died and the
   worker kept its slot with no timeout. The new test gets exit -1 on the old launcher and 129, with the worker stopped, on the new one.
3. **Needless pool stalls (K-06).** Any heavy job cut the external pool to 2 slots, even with 16-19 GiB free; the recent coordinator transcript shows 27
   `EXT_CLI_POOL_FULL ... pool_cap=2` refusals. The guard now records what the heavy job reserved, measures what it has already allocated, sets the rest
   aside and allows up to 4 workers. If that cannot be measured, the cap stays 2. Low memory, memory pressure and load limits still win.
   Tested with a real guard and child process, but **not yet seen with a real GPU job**; jobs started before this change keep the cap of 2.
4. **`test_surprise_baseline`** compared a fixed date with the real clock. The test now pins the clock; the script's own 72-hour window was correct.
5. **`members.json`** in its `{"members": {...}}` form was misread by `sop12_guard.py`.
6. One bug was mine and was caught before shipping: on-demand imports made `aletheia audit-check` reject bytecode written by another subcommand. Fixed, with a test.

There are no stale locks to reap: the kernel drops a `flock` with its last holder. The real failure is a live worker whose launcher died (see below).

### New tools

- **`scripts/schur_eig_router.py`** ranks candidate experiments by `log(1+S)/(2 cost)` with exact fractions, updates after each completed probe, plans
  within a budget and handles several rival models by worst case. It reproduces the SEIG-1, 2, 3 and 5 values and matches an independent joint-Gaussian
  calculation on 60 random problems. Try `--example`, then `--input FILE`.
- **`scripts/runtime_doctor.py`** times every hook in `hooks.json` without touching real state, checks the hook contract, and reports worker slots whose
  launcher is gone. It only reports; it never kills.

### The brief's "NEVER hijacked" claim does not hold as stated

SEIG-4 proves that underestimating noise is harmless for a probe **designed freely** in the two-sensor model. The router chooses from a **fixed list**, and there it fails.
With true noise 1 and assumed noise 1/10000, a probe with signal 1/100 and no nuisance beats one with signal 1 and nuisance 1, and keeps 2% of the achievable signal.
In 20,000 random four-probe lists, a 100x underestimate picked a worse probe 2.3% of the time.
What is guaranteed is that more nuisance variance can never raise a probe's score. For uncertain noise, pass a range: the router says `stable` or
`noise_sensitive`, and in the second case picks the probe that loses least at either end. The treatise's section 2.4 should carry this limit.

### Gates

Plugin: 12/12 test files, 161/161 tests (138 unittest, 23 autopeel), in each of `-I -B`, `-I -O -B`, `-I -B -W error`. This is the original 9 files, 2 new ones and the
portal pagination test. Engine: 317/317. `agy plugin validate --strict` RC=0. `aletheia diagnose` HEALTHY 100.0. `reanchor_receipt.py` and
`kaizen_mechanical_sync.py --self-test` RC=0. No bare `assert` in any changed file and no `__pycache__` left.
One earlier run failed `test_05_lean_verify_and_audit_gate_live`, because another session held both Lean slots for over 15 s; it passed in every later run. That test is sensitive to machine load.

### Files (SHA-256)

Plugin paths are relative to the plugin root; `aletheia/`, `tests/test_fast_paths_lpi318.py` and `tests/test_aletheia_cli.py` are in the velocity engine.

```
862f0ce324a4c067e3daaea321ddf01fe9f88fa41180d14128cf12046fbc5561  scripts/schur_eig_router.py
276af729230a3fbd1ee190852704b81c897fe4345b7dde9bf18b3e2470eb1a9f  scripts/runtime_doctor.py
2af8a00d05f989afe8183944ed8c54a8a62154ea7c8bc4c839fa80d02a58df98  scripts/breakthrough_autopeel_check.py
40d91a310b69fa446b7f940c167cd350c69d8410f3dfcc913e3beb210d6e5639  scripts/epistemic_health_check.py
00e1927bc123bdc48f58803646ad488ce8c4dcfcc50b11a3f00498f29d3599f3  scripts/ext_worker_run.py
a0c0136dfe1e7778cf6f2a79920630365de5acb275c95594d42d2bb2d9305956  scripts/host_resource_guard.py
32af396e0699426f2e93b27a2ec3132cd4ca40c5b93ffad0dd4ea41fbe0dc0c1  scripts/post_compaction_reanchor.py
c8ac5841f562e3c6562797a48d6e35ab55a5cc2d8da59d8ed195fc802dc40996  scripts/sop12_guard.py
e4ae96269e5642fa6a6d290b8ae128d566c683221f1caf93149e10e59ac00748  scripts/sop26_oversight_guard.py
4bc338407c6799d0db6b9ef4ba453d195ee0b6ee91b854199ceece17892d0068  hooks/deterministic_safety_pre.py
34350da47e8d85d9518e99a4ab3bbd1d07880fb9f44cc5b462c57128934c7932  hooks/lean_stop_guard.py
3f98b8754a9bb1a73382db6e30b02cc80e2964d841b1db78f5b54c729afb3e26  tests/test_schur_eig_router.py
df43bb9bc4823baaf607764cabbbda0a0e1dff6f9e1e1977736afad91e09dddf  tests/test_runtime_doctor.py
bb35bae62d4c874a2d5455442cf91065e614fdb0242c1031250ed1d38fb6ef5a  tests/test_breakthrough_autopeel.py
0a241443a3a17bac7f149eaf0d169299afa30a52c046ce54172a53d00e3cb342  tests/test_dynamic_ext_cli_pool.py
61815bbdcc6a2e1fb9bac7278158427f887ca91b9555009ef154c3e568a1942b  tests/test_ext_worker_pgroup.py
f9d276996251799aa73984b6fe2cea9fe7ce282642f9daeb75f3a46bc7101fbf  aletheia/__init__.py
c8174acc8a8080d1dc0f23ed044dc5076a2e56ffcbfe2cd032aa2179e25b4eb8  aletheia/audit_check.py
0e155a93da83ba033d626dbe629dcaed4315f027c0d7e383b39903959c8832eb  aletheia/cli.py
cc570efe7a6f878693057b56fb472f68ea48bac5399bb8733daadd5eae6859bb  aletheia/diagnose.py
101faccff6608105a1b019f9ab8e424d25896eed607ed41404b82e1782d88888  tests/test_fast_paths_lpi318.py
4015c594265bdfdeff4732a1769c20e3dd7709b33a651958bf46b8a526c764dc  tests/test_aletheia_cli.py
```

Originals: `~/.cache/aletheia-kaizen/backups/lpi318-opus56-evolution/` (`plugin/`, `engine/`, `tools/`, `SHA256SUMS`). LPI-316 edited three files after that backup;
its versions are in `post-nous/`. To undo `ext_worker_run.py`, restore from there, or the Nous migration is lost.

## 2. What still limits the system

1. **A worker outlives its timeout if its launcher is SIGKILLed.** The timeout is enforced only by `ext_worker_run.py:788`, inside the launcher. The worker inherits the slot (`:781`), so
   it holds it until it exits by itself. Now visible through `runtime_doctor.py slots`, not prevented.
2. **The heavy lock can be released early.** `host_resource_guard.py:1872` treats the group as gone once its leader exits normally, so a background child still holding
   GPU or RAM loses the lock. The process scan and memory checks still catch most cases. Left alone because changing it could block jobs that daemonise on purpose.
3. **K-10 is named "claim witness" but does not check witnesses.** `epistemic_health_check.py` (`check_k10_claim_witness_spot`) tests one arithmetic floor for Holm p-values in the 20 newest
   reports. K-11 accepts the bare word "PASS" as evidence (`_CONVERGE_EVIDENCE_RE`). `HEALTHY 100.0` therefore means "no known bad pattern", not "claims verified".
4. **No record of how external workers performed.** `ext_worker_run.py` prints model, exit code, time and missing deliverables, then forgets them. Routing in `select_pareto_model.py` rests on
   hand-set tiers.
5. **`select_pareto_model.py --selftest` fails 5 of 28 checks (C05, C12, C14, C19, C26)**, the same before and after today. They test the live database, so they break whenever a provider's status
   changes; C12 (`:1383`), for example, assumes `opencode-go` was active. They need a frozen fixture, and someone to confirm the intended routing.
6. **Every hook is a new Python process**, about 16 ms before any work. Four per turn is a floor near 65 ms.
7. **State lives in large shared text files.** `frontier_portals.md` is 2.1 MB and `KAIZEN_CHANGELOG.md` 879 kB; `diagnose` re-reads 12.5 MB of prose every call (`diagnose.py:152`). `scratch/` has 8,196 entries and 134 GB.

## 3. Three proposals for approval

**A. Claims that point to evidence (first choice; it fixes item 3).** One SQLite file with claims, artifacts by SHA-256, and runs (command, inputs, outputs, exit code). A claim is
"verified" only if a recorded run produced the cited artifact and the artifact still has that hash. Markdown ledgers become generated views. Start with new claims only, next to the current files.
*Risk:* two sources of truth during migration. *Stop if* after two weeks fewer than half of new claims carry a run.

**B. Measured routing (fixes item 4).** The launcher appends one row per run: model, task type, time, exit code, deliverables present, and later whether the result survived review. Routing then
shows observed success rates with intervals beside the hand-set tier. Collect first; let data change routing only once a model has at least 30 reviewed runs per task type.
*Risk:* tasks are not assigned at random, so stronger models get harder work and look worse. Random assignment on a small share of cheap tasks is needed for a fair comparison.

**C. A supervisor for workers, and the router in the loop (fixes items 1 and 2).** A small systemd user unit per worker gives a timeout, memory limit and clean kill that do not depend on the launcher.
Queued experiments then carry a cost, a probe and a noise range, and `schur_eig_router.py` proposes the next one with the reason; a person approves GPU spending.
*Risk:* the ranking is only as good as the stated variances. Before trusting it, replay 20 past decisions and check that it would have reached the known verdict at lower cost.
