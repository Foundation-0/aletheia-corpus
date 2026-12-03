# Sync Receipt: Portals 382–392 (`sync-portals-382-392`)

- **Worker:** `@sync-portals-382-392` (`engineer`, CPU-only, `CUDA_VISIBLE_DEVICES=""`, `0` edits to `$HOME/Projects/wc-opti`, `$HOME/Projects/wc-spec`, or `$HOME/Projects/transverse-interp`)
- **Timestamp (UTC):** `2026-12-03T10:48:15Z`

## 1. Verified Inputs (Reports & Acyclic DAGs)
- **Portals 382–385:**
  - `$HOME/Projects/expedition/scratch/PORTAL_382_385_REPORT.md` (`sha256:c398ba942fec0e0cdf389aebe0cf1f5c5243e8df3cafc8045a7397b666b955d6`)
  - `$HOME/Projects/expedition/scratch/PORTAL_382_385_DAG.json` (`sha256:8c9201f28d786b19a8260305e11c8b52043ca59e247fd579debacd4fa020c7f0`, `46` nodes [`4` D0/`26` D1/`16` D2], `45` edges, `acyclic: true`)
- **Portals 386–389:**
  - `$HOME/Projects/expedition/scratch/PORTAL_386_389_REPORT.md` (`sha256:af82cc17f2c5efb60b7680cf77d9e63e0819cfe02b717303d0f464cb79759248`)
  - `$HOME/Projects/expedition/scratch/PORTAL_386_389_DAG.json` (`sha256:3e21797495cc5659e9b47e7fd7787e073658011fb9f41b73a34f81f116acf4da`, `50` nodes [`4` D0/`26` D1/`20` D2], `46` edges, `acyclic: true`)
- **Portals 390–392:**
  - `$HOME/Projects/expedition/scratch/PORTAL_390_392_REPORT.md` (`sha256:623bc44c361eabd7afa50dbe996021278e0773ce361c8dc103f300b675e421f4`)
  - `$HOME/Projects/expedition/scratch/PORTAL_390_392_DAG.json` (`sha256:e40bd9b499056bdcf4e364af23c75708f0745260111adfed812225e525b2f6ac`, `50` nodes [`3` D0/`32` D1/`15` D2], `49` edges, `acyclic: true`)

## 2. Append-Only Ledger SHA-256 Pinning (`0` Prefix Truncation)
| Ledger File | Pre-Sync Bytes & SHA-256 | Post-Sync Bytes & SHA-256 | Safety Scan (`audit-check --safety-scan --include-host-hygiene`) |
|---|---|---|---|
| `$HOME/Projects/expedition/cartography/frontier_portals.md` | `1,256,551 B` / `47e4d1213aa35262ff5a085353921b6a0fd09612513d471ff84de7d9dc3f836e` | `1,274,114 B` / `b982adb9fa89fd5e0407fea81e534e71a8c8b93337792bd0bd09159955a36e0d` | `0` new leaks / `0` safety findings (`5` unchanged legacy leaks; staged block `PASS`) |
| `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` | `438,251 B` / `eb223f34b12fd876e2d021ce4b742474a7c6c9d1c4b08ac82208d1b8d3ce8558` | `448,086 B` / `30b63974685755f4b2a9d73587c4cda08ce968db75f178f38c132063520c2a94` | **`PASS`** (`0` leaks, `0` safety findings, `0` CRLF) |
| `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` | `119,942 B` / `17c69b9777477c2abe3b1b87d17bbc7e6ebbcaa6eab3be7e814ca38c9948ec04` | `124,312 B` / `f241bb5537551de84842cb138c43c8723b6a6bbca39211f86b5727d587499372` | **`PASS`** (`0` leaks, `0` safety findings, `0` CRLF) |
| `$HOME/Projects/expedition/verification/AUDIT_LOG.md` | `3,211,734 B` / `bd48807920302f6393a1cbcc15c53dde44d25f7bfffa2363b7aa657e516bbb77` | `3,213,548 B` / `8a003e58b031394297b34658cffe27c62b69b0a239e6d233c08e2ec565966e67` | `--safety-max-file-bytes 33554432`: `0` new leaks / `0` new safety findings (`385`/`30` unchanged legacy counts; staged row `PASS`) |

- **Quarantine & `Law 4/5` Highlights:** `P388` (`CassOnMars/rhoboat`) & `P389` (`QRI` / `Costs of Embodiment`) explicitly marked **`license:null` QUARANTINE — 0 code reuse**; `NO_FORCED_BRIDGE` walls enforced on every portal; `11` prioritized `Law 4: N0` experiments (`EXP-P382-ANDOR-INIT-GUARD`, `EXP-P384-LEJEPA-GAUGE`, `EXP-P385-MODULEDATA-AUDIT`, `EXP-P386-GRH-PLACE-CHECK`, `EXP-P387-BW16-HAD16`, `EXP-P387-TI-SAE-GAUGE`, `EXP-P388-JACOBI-DFT-LEAN`, `EXP-P389-PLANAR-CROSSING-IO`, `EXP-P390-ANTIDOOM-GUARD`, `EXP-P391-WEAKVAL-APP-A`, `EXP-P392-BASE-AGAIN-ROOFLINE`) + `EXP-P383-EXTRACT-SPEC` queued; `SOP-22` `U-1..U-5` cards highlight `P387 BW_16(2Z^16+RM(1,4)) <-> PR#6 unnormalized H_16` and `P382/P385/P390 -> wc-spec` + `P387/P390/P392 -> wc-opti` convergence.

## 3. `aletheia diagnose` Output
- Command: `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose $HOME/Projects/expedition`
- Result: `status=RELAPSE_DETECTED` | `health_score: 81.7` | `alert_count: 3` | `warning_count: 0` (identical pre- and post-sync; `0` new alerts/warnings).
- `CS-01..CS-12` (automated checks evaluated by `aletheia diagnose`):
  - `CS-01 Static-Map Trap`: `CLEAR (risk=0)`
  - `CS-02 Premature Dismissal Bias`: `CLEAR (risk=0)`
  - `CS-03 Language Smuggling`: `CLEAR (risk=0)`
  - `CS-04 Substitution Shadow`: `CLEAR (risk=0)`
  - `CS-05 Glass Gate`: `ALERT (risk=100)` *(legacy `check_015`, `probes/fractals/*`, `probes/gravity/probe4`, `optimal_inertia_rank.py`)*
  - `CS-06 Local-Optimum Closure`: `CLEAR (risk=0)`
  - `CS-07 Provenance Inflation`: `CLEAR (risk=0)`
  - `CS-08 Compute Leakage`: `CLEAR (risk=0)`
  - `CS-09 Finite-Sample / Support-Truncation Mirage`: `CLEAR (risk=0)`
  - `CS-10 Sparse-Collision Denominator Collapse`: `ALERT (risk=60)` *(legacy `check_031`)*
  - `CS-11 Unit-Gauge / Radix Fragility`: `CLEAR (risk=0)`
  - `CS-12 Trust-Boundary Shadow`: `ALERT (risk=60)` *(legacy `check_057`)*
- `CS-13..CS-31` Note: `aletheia diagnose` automates `CS-01..CS-12` (`CS-13..CS-31` are SOP/governance/tool gates; separate read-only `CS-25` run `aletheia_value_capture_audit.py --no-check-live-gh --quiet --json` reported `CS25_STRANDED_VALUE_ALERT` with `stranded_tracks: []` / `stranded_count=0`).

## 4. Team Issue Signposts (`weft-loom` 5–8 Line Style)
- `gh repo view Foundation-0/wc-opti --json isPrivate` -> `{"isPrivate": true}`
  - Posted 6-line convergence comment: `https://github.com/Foundation-0/wc-opti/issues/1#issuecomment-7375787311`
- `gh repo view Foundation-0/wc-spec --json isPrivate` -> `{"isPrivate": true}`
  - Posted 5-line convergence comment: `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7375788099`
- Both comment drafts verified `PASS` (`0` leaks, `0` safety findings, `0` internal IDs) via `aletheia audit-check --safety-scan --include-host-hygiene` prior to posting; temp staging dirs removed cleanly.
