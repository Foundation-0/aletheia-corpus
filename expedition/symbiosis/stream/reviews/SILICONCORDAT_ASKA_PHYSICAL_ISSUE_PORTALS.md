# Law-1b Portal Mining & Actionable-Issue Triage: `siliconcordat` & `aska-physical`

**Date:** `2026-11-22` | **Mode:** Strictly Read-Only (`0` GitHub writes, `0` PR comments, `0` pushes) | **Visibility Gate:** All audited repositories verified `public` (`isPrivate=False`).

---

## Executive Triage Matrix

| Org / Repo | Issue / Portal | Live Branch / Ref Pin | Verified Against Code? | In-Flight PRs | Classification | Recommended Action |
|---|---|---|---|---|---|---|
| `siliconcordat/.github` | `#5` (*2026-11-19 session weave*, updated `2026-11-22T15:02:15Z`) | `16` comments (latest `11:36:29Z` Cross-Org Status Update + `15:02Z` update) | Active hub thread tracking T1–T25 + Cave Expedition Waves 1–3 | Downstream PRs across 15 repos (`0` merged into default branches yet from Pass 5) | Planning portal | Keep synced; pull concrete uncontested fixes from `exo` / `warp` |
| `siliconcordat/exo` | `#8` (*SIM attempts & baseline probes unverified*) | `origin/main @ cb78b860` (`40/40` tests pass `-B`/`-O -B`, `skipped=2`) | **YES — LIVE REPRODUCED** | **None (`0` PRs touching `sim.py`/`cli.py`; only `#6` docs open)** | **Clean surgical pure-stdlib fix** | **#1 NEXT PR TO BUILD** (zero conflicts, pure stdlib, crisp ledger-receipt contract) |
| `siliconcordat/warp` | `#16` (*Stage 3 fixed readable 9 canaries & unqualified receipt*) | `origin/main @ e3899d3e` (`58/58` tests pass `-B`, `skipped=1`) | **YES — LIVE VERIFIED** | None for `#16` (`#14 @ ef7c292d` touches `cli.py`/`verifier.py` for `#10`) | Clean pure-stdlib fix (minor blueprint/CLI surface) | **#2 NEXT PR** (coordinate `cli.py`/`verifier.py` cleanly with Draft PR `#14`) |
| `siliconcordat/warp` | `#15` (*`N^2` Cauchy-Schwarz stack tax; `composed_certificate` cannot relax it*) | `origin/main @ e3899d3e` | **YES — LIVE REPRODUCED** | **Open Draft PR `#17 @ e3bd8ed1`** (`studies/expedition-bareiss-gram-cert/`) | Blocked on `#13` before wiring into live Stage 2 | Keep `#17` ready; wait on `#13` before replacing worst-case bound |
| `siliconcordat/warp` | `#13` (*Stage 2 trusts self-declared integers without reading GGUF / `lora.alpha`*) | `origin/main @ e3899d3e` | **YES — LIVE VERIFIED** (`0` GGUF/`alpha` reads in `src/`) | None (`#14 @ ef7c292d` only enforces Stage 1 SHA-256 hashing of `adapter_path`) | Architectural / cross-repo (`weft`+`warp` binary GGUF reader) | Defer behind `#8`/`#16`; requires GGUF v3 parser + exact integer norm recomputation |
| `aska-physical/dock` | `#8` (*Plan for passing lattice results into hardware repos*) | `origin/main @ 59294c76` + `9` public hardware repos | **YES — LIVE AUDITED** (**`cfrp-masts` status stale vs today's `#3`/`#4`!**) | `fibral-rigidity#3,#5` (Draft), `cfrp-masts#4` (Open), `funi-frame#4` (Open), `optifab#12,#13` (Open) | Multi-repo coordination tracker (P1–P6) | Update `cfrp-masts` row once `#4` lands; P3/P5 remain open on `funi-floors`/`cfrp-truss`/`venturi-collars`/`impedence-analyzers` |
| `aska-physical/optifab` | `#14` (*Five known defects in the plant model*) | `PR #13 @ 5c0bca42` vs `origin/main @ 74d68ea1` (`main` is v0.2.0; defects live on `#13`) | **YES — ALL 5/5 LIVE REPRODUCED & RECOMPUTED** | **None yet** (explicitly deferred to a post-`#13` PR) | **Split:** Defects `1, 2, 4` (+ `3a` no-op guard) = clean exact-math/Lean fixes; Defects `3b, 5` + re-run cost = owner design decisions | Stage post-`#13` exact-math PR for Defects `1, 2, 4` (+ `3a`) once `#13` merges and owner picks re-run vs replay policy |

---

## Cluster 1: `siliconcordat` Portal Findings

### 1.1 `siliconcordat/.github#5` (Master Weave Portal)
- **State:** `OPEN`, `updatedAt: 2026-11-22T15:02:15Z`, `16` comments (`#0–#2` `@orda-aska`/`@ahrazzle` on `2026-11-20` launching the 6 initial draft PRs and linking `aska-physical/dock#8`; `#3–#15` Cave Expedition master indexes through `2026-11-22T11:36:29Z`).
- **Pass 5/6 status recorded in body:** `41` issues and `21` PRs across `15` repos; `0` Pass-5 fixes merged into default branches yet; `aletheia` set as verification method from `2026-11-21`.
- **Open issues across `siliconcordat/warp` and `siliconcordat/exo`:**
  - `warp`: `#10`, `#11`, `#12` (Stage 1 trust chain), `#13`, `#15`, `#16` (Stage 2–3), `#6`, `#7` (live llama/numpy), `#1–#4` (plans). Open PRs: `#9` (docs), **`#14 @ ef7c292d`** (Draft, `@orda-aska`, updated `2026-11-22T16:47:34Z`, addresses `#10` via `require_adapter_file: bool = True` in `src/warp_modeld/cli.py` `+1` and `src/warp_modeld/verifier.py` `+14/-8`), **`#17 @ e3bd8ed1`** (Draft, addressing `#15` via `studies/expedition-bareiss-gram-cert/`).
  - `exo`: **`#8`** (SIM memory unverified outcomes/probes), `#7` (`src/exo/bridge.py:49-60` thousandths float32 rounding), `#5` (numpy import), `#1–#3` (plans). Open PRs: **only `#6`** (`docs/contextual-compute @ dcd07b78`). Zero PRs touch `src/exo/sim.py`, `src/exo/cli.py`, or `src/exo/bridge.py`.

### 1.2 `siliconcordat/exo#8` — **LIVE REPRODUCED on `origin/main @ cb78b860`** (Recommended **#1 Surgical PR**)
- **Baseline health:** Pure Python `>=3.10` stdlib (`pyproject.toml:11-12`, `dependencies = []`). Existing `unittest` suite passes `40/40` (`skipped=2`, `1.19s` `-B`, `1.34s` `-O -B`).
- **Exact code pins on `cb78b860`:**
  - `src/exo/sim.py:19,22-67`: `SIMAttempt` fields are `['base_checkpoint_sha', 'corpus_sha', 'domain', 'files', 'fixed', 'missed', 'outcome', 'predicted', 'round_id', 'timestamp_utc', 'what']` — **zero evidence/receipt digest field**.
  - `src/exo/sim.py:184-207`: `SIMMemory.record_attempt` checks only `outcome in VALID_OUTCOMES` and `attempt.predicted.strip()`, then appends any caller-claimed outcome (`"improved"`, `"regressed"`, `"neutral"`, `"failed"`) directly to disk and `AppendOnlyLedger` (`sim_attempt_recorded`) with zero verification of an evaluation receipt.
  - `src/exo/sim.py:237-246`: `BaselineProbe` fields are `['rule_id', 'passed_natively', 'regression_detected', 'peer_conflict', 'observed_corpus_sha', 'notes']` — **zero evidence/receipt digest field**.
  - `src/exo/sim.py:282-346`: `CrossGenerationPlanner.plan_upgrade` / `_classify` directly acts on unverified caller claims:
    - `L327-329`: `regressed_rounds >= 2 and rec.rule_kind == "preference"` -> `"escalate_human"` (`"repeated_preference_regressions"`).
    - `L336-338`: `rec.rule_kind == "model_workaround"` and `probe.passed_natively` -> `"retire_candidate"` (`"new_checkpoint_passes_natively_without_workaround"`).
    - `L321-324`: `probe.peer_conflict` / `probe.regression_detected` -> `"escalate_human"`.
  - `src/exo/cli.py:111-143`: `exo plan-upgrade` loads `--probes` raw JSON directly into `BaselineProbe` with zero `--ledger` flag or receipt lookup.
- **Live reproducer output on `cb78b860`:**
  - Registered `rule.no-hallucinated-cite` (`model_workaround`) and `rule.style-pref` (`preference`); injected forged `outcome="improved"` (no eval) and two forged `outcome="regressed"` attempts (no eval), plus unbacked `BaselineProbe("rule.no-hallucinated-cite", passed_natively=True)`.
  - Result: `plan_upgrade` emitted `action='retire_candidate'` for `rule.no-hallucinated-cite` and `action='escalate_human'` (`repeated_preference_regressions`) for `rule.style-pref`, with `ledger.verify_chain() == []` (`['sim_rule_registered', 'sim_attempt_recorded', 'sim_rule_registered', 'sim_attempt_recorded', 'sim_attempt_recorded']`).
- **Surgical Pure-Stdlib Fix Blueprint (Why #1):**
  - Scope: `src/exo/sim.py`, `src/exo/cli.py`, `tests/test_sim_capabilities.py` (+ new `tests/test_sim_evidence_verification.py`). Zero external deps, zero open-PR conflicts, zero cross-repo schema breaks.
  - Contract:
    1. Add `evidence_receipt_sha256: Optional[str] = None` to `SIMAttempt` and `BaselineProbe` (strict 64-hex validation when present).
    2. Add `AppendOnlyLedger.get_by_sha256(entry_sha256: str) -> Optional[LedgerEntry]` (or verify helper in `src/exo/ledger.py` checking `verify_chain() == []` and binding `event_type`, `rule_id`, and `base_checkpoint_sha`/`new_checkpoint_sha` + `corpus_sha`).
    3. Fail closed by default (`require_evidence: bool = True`, matching `@orda-aska`'s `warp#14` `require_adapter_file: bool = True` pattern):
       - `SIMMemory.record_attempt` rejects any non-`"pending"` outcome unless backed by a verified `AppendOnlyLedger` evaluation receipt (`sim_eval_result` / `evaluation_receipt`) matching `(rule_id, base_checkpoint_sha, corpus_sha, outcome)`.
       - `CrossGenerationPlanner.plan_upgrade(..., ledger=..., require_probe_evidence=True)` refuses unbacked `BaselineProbe` decisions (`passed_natively=True`, `regression_detected=True`, `peer_conflict=True`) unless backed by a verified ledger probe receipt (`sim_baseline_probe`) bound to `(rule_id, new_checkpoint_sha, active_corpus_sha)` and matching boolean flags.
       - Wire `--ledger` into `exo plan-upgrade` (`src/exo/cli.py:111-143`) and reject unbacked JSON probes when ledger evidence is missing or tampered.
    4. Must-fail controls: missing digest, non-existent digest, tampered ledger chain, mismatched `rule_id`/`checkpoint_sha`/`outcome`, bool-as-int / empty string smuggling, and `pending` attempt allowed without eval receipt.

### 1.3 `siliconcordat/warp#16` — **LIVE VERIFIED on `origin/main @ e3899d3e`** (Recommended **#2 Surgical PR**)
- **Baseline health:** Pure Python `>=3.11` stdlib (`pyproject.toml:11-12`, `dependencies = []`). Existing `unittest` suite passes `58/58` (`skipped=1`, `17.7s`).
- **Exact code pins on `e3899d3e`:**
  - `schemas/verifier-canaries.json:1-85`: Fixed static list of exactly `9` prompts (`pres-01`..`pres-04`, `dom-01`..`dom-03`, `cross-01`..`cross-02`).
  - `blueprints/sandbox/landlock-policy.json:8-15`: Explicitly places `"/etc/warp/canaries"` (`L13`) inside `"read_only"` — the exact path configured in `schemas/modeld-config.example.json:7` (`"canary_suite_path": "/etc/warp/canaries/verifier-canaries.json"`), exposing every prompt to sandboxed agent tools.
  - `src/warp_modeld/canary.py:587-813`: `ExternalCommandCanaryRunner` ALREADY exists and enforces opaque stdout JSON (`suite_sha256`, `preservation_passed == preservation_total >= min_preservation`, non-empty `outcomes`, slot flush).
  - `src/warp_modeld/verifier.py:81,94-103`: `WarpModeld.__init__` accepts `canary_runner_override`, YET `src/warp_modeld/cli.py:30-68` (`_cmd_serve`) unconditionally instantiates `CanarySuite.from_verifier_file` (`L38-41`) and never passes `canary_runner_override` (`L55-67`), leaving `ExternalCommandCanaryRunner` unreachable via CLI/config.
  - `src/warp_modeld/verifier.py:471-492`: Mount ledger receipt `details` (`L479-491`) logs `canary_suite_sha256`, `preservation_passed`, `preservation_total`, `canaries_passed`, with **no field distinguishing fixed readable suite passes from opaque held-out external verifier passes**.
- **Why #2 behind `exo#8`:** Clean pure-stdlib fix (wire `external_canary_command` in `cli.py` + `schemas/modeld-config.example.json`, move `/etc/warp/canaries` from `read_only` to `explicit_deny` in `blueprints/sandbox/landlock-policy.json`, add `canary_evidence_kind` = `"fixed_static_suite"` vs `"opaque_external_command"` to `CanaryResult` & Stage 4 mount receipt, update `tests/test_blueprints.py` + `README.md`), but `src/warp_modeld/cli.py` and `verifier.py` are concurrently touched by `@orda-aska`'s Draft PR `#14 @ ef7c292d` (updated `2026-11-22T16:47:34Z`), making `exo#8` completely conflict-free right now.

### 1.4 `siliconcordat/warp#15` — **LIVE REPRODUCED on `origin/main @ e3899d3e`** (In-Flight Draft PR `#17`)
- **Exact code pins:** `src/warp_modeld/certificate.py:420-503` (`verify_stack_division_free`):
  - `L467-484`: For `len(items) > 1`, computes `cauchy_upper_num = n_adapters * total_scaled` (`L482`) and enforces `cauchy_upper_num / common_den <= bound` (`L483`), restricting each equal adapter to `joint_bound / N^2`.
  - `L486-495`: `composed_certificate` is checked **after** `L467-484` has already raised `CertificateError`, so passing a valid `composed_certificate` can never relax the worst-case rule.
- **Live reproducer output on `e3899d3e`** (`S = 2^20`, `single_bounds = joint_bounds = 1/1`, unit scales `1/1`):
  - `N=1`, `each=1/1`: `plain=PASS`, `with_composed=PASS`
  - `N=2`, `each=1/2`: `plain=REJECT (2097152/1048576 > 1/1)`, `with_composed=REJECT (same)`; `each=1/4`: `PASS`
  - `N=4`, `each=1/4`: `plain=REJECT (4194304/1048576 > 1/1)`, `with_composed=REJECT (same)`; `each=1/16`: `PASS`
  - `N=8`, `each=1/8`: `plain=REJECT (8388608/1048576 > 1/1)`, `with_composed=REJECT (same)`; `each=1/64`: `PASS`
- **Status:** Draft PR **`siliconcordat/warp#17 @ e3bd8ed1`** already adds the fraction-free Bareiss Gram stack certifier under `studies/expedition-bareiss-gram-cert/`. Wiring it into `verify_stack_division_free` to *replace* the worst-case bound depends on `#13` (reading real GGUF factors rather than trusting self-declared composed numbers).

### 1.5 `siliconcordat/warp#13` — **LIVE VERIFIED on `origin/main @ e3899d3e`** (Larger Lift)
- **Exact code pins:** Zero occurrences of `"gguf"` or `"alpha"` anywhere in `src/warp_modeld/*.py`.
- `src/warp_modeld/certificate.py:87-177,309-417`: Stage 2 verifies only canonical `cert_sha256` and four self-declared integers (`frobenius_sq_scaled`, `spectral_norm_sq_scaled`, `leakage_energy_scaled`, `max_safety_dot_sq_scaled`) without opening `adapter_path` or checking `adapter.lora.alpha == rank`.
- **In-flight `#14 @ ef7c292d` scope check:** Confirmed `git diff origin/main..pr14 -- src/` only enforces `report.adapter_file_verified` (Stage 1 SHA-256 of `adapter_path`, closing `#10`), leaving `#11`, `#12`, and `#13` completely open.

---

## Cluster 2: `aska-physical` Portal Findings

### 2.1 `aska-physical/dock#8` — Live Cross-Repo Audit (`origin/main @ 59294c76`)
- **`dock` repo state (`59294c76`):** Static showcase site with 3 subpages (`funi-floors-dock.js`, `funi-frame-dock.js`, `optifab-dock.js` — note `optifab-dock.js` still reflects `v0.2.0`). Open issues: `#5` (Fuse the two Docks) and `#8` (Lattice-to-hardware plan).
- **Live P1–P6 & hardware repo status vs `dock#8` (`2026-11-20` snapshot):**

| Thread | Target Repo(s) | `dock#8` (`2026-11-20`) Claim | Live GitHub State (`2026-11-22`) | Gap / Next Step |
|---|---|---|---|---|
| **P1** | `aska-physical/fibral-rigidity` | `verify.py` fails clean re-run (`<1e-15` rounding); `-O` ignores shear control; Draft PR `#3` fixes it | Open Issues `#2`, `#4`; **Draft PR `#3 @ cbd092ea`** (updated `2026-11-22T17:37:24Z`) | Still unmerged Draft; awaits independent review |
| **P2** | `aska-physical/fibral-rigidity` | Draft PR `#5` adds 2-bar length-box interior instability (`0.9, 1.1`) | **Draft PR `#5 @ 4753275f`** (updated `2026-11-22T16:06:10Z`) | Still unmerged Draft; awaits independent review |
| **P3** | `aska-physical/cfrp-masts` | Claimed *"Checker passed on a clean re-run, including under `python3 -O`. The rejection flags are the measurements."* | **STALE — LIVE FINDING:** Issue **`#3`** opened today (`2026-11-22T16:06:13Z`): *"Under `python3 -O`, `verify.py --write` records a certificate whose stiffness claim is false"*; **PR `#4 @ ba3221cf`** (non-draft, `16:10:16Z`) open to fix & close `#3` | `dock#8` table needs update once `cfrp-masts#4` is reviewed & merged |
| **P3** | `aska-physical/funi-frame` | Not re-run | Open **PR `#4 @ d3e3cb6b`** (non-draft, `2026-11-22T16:11:01Z`: `v0.1.1: report unlocked compute in IT power; add the sorption re-cooling limit`) + Issues `#1–#3` | Still needs P3 empty-receipt / 1-ppm perturbation audit |
| **P3** | `funi-floors`, `cfrp-truss`, `venturi-collars` | Not re-run | `0` open PRs (`funi-floors` 6 issues, `cfrp-truss` 1 issue, `venturi-collars` 2 issues) | Open for P3 conformance audit (issue before patch per `dock#8` rule) |
| **P4** | `aska-physical/dock#8` | First-sort table in body | Body unchanged since `2026-11-20` (`cfrp-masts` row now stale) | Human principal signs any org-profile wording change |
| **P5** | `aska-physical/impedence-analyzers` | Queued (fit-span vs orthogonal injected defect) | `0` open PRs; open Issues `#1`, `#2` | Queued; open issue before patch |
| **P6** | `aska-physical/graph-fab` | Hold until `verify.py` exists | `0` open PRs, `0` open issues, unchanged since `2026-11-16` | Hold per P6 |

### 2.2 `aska-physical/optifab#14` — All 5 Defects Verified Verbatim Against `optifab#13 @ 5c0bca42`
- **Branch comparison (`origin/main @ 74d68ea1` vs `PR #13 @ 5c0bca42`):**
  - `origin/main @ 74d68ea1` is `v0.2.0` (`formal/PlantGate.lean` has the margin-vector gate only, `formal/SPEC.md` is `62` L, `verify.py` is `1,329` L).
  - `PR #13 @ 5c0bca42` (`v0.3.0`, `+4,408/-337` across `32` files) adds the integer plant model, 15 Lean theorems (`formal/PlantGate.lean` `270` L, `formal/PlantGate/Spec.lean` `133` L, `formal/PlantGate/Proofs.lean` `419` L), Python mirror (`formal/tests/oracle.py` `173` L, `loop.py` `230` L), and both recorded proposer runs (`results/model_ledger.json`, `results/model_ledger_2.json`).
  - All 5 defects are explicitly disclosed in `pr13:formal/SPEC.md:90-99` (*"Known defects in the model"*) and `pr13:docs/MODEL.md:364-380`, and reproduced below by executing `pr13:formal/tests/oracle.py` directly on `pr13:results/ledger.json` (`start = {pcm_kwh: 2500, capture_ppm: 850000, wall_u_mw: 132, floor_kw: 600, shed_ppm: 300000}`, `limit = 1_000_000`, `budget = 64`).

| Defect | Exact Code Pins (`optifab#13 @ 5c0bca42`) | Live Independent Recomputation (`pr13` exact integers) | Category: Exact-Math Fix vs Owner Design Decision |
|---|---|---|---|
| **1. Objective outage constant offset** | `formal/PlantGate.lean:196-212` (`utility` & `objective`: `- utility p shedP * tOut`); `formal/tests/oracle.py:98-113` | `utility(0) = 381.514 kW` fixed overhead subtracted even at `shed=0`. No-shed `12` outages = **`914,237`** vs `0` outages = **`914,218`** (`+19 ppm` bonus for outages). With fix `utility(full) - utility(full - shedP)`: no-shed delta = **`0 ppm`** (`914,218` vs `914,218`); start **`914,228 -> 914,210`** (`-18 ppm`); seeded final **`919,009 -> 918,990`** (`-19 ppm`); both model runs **`919,548 -> 919,529`** (`-19 ppm`). | **CLEAN EXACT-MATH FIX** (zero ambiguity; shifts published numbers ~`18–19 ppm`, requires re-run or replay decision from `#14`) |
| **2. Outage margin omits `qFix`** | `formal/PlantGate.lean:172-173` (`outageNum = p.pIt * (1000000 - g.shed) * sc.outMin`); `formal/tests/oracle.py:80-81`; `docs/MODEL.md:150-156` | `qFix(start) = 212,706,640,000 uW` (`212.707 kW`) = **`70.902 kWh`** over `20 min`. For `pcm=2400 kWh, shed=30%`: IT heat = `2,333.333 kWh`, IT+`qFix` = **`2,404.236 kWh`**. Current `outageMargin` = **`972,223 ppm`** (`PASS <= 1e6`); adding `qFix * outMin` gives **`1,001,765 ppm`** (`FAIL > 1e6`). Start genome (`2500 kWh`) shifts **`933,334 -> 961,695 ppm`**. | **CLEAN EXACT-MATH FIX** (add `qFix p g * sc.outMin` to `outageNum`, update `RidesThrough` + `docs/MODEL.md §4`; shifts margins & ledgers) |
| **3. Equal objective accepted & charged** | `formal/PlantGate.lean:232-234` (`accepts`: `objective p sc s.1 <= objective p sc cand`); `formal/tests/oracle.py:129-132`; `loop.py:136` | `100` identical proposals from start -> **`64` accepted, `remaining_budget = 0`**, zero design change. Seeded ledger (`results/ledger.json`): `50` entries, **`45` `ok`**, **`30/45` (`66.7%`) equal-objective** (hardware headroom-opening steps). | **SPLIT:** **3a (`cand != held` no-op guard)** = clean mechanical fix. **3b (non-decreasing headroom at equal objective or headroom term in `objective`)** = **OWNER DESIGN DECISION** (tied directly to `optifab#6`, where both model runs freeze at `floorMargin = 999,215 ppm`, `785 ppm` from limit). |
| **4. Missing `WellFormed` input predicate** | `formal/PlantGate.lean:144-145,259-270`; `formal/PlantGate/Spec.lean:128-133`; `formal/PlantGate/Proofs.lean:100-153,413-419`; `verify.py` | `shed_ppm = 2,000,000` -> `outage_margin = -1,333,333` with `outageNum = -200,000,000,000,000 <= 150,000,000,000,000 = outageDen` (`RidesThrough` vacuously `True`). `floor_kw = 0` -> `floor_margin = 10,000,000` (sentinel `TOP`); at `limit = 10,000,000` with `lo.floor_kw = 0`, `design_step` returns **`verdict = 'ok'`**. | **CLEAN LEAN + PYTHON SPEC HARDENING** (add `WellFormed p sc` + `limit < 10_000_000` + `inBounds p.lo p.hi start` to `loop_keeps_physics` and check in `verify.py`; zero shift to valid runs) |
| **5. Symmetric distance refuses safer moves & blocks unsafe-start repair** | `formal/PlantGate.lean:22-33,54-60,227-228`; `formal/PlantGate/Spec.lean:43-58`; `formal/tests/oracle.py:120-133` | Start `pcm 2500 -> 5000 kWh`: `outage_margin` falls **`933,334 -> 466,667`** (delta `466,667 > start headroom 59,652`) -> refused as **`'distance'`**. Unsafe start `pcm=1000 -> 2500`: `unsafe_margin = 2,333,334`, `headroom = -1,333,334` -> repair refused as **`'radius'`**. | **OWNER DESIGN DECISION + NEW LEAN THEOREMS** (choose one-sided rising-margin distance `sum max(0, c_i - b_i)^2` vs strict-improvement monotonicity exception, plus whether unsafe-start repair mode should exist; requires replacing `distSq` theorems in `Spec.lean`/`Proofs.lean`) |

---

## Ranked Next-PR Recommendation

1. **Immediate #1 Cleanest Surgical Pure-Stdlib Fix PR: `siliconcordat/exo#8`**
   - Pure Python stdlib (`0` deps, `40` tests in `1.2s`), `0` conflicting open PRs, crisp self-contained trust boundary (`src/exo/sim.py`, `src/exo/ledger.py`, `src/exo/cli.py`), directly closes a live-reproduced forged-outcome / unbacked-retire vulnerability with exact ledger-receipt verification and `100%` mutation-testable guards.
2. **Immediate #2 Pure-Stdlib Hardening PR: `siliconcordat/warp#16`**
   - Pure Python stdlib (`58` tests), wires existing `ExternalCommandCanaryRunner` into `cli.py`/config, removes `/etc/warp/canaries` from sandbox `read_only` in `landlock-policy.json`, and tags mount receipts with explicit canary evidence kind. Coordinate `cli.py`/`verifier.py` cleanly around `@orda-aska`'s Draft PR `#14`.
3. **Sequenced Post-`#13` Exact-Math PR: `aska-physical/optifab#14` (Defects `1`, `2`, `4`, plus optional `3a`)**
   - Wait for `optifab#13` to merge (or owner go-ahead on re-run vs replay policy and `#6` headroom design) before touching `PlantGate.lean` and regenerating `results/ledger.json` + `results/model_ledger{,_2}.json`. Leave Defects `3b` and `5` for explicit owner design sign-off.
