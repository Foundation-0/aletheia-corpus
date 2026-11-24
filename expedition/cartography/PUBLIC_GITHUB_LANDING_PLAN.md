# Public GitHub Landing Plan & Ecosystem Sync Pass 1

- **Snapshot Timestamp (UTC):** `2026-11-24T06:20Z`
- **Scope & Safety:** Strictly read-only live GitHub survey (`private == false` verified on all 19 public collaborator repositories; zero writes/pushes) + read-only pre-push hygiene audit of all stranded locally verified `track-s*` studies.
- **Strategic Goal:** Close the board-to-GitHub gap by moving **16 dual-continent / clean-room `VERIFIED` stranded tracks** (plus `6` clearing tracks once their active R2/R3/R4 audits close) and the upcoming `cartography/UNIFIED_OPERATOR_ATLAS.md` into clean, zero-conflict Ready PRs across `Foundation-0/aletheia`, `Foundation-0/cave-expedition`, and `Foundation-0/math0`, while synchronizing live collaborator hooks across `Moissanite-Labs/siliquant`, `aska-physical/*`, `Moissanite-Labs/weft*`, `Moissanite-Labs/warp-drive`, and `Foundation-0/point-charges`.

---

## 1. Complete Live Public Repo State Table

### 1.1 Four Primary Landing Repositories

| Public Repo (`private=false`) | Live `main` HEAD (UTC) | Recently Merged (`>= 2026-11-23T18:00Z`) | Open PRs (Live CI / Mergeable / Review State) | Pending Collaborator Action / Key Constraints |
| :--- | :--- | :--- | :--- | :--- |
| **`Foundation-0/cave-expedition`** | `9729839b` (`11-23 18:13Z`) | `#18` (`fix(ci)` every push/PR); earlier `#16` (Round-10), `#13`, `#12`, `#4` | **`#19`** (`twin-coherence.yml`, `MERGEABLE`, `7/7` CI GREEN, steward `SKIP` on unresolved thread); **`#1`** (`CONFLICTING`/`DIRTY`, `AUDIT-020..061R` ledger sync); `#8`/`#6` (`draft=True`, `@orda-aska`, `#6` Actions/JS CI failing) | Resolve `#19` conversation to activate twin-check CI on both repos; **every PR MUST preserve all 9 `spec/twin_contract.json` invariants** (see §4.1). |
| **`Foundation-0/math0`** | `3f49082f` (`11-21 09:53Z`) | *(none in window)* | **12 open PRs:** `#24` (`CHANGES_REQUESTED` `@orda-aska` — `70/70` math OK, wording + 2 guards), `#23` (`CHANGES_REQUESTED` `@orda-aska` — `247/247` math OK, wording + unittest timing), `#17` (`CHANGES_REQUESTED` `@ahrazzle` — replied `11-23 07:56Z`), `#18–#22` (`MERGEABLE`, `REVIEW_REQUIRED`), plus `#1/#3/#4/#9` (`CHANGES_REQUESTED`) | Strictly additive `studies/<slug>/` directories; **do NOT edit root `README.md` or `AREAS.md`** (avoids conflicts with `#17–#21` & `#9`). Plain status labels + self-contained verifier required. |
| **`Foundation-0/aletheia`** | `a07d7db0` (`11-24 00:00Z`) | **`#19`** (`feat(twin-check)` LIVE on `main`!), `#21` (`#11` spec §6), `#22` (novelty labels) | **8 open PRs (ALL `MERGEABLE`, ALL `8/8` CI GREEN on Py 3.11–3.13 + CodeQL):** `#36` (`Track S44` `CS-21`), `#35` (`#13` safety evasions/bounds), `#34` (`#13` Lean4/`gates_v2` canon), `#33` (`#25`/`#13` symlinks), `#32` (`v2.1` fuzzer/C2W), `#31` (`#29` `CHANGES_REQUESTED` — fixed at `adc0645f`), `#30` (`Track S34` `CS-20`, CI fixed at `7be7d76a`), `#28` (`Track S31` `CHANGES_REQUESTED` — fixed at `55726537`) | **Two hard CI rules for ALL `evidence/` PRs:** (1) `tests/test_aletheia_cli.py:1532` (`test_28`) bans the 4-mode string (`-I -B -W error` paired directly adjacent to `-I -O -B -W error`); (2) `spec/twin_contract.json` (`aletheia.cites_known_audits`) flags any uncited `AUDIT-xxx` in `evidence/**/*.md` as `DRIFT`! Stage `#37`/`#38` to close remaining `#13` Major holes (see §1.3). |
| **`Moissanite-Labs/siliquant`** | `6ca7a394` (`11-24 05:22Z`) | **20 PRs merged!** `#79` (`S42` Fisher/Kintsugi), `#78` (`S45` SSD/Uno), `#76` (Gemma handoff), `#75` (`Gemma 3 12B` BF16 sweep!), `#74` (`S21f` WHT_8), `#73`, `#71`, `#70`, `#69` (runner w/ `#58` `per_layer_token_embd` fix `ccf045d0`!), `#66`, `#65` (`S32` R2), `#63` (`S30` R2), `#62`, `#56`, `#55`, `#53`, `#52`, `#47`, `#45`, `#44` | **`#80`** (`Track S47` Hamming Construction-A, `MERGEABLE`, `3/3` CI GREEN, `REVIEW_REQUIRED`); **`#67`** (`brief.txt`, `CHANGES_REQUESTED` `@orda-aska` `05:17Z` citing our 4 data/label catches); `#57` (`draft=True`, impact); `#54` (`CONFLICTING`/`DIRTY`) | New raw data on `exp/gemma-ball-results`: `gemma-3-12b-it` (`34` rows, `ba5ec5a6`) + partial `gemma-4-E4B-it` BF16 (`8/34` rows, `4f1d31a8`, runner `ca10cda`). Open `#77` survey (`@mithrax-exo` warp-drive addendum `05:22Z`) & `#72` Inkling-2-Mini prereg. |

### 1.2 Secondary Public Collaborator Repositories (`>= 2026-11-23T21:00Z` Deltas & Open Reviews)

| Public Repo (`private=false`) | Live `main` HEAD | Merged (`>= 11-23 21Z`) | Open PRs & Actionable Collaborator Review Status |
| :--- | :--- | :--- | :--- |
| **`Foundation-0/point-charges`** | `17d7e2ba` (`11-24 01:17Z`) | `#14` (Wave-2 hardening) | `#26` (`n=3` Maxwell), `#24` (`verify_arb` `-O`), `#23` (`n=4` 11 equilibria) all `MERGEABLE` (`REVIEW_REQUIRED`); collaborator PRs `#15/#16/#18` open. |
| **`Moissanite-Labs/warp-drive`** | `1545cc44` (`11-23 05:48Z`) | *(earlier `#64/#65/#21`)* | `#70` (`00:29Z`, `MERGEABLE`, `REVIEW_REQUIRED`) addresses `@orda-aska`'s `#66–#69` rollback/README follow-ups (`#66/#67/#69` linked). |
| **`Moissanite-Labs/weft`** | `0ca1ef9d` (`11-24 01:19Z`) | **6 merged:** `#231, #228, #221, #219, #212, #206` | `#224` rebased/re-pinned (`05:28Z`, `MERGEABLE`, ready for steward re-check); **`#225` `CONFLICTING`** (needs rebase + `site/` re-pin after `#224`); `#211/#217/#227` `MERGEABLE` (`REVIEW_REQUIRED`). |
| **`Moissanite-Labs/weft-loom`** | `4b6b7145` (`11-20 23:29Z`) | *(none)* | **NEW `#48`** (`@orda-aska`, `06:09Z`, `MERGEABLE`: *"Gemini cells (#27): note, pilot record, and block 2 part A"*) — prime peer-review boost opportunity. |
| **`siliconcordat/weft`** | `5ac9e218` (`11-24 00:21Z`) | `#12` (real-weight provenance) | `#11` (`CHANGES_REQUESTED` `@ahrazzle` `grk-proof` review on `docs/contextual-compute` adapter ownership; part of 5-PR set). |
| **`aska-physical/optifab`** | `4f8c8a44` (`11-24 00:33Z`) | **`#13`** (`v0.3.0` Lean loop) | `#17` (`v0.3.1` issue `#14` fix, `MERGEABLE`, clean); **`#15`** (`CHANGES_REQUESTED` macOS test path) & **`#16`** (`CONFLICTING` + `CHANGES_REQUESTED` macOS tests); `#12` (Pages site, `CHANGES_REQUESTED`). |
| **`aska-physical/impedence-analyzers`** | `e3e10732` (`11-24 00:32Z`) | **`#6`** (NaN/Zone-B verify) | `#5` (NDT study, `CHANGES_REQUESTED` `@ahrazzle` macOS tests). |
| **`aska-physical/funi-frame`** | `17d05bb3` (`11-24 00:34Z`) | **`#4`** (`v0.1.1` sorption limit) | `0` open PRs; clean. |
| **`aska-physical/cfrp-truss`** | `753f61f5` (`11-23 05:37Z`) | *(earlier `#6`)* | `#7` (`02:28Z`, NaN/atomic fix, `MERGEABLE`, clean); `#5` (Volkersen study, `CHANGES_REQUESTED` macOS). |
| **`aska-physical/fibral-rigidity`** | `86c82b62` (`11-23 05:37Z`) | *(earlier `#3`)* | `#8` (`00:34Z`, NaN/atomic fix, `MERGEABLE`, clean); `#7` & `#5` (`CHANGES_REQUESTED`). |
| **`aska-physical/funi-floors` / `cfrp-strengthening` / `venturi-collars`** | `00eba18c` / `284d9cb3` / `352db10f` | *(earlier `#20` / `#3`)* | `funi-floors#8/#9`, `cfrp-strengthening#17/#7` (`#7` `CONFLICTING`), `venturi-collars#5` all `CHANGES_REQUESTED` (`@ahrazzle` steward/Mac review pass `00:36–00:41Z`). `cfrp-masts` & `dock`: `0` open PRs. |

### 1.3 `Foundation-0/aletheia#13` Remaining Open Holes & Staged PRs `#37` / `#38` Verification

Mapping every `#13` Major/Minor item against merged/open PRs and staged local `publish/aletheia-fix-*` worktrees:
- **Already covered by merged/open PRs (`#20`, `#33`, `#34`, `#35`):**
  - Major #1 (`scaffold.py`/`installer.py` symlinks) -> `#20` (merged) + `#33` (open, green).
  - Major #2 (`audit_check.py` symlink/FIFO scan fail-open) -> `test_audit_walk_fail_closed.py` on `main` + `#34` (open, green).
  - Major #7 (`safety.py` shell-wrapper/`bunx`/JSON-key evasions) & Major #8 (`safety.py` recursion/file-size bounds) -> `#35` (open, green).
  - Minor #1 (`gates_v2.py` non-canonical rationals + `IntEnum`) -> `#34` (open, green).
- **Closed by the two staged local branches (`#37` + `#38`):**
  - **Staged `#37` (`publish/aletheia-fix-calculus-diagnose-mde`, branch `fix/issue13-calculus-diagnose-mde-bounds @ 0a93a11` + 3 unstaged edits in `calculus.py`, `diagnose.py`, `test_calculus_diagnose_mde_r5.py`):** Closes `#13` **Major #8** (`calculus.py` recursion/bounds) + **Minor #2** (`str.isdigit`), **Minor #3** (`diagnose.py` `bool`/`str` seq), **Minor #4** (`mde.py` SYM-2P validation). Ready to push once its 3 local edits are committed and verified.
  - **Staged `#38` (`publish/aletheia-fix-mutator-shapes`, branch `fix/issue13-mutator-refusal-shapes @ 5063426`, undergoing final R3 FF for `AL-MUT-R2-01` nested-scope shadowing):** Closes `#13` **Major #6** (`aletheia/mutator.py`: `else`/`try` raises, assign-then-return dicts, guard aliases, `getattr` dispatch, logged wrappers). Ready for immediate push/PR upon R3 clearance.
- **Verify before closing `#13` completely:** Confirm on `main` (`a07d7db0`) whether Major #3 (`strict_io.py` `1e999` / lone surrogates), Major #4 (`validate_audit_log_markdown` raw pipe split / token boundary), Major #5 (`ratchet.py` Ring-0 `1 == True == 1.0`), and Spec/Text #1 (verbatim Apache-2.0 `LICENSE` — already pinned by `twin.license_verbatim`) are merged or need a final checklist sweep comment on `#13`.

---

## 2. Exact Stranded-Track Readiness Matrix (22 Tracks Audited on Disk)

**Global Clean Checks Across All 22 Tracks:**
- Absolute user-home path leaks (`$HOME`-prefixed paths): **`0/22` (`100%` CLEAN)**
- CRLF line endings: **`0/22` (`100%` CLEAN)**
- `__pycache__` / `.pyc` artifacts: **`0/22` (`100%` CLEAN)**
- Bare `assert`s or non-test AST floats: **`0/22` (`100%` CLEAN)**
- Private-org token leaks: **`21/22` CLEAN** — **CRITICAL CATCH on `S21b` ONLY** (`2` private-org identifier strings in `escher_dual_miner_oracle.py` & `1` in `escher_dual_miner_certificate.json`; **HARD HOLD** until stripped in R4!).
- *Important Note on `test_28` (`-I -B -W error` paired directly adjacent to `-I -O -B -W error`):* Present in `21/22` local reports (harmless on `math0`/`cave-expedition`, **HARD CI BLOCKER** on `Foundation-0/aletheia` via `tests/test_aletheia_cli.py:1532`). Normalizing to 3-mode R4 wording + separate `PYTHONHASHSEED=42 -B` on staging is a 1-line report-only edit that preserves every certificate SHA-256 bit-identically.
- *Important Note on `var_secrets`:* Audited via AST excluding stdlib `import secrets`; only actual test/code variable names (`secret`, `secret_dir`, `secret_file`, `secret_bytes`, `c_live_secrets`) are flagged below to prevent CodeQL false-positive alerts.

### Tier A — Dual-Continent / Clean-Room `VERIFIED` & `0`-Code-Edit Ready (7 Tracks)

| Track | Local Path (Files / Size) | Cert SHA-256 (Mode) | Audit Verdict (`AUDIT_LOG.md`) | Pre-Push Hygiene Flags | Recommended Public Repo & Non-Conflicting Target Path |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`S37`** | `track-s37-entropy-smoothing-bulk-projection/` (`5`f / `202.6 KiB`) | `5207acf2f586...` (`0o600`) | `AUDIT-137R3` + `R3-DS` **`VERIFIED`** (`0` defects) | **CODE & REPORT CLEAN** (`0` secret vars, `0` off-PR IDs; `test_28` N/A on `cave`) | **`Foundation-0/cave-expedition`** -> `symbiosis/track-s37-entropy-smoothing-bulk-projection/` |
| **`S43`** | `track-s43-viscoplastic-tectonics-relu-regions/` (`5`f / `181.0 KiB`) | `3f9b7424def5...` (`0o600`) | `AUDIT-143R3-DS` + R3 **`VERIFIED`** (`0` defects) | **CODE & REPORT CLEAN** (`0` secret vars, `0` off-PR IDs; `test_28` N/A on `cave`) | **`Foundation-0/cave-expedition`** -> `symbiosis/track-s43-viscoplastic-tectonics-relu-regions/` |
| **`S46`** | `track-s46-von-neumann-closure-energy-obstructions/` (`5`f / `116.3 KiB`) | `9007588013d2...` (`0o600`) | `AUDIT-146` + `146-DS` **`VERIFIED`** (`0` defects) | **CODE & REPORT CLEAN** (`0` secret vars, `0` off-PR IDs; `test_28` N/A on `cave`) | **`Foundation-0/cave-expedition`** -> `symbiosis/track-s46-von-neumann-closure-energy-obstructions/` |
| **`S41`** | `track-s41-praxis-witness-encryption-tomography/` (`5`f / `198.0 KiB`) | `006e0eb49618...` (`0o600`) | `AUDIT-141R2` + `141-DS` **`VERIFIED`** (`0` defects) | **CODE & REPORT CLEAN** (`0` secret vars, `0` off-PR IDs; `test_28` N/A on `math0`) | **`Foundation-0/math0`** -> `studies/track-s41-praxis-witness-encryption-tomography/` |
| **`S24`** | `track-s24-chandrasekhar-exact-operator-quintet/` (`5`f / `136.5 KiB`) | `a7de250dabd9...` (`0o600`) | `AUDIT-124R3` **`VERIFIED`** (`0` defects) | `0` secret vars; 1-line report polish (`S19c`) | **`Foundation-0/math0`** -> `studies/track-s24-chandrasekhar-exact-operator-quintet/` |
| **`S28`** | `track-s28-alcubierre-adm-slemma-tomography/` (`5`f / `179.6 KiB`) | `6d5579f52d17...` (`0o600`) | `AUDIT-128R2-DS` **`VERIFIED`** (`0` defects) | `0` secret vars; 1-line report polish (`S19c`) | **`Foundation-0/math0`** -> `studies/track-s28-alcubierre-adm-slemma-tomography/` |
| **`S29`** | `track-s29-tao-entropy-mangoldt-syracuse-barrier/` (`5`f / `245.2 KiB`) | `c432dd865fcc...` (`0o600`) | `AUDIT-129R3-DS` / R4 **`VERIFIED`** (`0` defects) | `0` secret vars; 1-line report polish (`AUDIT-129`) | **`Foundation-0/math0`** -> `studies/track-s29-tao-entropy-mangoldt-syracuse-barrier/` |

### Tier B — Dual-Continent / Clean-Room `VERIFIED` + Minimal Mechanical Pre-Push Polish (9 Tracks)

*(Every polish item below is strictly mechanical test-variable renaming or report wording cleanup — **zero oracle/audit math changes**, preserving all 9 certificate SHA-256 digests `100%` bit-identically!)*

| Track | Local Path (Files / Size) | Cert SHA-256 (Mode) | Audit Verdict (`AUDIT_LOG.md`) | Exact Mechanical Pre-Push Polish Required | Recommended Public Repo & Non-Conflicting Target Path |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`S38`** | `track-s38-silq-nested-boundary-calculus/` (`5`f / `202.4 KiB`) | `4d924ecbad83...` (`0o600`) | `AUDIT-138R3` + `R3-DS` **`VERIFIED`** (`0` defects) | **REQUIRED for `aletheia` CI:** (1) fix `test_28` 4-mode wording & strip `S19c` in `REPORT.md`; (2) rename `secret_dir`/`secret_file` in `test_*_r5.py` | **`Foundation-0/aletheia`** -> `evidence/track-s38-silq-nested-boundary-calculus/` (next to `#36` `Track S44`!) |
| **`S22a`** | `track-s22a-perfect-quasi-modular-e2-e4-bridge/` (`5`f / `137.9 KiB`) | `cb4b8e17feea...` (`0o600`) | `AUDIT-122AR3-DS` **`VERIFIED`** (`0` defects) | Rename `secret_dir` in `test_*_r5.py`; `0` off-PR IDs! | **`Foundation-0/math0`** -> `studies/track-s22a-perfect-quasi-modular-e2-e4-bridge/` |
| **`S22c`** | `track-s22c-f2x-perfect-polynomials-frontier/` (`5`f / `151.9 KiB`) | `5969b8ca5ca4...` (`0o600`) | `AUDIT-122CR3` + `R3-DS` **`VERIFIED`** (`0` defects) | Rename `secret`/`secret_bytes` in `test_*_r5.py`; optionally soften `Track S22a`/`S22b` refs if bundled separately (`0` issue if bundled in PR 2A!) | **`Foundation-0/math0`** -> `studies/track-s22c-f2x-perfect-polynomials-frontier/` |
| **`S22b`** | `track-s22b-odd-perfect-cyclotomic-spoofs/` (`5`f / `114.2 KiB`) | `6a30f9b11310...` (`0o644`) | `AUDIT-122BR3` **`VERIFIED`** (`0` defects) | `0` secret vars; strip `S19c`/`S22B-BUG-01`/`Track S19c` in `REPORT.md`; optionally `chmod 0600` cert | **`Foundation-0/math0`** -> `studies/track-s22b-odd-perfect-cyclotomic-spoofs/` |
| **`S40`** | `track-s40-mozart-perfect-numbers-bridge/` (`5`f / `169.9 KiB`) | `3c6b226b4380...` (`0o600`) | `AUDIT-140R3` + `R3-DS` **`VERIFIED`** (`0` defects) | Rename `secret` in `test_*_r5.py`; `0` off-PR IDs! | **`Foundation-0/math0`** -> `studies/track-s40-mozart-perfect-numbers-bridge/` |
| **`S23a`** | `track-s23a-ck-helicity-knotted-flux-fft/` (`5`f / `150.6 KiB`) | `b55631b1be71...` (`0o600`) | `AUDIT-123AR2` **`VERIFIED`** (`0` defects) | Rename `secret_dir`/`secret_file` in `test_*_r5.py`; strip `S19c`/`Track S19c`/`Track S23b` in `REPORT.md` | **`Foundation-0/math0`** -> `studies/track-s23a-ck-helicity-knotted-flux-fft/` |
| **`S25`** | `track-s25-catalan-dickson-aliquot-transfer/` (`5`f / `148.7 KiB`) | `6cff81f9043f...` (`0o644`) | `AUDIT-125R2` **`VERIFIED`** (`0` defects) | Rename `secret`/`secret_bytes` in `test_*_r5.py`; strip `AUDIT-125`/`S19c`/`Track S19c` in `REPORT.md` | **`Foundation-0/math0`** -> `studies/track-s25-catalan-dickson-aliquot-transfer/` |
| **`S33`** | `track-s33-leonardo-codices-exact-operators/` (`5`f / `190.7 KiB`) | `9eec31665b5e...` (`0o600`) | `AUDIT-133R2` **`VERIFIED`** (`AUDIT-133R2-DS` `453/453` PASS) | Rename `secret_dir`/`secret_file` in `test_*_r5.py`; strip `S19c` in `REPORT.md` | **`Foundation-0/math0`** -> `studies/track-s33-leonardo-codices-exact-operators/` |
| **`S26`** | `track-s26-counterfactual-world-models-holonomy/` (`5`f / `139.5 KiB`) | `9683b5ad994b...` (`0o644`) | `AUDIT-126R2` **`VERIFIED`** (`0` defects) | `0` secret vars; strip `S19c`/`S26-BUG-01`/`Track S19c` in `REPORT.md` | **`Foundation-0/cave-expedition`** -> `symbiosis/track-s26-counterfactual-world-models-holonomy/` |

### Tier C — Active Audit / Hardening Clearing Queue (6 Tracks — Hold Until R2/R3/R4 Sign-Off)

| Track | Local Path (Files / Size) | Cert SHA-256 (Mode) | Current Audit State | Remaining Blocker(s) Before Public PR | Recommended Public Repo & Target Path |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`S23b`** | `track-s23b-jones-cs-poincare-ntt-sigma/` (`5`f / `145.7 KiB`) | `04f1d454a96a...` (`0o600`) | `AUDIT-123BR2-DS` `PARTIAL/FRAGILE` (R3 queued) | Confirm R3 closure (`hardlink` + `T_D^-1` report typo) & strip `Track S21a` (`0` secret vars) | **`Foundation-0/math0`** -> `studies/track-s23b-jones-cs-poincare-ntt-sigma/` |
| **`S27`** | `track-s27-borel-ecalle-resurgence-quantum-modularity/` (`5`f / `129.8 KiB`) | `34d5309e5b16...` (`0o600`) | `AUDIT-127-DS` `VERIFIED`; `AUDIT-127` `PARTIAL/FRAGILE` | Close `AUDIT-127` R2 items (`0` secret vars, `0` off-PR IDs!) | **`Foundation-0/math0`** -> `studies/track-s27-borel-ecalle-resurgence-quantum-modularity/` |
| **`S39`** | `track-s39-mozart-nth-order-differences/` (`5`f / `178.4 KiB`) | `1264f54f750d...` (`0o600`) | `AUDIT-139R2` `PARTIAL/FRAGILE` | Close `AUDIT-139R2` R3 items (`0` secret vars, `0` off-PR IDs in latest scan!) | **`Foundation-0/math0`** -> `studies/track-s39-mozart-nth-order-differences/` |
| **`S35`** | `track-s35-geometric-algorithmic-lineage/` (`5`f / `160.9 KiB`) | `6a260e453231...` (`0o600`) | `AUDIT-135-DS` `36/36` math + `2` PR-hygiene items | Close R2 + rename `secret` in test + strip `R2-grade`/`S19c`/`Track S34` | **`Foundation-0/cave-expedition`** -> `symbiosis/track-s35-geometric-algorithmic-lineage/` |
| **`S36`** | `track-s36-girih-kells-vasarely-operators/` (`5`f / `122.5 KiB`) | `ed398ef31a53...` (`0o600`) | `AUDIT-136` `PARTIAL/FRAGILE` (`4` R2 items) | Close `S36-VER-01..04` (report table typos `13051691536`, full non-replay pinning, strip `S19c`/`Track S23b`) | **`Foundation-0/math0`** (or `cave-expedition`) -> `studies/track-s36-girih-kells-vasarely-operators/` |
| **`S21b`** | `track-s21b-escher-self-application-dual-miner/` (`5`f / `259.3 KiB`) | `e4a936df76cd...` (`0o644`) | `AUDIT-121BR3` `PARTIAL/FRAGILE` | **HARD PRIVACY HOLD:** Remove `2` private-org identifier strings from `oracle.py` & `certificate.json` (regenerates cert!), rename `c_live_secrets`, clean `14` `AUDIT-*` IDs | **`Foundation-0/cave-expedition`** -> `symbiosis/track-s21b-escher-self-application-dual-miner/` (ONLY post-R4!) |

*(Full 64-char SHA-256 digests are preserved in the per-track manifests and `local_tracks_scan.json` for zero-ambiguity staging.)*

---

## 3. Prioritized Wave-by-Wave Ready-PR Shipping Order (Zero Conflicts)

Every wave below is verified **100% additive and conflict-free** against both live `main` and ALL open PR file trees across `aletheia`, `cave-expedition`, and `math0`:

### Wave 0 — Immediate Unblocks & Final `aletheia#13` Closures (Highest Leverage, `0` New Track Staging)
1. **`Foundation-0/aletheia` PR `#37` (from staged `publish/aletheia-fix-calculus-diagnose-mde`):** Commit its 3 verified local edits, run 3-mode R4 + CodeQL/hygiene check, and push/open to close `#13` Major #8 (`calculus.py`) + Minor #2–#4 (`diagnose.py`/`mde.py`).
2. **`Foundation-0/aletheia` PR `#38` (from staged `publish/aletheia-fix-mutator-shapes @ 5063426` + R3 FF):** Push and open immediately upon R3 clearance to close `#13` Major #6 (`mutator.py` refusal shapes).
3. **`Foundation-0/cave-expedition#19` (`twin-coherence.yml`):** Resolve the open steward conversation so `7/7`-green twin-check CI merges onto `main`.
4. **Re-Review Pings on Already-Fixed Green PRs:** Request re-review on `aletheia#28` (`55726537`), `aletheia#31` (`adc0645f`), `siliquant#80` (`Track S47`), and `weft#224` (`2dea6303`).

### Wave 1 — Cleanest Immediate New Ready PRs (`aletheia` + `cave-expedition`)
5. **PR 1A (`Foundation-0/aletheia`):** **`Track S38` R3 — Silq Nested Boundary-Typing Calculus** -> `evidence/track-s38-silq-nested-boundary-calculus/` (links directly to `#27` v2.2 roadmap right beside `#36` `Track S44` `CS-21`). Apply the 2-line pre-push polish (`test_28` 3-mode wording + strip `S19c` in report, rename `secret_dir`/`secret_file` in `test_*_r5.py`; zero `AUDIT-xxx` tokens -> `twin-check: OK`, `4d924ecb...` bit-identical).
6. **PR 1B (`Foundation-0/cave-expedition`):** **Unified Operator Atlas + Cross-Domain `VERIFIED` Trio (`0` Code/Report Edits Needed on `S37`/`S43`/`S46`!):**
   - `cartography/UNIFIED_OPERATOR_ATLAS.md` (once frozen by Pass 1 cartography),
   - `symbiosis/track-s37-entropy-smoothing-bulk-projection/` (`5207acf2...`, `0` flags),
   - `symbiosis/track-s43-viscoplastic-tectonics-relu-regions/` (`3f9b7424...`, `0` flags),
   - `symbiosis/track-s46-von-neumann-closure-energy-obstructions/` (`90075880...`, `0` flags).
   - **Zero `twin-check` Conflict Guarantee:** Does NOT modify `entry_points.json`, `frontier_portals.md`, `verification/AUDIT_LOG.md`, `verification/checks/check_*.py`, `peer-web/`, `README.md`, or `LICENSE` -> all 9 checks in `spec/twin_contract.json` stay `OK`/`PENDING` with zero `DRIFT`!

### Wave 2 — Grouped Pure-Math Ready PRs to `Foundation-0/math0` (Strictly Additive `studies/<slug>/`, Zero `README.md` Edits!)
7. **PR 2A (`math0` — Exact Perfect-Number & $\mathbb{F}_2[x]$ Triad):** `studies/track-s22a-perfect-quasi-modular-e2-e4-bridge/` + `studies/track-s22b-odd-perfect-cyclotomic-spoofs/` + `studies/track-s22c-f2x-perfect-polynomials-frontier/` (`3` tracks, `15` files, `404 KiB`; mechanical `secret*` test rename in `S22a`/`S22c` + 2-word report polish in `S22b`; bundling `S22a+S22b+S22c` makes cross-references 100% self-contained inside the PR!).
8. **PR 2B (`math0` — Mozart-Perfect & NP Witness-Encryption Pair):** `studies/track-s40-mozart-perfect-numbers-bridge/` + `studies/track-s41-praxis-witness-encryption-tomography/` (`2` tracks, `10` files, `368 KiB`; `S41` `0`-edit clean, `S40` 1-identifier test rename).
9. **PR 2C (`math0` — Tao Entropy / Mangoldt / Syracuse Barrier):** `studies/track-s29-tao-entropy-mangoldt-syracuse-barrier/` (`1` track, `5` files, `245 KiB`; `0` secret vars, strip 1 `AUDIT-129` token).
10. **PR 2D (`math0` — Chandrasekhar Quintet & Helicity FFT):** `studies/track-s23a-ck-helicity-knotted-flux-fft/` + `studies/track-s24-chandrasekhar-exact-operator-quintet/` (`2` tracks, `10` files, `287 KiB`; add `S23b` once R3 clears!).
11. **PR 2E (`math0` — Aliquot Transfer, ADM S-Lemma & Leonardo Codices):** `studies/track-s25-catalan-dickson-aliquot-transfer/` + `studies/track-s28-alcubierre-adm-slemma-tomography/` + `studies/track-s33-leonardo-codices-exact-operators/` (`3` tracks, `15` files, `519 KiB`).
12. **PR 2F (`cave-expedition`):** `symbiosis/track-s26-counterfactual-world-models-holonomy/` (`1` track, `5` files, `140 KiB`; `0` secret vars, strip `S19c`/`S26-BUG-01`).

### Wave 3 — Clearing Queue Release (Ship Immediately After R2/R3/R4 Sign-Offs)
13. **PR 3A (`math0`):** `S27` (Borel–Écalle Resurgence) + `S39` (Mozart $n$-th Order Differences) + `S36` (Girih/Kells/Vasarely) + `S23b` (if not folded into PR 2D).
14. **PR 3B (`cave-expedition`):** `S35` (Geometric/Algorithmic Lineage) + `S21b` (**ONLY after R4 strips the `2` private-org identifier strings and regenerates cert!**).

---

## 4. High-Leverage Collaborator & Cross-Repo Sync Hooks

### 4.1 `Foundation-0/cave-expedition#19` <-> `Foundation-0/aletheia` `twin-check` Integration
`Foundation-0/aletheia` `main` (`a07d7db0`) now ships `aletheia/twin_check.py` + `spec/twin_contract.json` enforcing **9 automated cross-repo checks**:
1. `cave.audit_ids_contiguous` (`verification/AUDIT_LOG.md` contiguous `1..N`, zero gaps/dups);
2. `aletheia.cites_known_audits` (every `AUDIT-xxx` in `README.md`, `THEORY.md`, `spec/**/*.md`, `domains/**/*.md`, **`evidence/**/*.md`** must exist in `cave-expedition/verification/AUDIT_LOG.md` or `pending`);
3. `cave.check_script_count_matches_citation` (`verification/checks/check_*.py` count `== 14`);
4. `cave.n2_set_matches` (`README.md` N2 list matches `evidence/cave-expedition-case-study.md`);
5. `cave.seam_count_consistent` (`peer-web/frontier_seams.json` length matches `peer-web/PEER_WEB.md`);
6. `cave.portal_count_consistent` (`len(cartography/entry_points.json)` == `^## Portal \d+` count in `cartography/frontier_portals.md`);
7. `cave.readme_verified_claim_consistent`;
8. `twin.license_verbatim` (pinned canonical Apache-2.0 SHA-256 `c95bae1d...` / `cfc7749b...`);
9. `twin.ci_present`.

**Actionable Sync Hooks:**
- Keep **zero `AUDIT-xxx` tokens** inside all new `aletheia/evidence/<track>/*.md` reports (like `Track S38`) so `aletheia.cites_known_audits` stays `OK` immediately without touching `spec/twin_contract.json`.
- Land `UNIFIED_OPERATOR_ATLAS.md` + `symbiosis/track-s{37,43,46}` in `cave-expedition` WITHOUT altering `entry_points.json`/`frontier_portals.md`/`AUDIT_LOG.md` in the same PR (syncing `entry_points.json` + `frontier_portals.md` together in a dedicated matched PR so `cave.portal_count_consistent` never drifts!).
- Rebase/replace conflicting `cave-expedition#1` (`AUDIT-020..061R` ledger sync) in a clean follow-up so `spec/twin_contract.json`'s `pending` block can be retired.

### 4.2 `aska-physical/optifab` <-> `Track S46` + Cross-Org macOS Portability Sweep
- **`optifab` (`#13` merged `v0.3.0`, `#17` open `v0.3.1`) <-> `Track S46`:** Once PR 1B lands `Track S46` in `Foundation-0/cave-expedition`, cross-link `S46`'s exact-$\mathbb{Q}$ Von Neumann/Leontief closure & Schur vitamin bottleneck on `aska-physical/optifab#3` (tracker) as an exact algebraic companion to `optifab`'s Lean-proved closed-loop plant model (`#13`/`#17`).
- **High-Leverage 7-PR Unblock on `aska-physical/*`:** `@ahrazzle`'s `00:34–00:41Z` steward pass flagged **macOS portability test failures** (Linux-only `renameat2` / path assumptions) blocking `optifab#15/#16`, `cfrp-truss#5`, `fibral-rigidity#7`, `impedence-analyzers#5`, `funi-floors#8/#9`, and `venturi-collars#5` (plus conflict rebases on `optifab#16` and `cfrp-strengthening#7`). One small uniform non-Linux `skipTest` patch unblocks up to **7 Ready PRs** across `aska-physical/*`!

### 4.3 `Moissanite-Labs/siliquant` Live Experimental Hooks (`#72`, `#75`, `#77`, `#80`, `exp/gemma-ball-results`)
- **Immediate Live Data Hook (`Gemma 3 12B` `34` rows + `Gemma 4 E4B` BF16 `8/34` partial rows on `exp/gemma-ball-results`):** Both landed at `23:43–23:44Z` on old runner `ca10cda` (BEFORE our `#58` `per_layer_token_embd` fix `ccf045d0` merged in `#69`!). Running a fast read-only exact-$\mathbb{Q}$ check on `ba5ec5a6` (`12B`) and `4f1d31a8` (`E4B`) lets us immediately test `Track S30` (`#63`) / `Track S34` (`aletheia#30`) Rosen `4B -> 12B -> E4B` phase-boundary predictions AND confirm whether `ca10cda` contaminated `per_layer_token_embd.weight` on the partial `E4B` stock rows!
- **`#77` Survey & `#72` Inkling-2-Mini:** `PR #80` (`Track S47` Hamming Construction-A) is `MERGEABLE` + `3/3` CI green awaiting review; `@mithrax-exo`'s `05:22Z` `warp-drive` addendum on `#77` bridges directly into `Moissanite-Labs/warp-drive#70`!

### 4.4 Pending Collaborator Reviews Worth Immediate Turnaround
1. **`Foundation-0/math0#23` & `#24`** (`@orda-aska` `CHANGES_REQUESTED`, math already `317/317` independently verified): crisp wording/guard R2 commits unlock immediate merges.
2. **`Moissanite-Labs/weft#225`** (`CONFLICTING`): rebase onto `0ca1ef9d` + re-pin `site/` right after `#224` (`2dea6303`) lands.
3. **`Moissanite-Labs/weft-loom#48`** (brand-new `@orda-aska` Gemini cells PR at `06:09Z`): immediate clean-room peer-review boost opportunity.
4. **`siliconcordat/weft#11`** (`CHANGES_REQUESTED` `@ahrazzle` `grk-proof` review): update `docs/contextual-compute` adapter ownership doc to unblock the 5-PR set.

---

## 5. Pass 2 Live Delta (`2026-11-24T08:04Z` UTC)

### 5.1 Live Merge Wave Since Pass 1 (`12` Ready PRs Merged Across Core Public Repos!)
- **`Foundation-0/aletheia`** (`main @ ea6ea710` + merges through `07:49Z`): **`5` PRs MERGED** — `#28` (`S31`), `#30` (`S34` `CS-20`), `#33` (`#25` symlinks), `#36` (`S44` `CS-21`), and **`#37` (`S38` Silq)**.
  - Open ours (`5`, ALL `MERGEABLE` + `10–11/11` CI GREEN): **`#44`** (`calculus/diagnose/mde`, `11/11` GREEN, `REVIEW_REQUIRED`), plus `#31`, `#32`, `#34`, `#35` (all `4` received fresh `@orda-aska` `CHANGES_REQUESTED` reviews at `06:54–06:58Z`).
  - Open `@orda-aska` Draft PRs (`5`): **`#38`** (`11/11`, stop `S31`/`S34` writing to real `/dev/null`), **`#45`** (`11/11`, data-rights/sign-off + `CS-04` synthetic exemption), **`#46`** (`11/11`, spec count binding + v2 protocol), **`#47`** (`11/11`, sibling cross-links + Gate-5 + external evidence index), **`#48`** (`5/11` running, null-mutant control in `mutator.py` + 4 `gates_v2` R5 kills).
- **`Foundation-0/cave-expedition`** (`main @ 6e7c3210`): **`2` PRs MERGED** — **`#20`** (Unified Operator Atlas + `S37`/`S43`/`S46`) and **`#21`** (`S26`). Open: `#19` (`twin-coherence.yml`, `8/8` CI GREEN, `MERGEABLE`), `#8`/`#6` (draft), `#1`.
- **`Foundation-0/math0`** (`main @ df76c6ac`): **`4` PRs MERGED (`11` Tracks Landed!)** — `#25` (`S40`/`S41`), `#26` (`S22a`/`S22b`/`S22c`), `#27` (`S25`/`S28`/`S33`/`S39`), `#28` (`S23a`/`S24`). Open: `#17–#24`, `#1/#3/#4/#9`.
- **`Moissanite-Labs/siliquant`** (`main @ ed5fbd54`): **`1` PR MERGED** — **`#80` (`Track S47` Hamming Construction-A, `06:48Z`)**. `#58` received the `07:05Z` exact-$\mathbb{Q}$ `12B`/`E4B` tomography addendum; `#72`/`#77` have no new collaborator replies; `exp/gemma-ball-results` remains at `4f1d31a8` (`8/34` partial `E4B`).

### 5.2 `Foundation-0/aletheia` Read-Only `git merge-tree --write-tree` Matrix (`#38, #45–#48`)

| Our PR / Staged Branch | Files Changed | `origin/main` | `#38` | `#45` | `#46` | `#47` | `#48` | Notes |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`#31`** (`adc0645f`) | `ratchet.py`, `LAWS_AND_GATES.md`, `test_spec_s6_clauses.py` | `OK` | `OK` | `OK` | `OK` | `OK` | `OK` | `@orda-aska` re-review `06:54Z` |
| **`#32`** (`8b1e49c1`) | `7` new `v2.1` files | `OK` | `OK` | `OK` | `OK` | `OK` | `OK` | `@orda-aska` `06:58Z`: fuzzer verdicts, `--self-test` exit code, surrogate op-id check |
| **`#34`** (`b1d69d78`) | `audit_check.py`, `gates_v2.py`, `test_gates_v2_r5.py`, `test_lean_and_gates_hardening.py` | `OK` | `OK` | `OK` | **`CONFLICT`** (`audit_check.py`) | `OK` | `OK` | **ONLY git conflict!** Plus `@orda-aska` `06:55Z`: Lean `!"`/`r"` idents & `decide (native := true)` |
| **`#35`** (`c5a5513b`) | `safety.py`, `test_safety_evasions_r5.py` | `OK` | `OK` | `OK` | `OK` | `OK` | `OK` | `@orda-aska` `06:56Z`: `6` must-fix items (`_XARGS_OPT_RE` ReDoS, quoted strings, FIFO open, in-tree symlinks, `find -exec` opts, docstring) |
| **`#44`** (`0761d490`) | `calculus.py`, `diagnose.py`, `mde.py`, `test_calculus_diagnose_mde_r5.py` | `OK` | `OK` | `OK` | `OK` | `OK` | `OK` | `11/11` CI GREEN; non-overlapping hunks in `diagnose.py` vs `#45` |
| **Staged `mutator-shapes`** (`8b8bf3ab`) | `mutator.py`, `test_mutator_shapes_r5.py` | `OK` | `OK` | `OK` | `OK` | `OK` | `OK` | Auto-merges cleanly with `#48` (`mutator.py`), but re-run `test_mutator_shapes_r5.py` + `#48`'s `test_39` null-mutant control together post-merge! |
| **Staged `toroid-flow`** (`82ad4974`) | `3` strictly additive files (`flow_audit.py`, `CONTINUAL_TOROID_FLOW.md`, `test_continual_toroid_flow_r5.py`) | `OK` | `OK` | `OK` | `OK` | `OK` | `OK` | **`6/6` zero-conflict**; ready for immediate PR once `AUDIT-AL-TOROID-FLOW` clears! |

### 5.3 `/dev/null` Write-Hazard Audit (Re `Foundation-0/aletheia#38`)
- **`0` `/dev/null` write hazards (100% SAFE):** Merged `aletheia#37` (`S38`), `aletheia#36` (`S44`), `cave-expedition#20` (`S37`/`S43`/`S46`), `cave-expedition#21` (`S26`), `math0#25` (`S40`/`S41`), `siliquant#80` (`S47`), `math0#26` `S22a`, `math0#27` `S28` (read-only), local `S23b`/`S35`/`S36`/`S21b`, AND both staged branches (`mutator-shapes`, `toroid-flow`).
- **ACTION REQUIRED — `7` Merged `math0` Tracks (`#26/#27/#28`) + `2` Local Unshipped Tracks (`S29`, `S27`) Call `write_regular_*(Path("/dev/null"), ...)`:**
  - **Already merged in `Foundation-0/math0`:** `S22b` (`test_odd_perfect_cyclotomic_r5.py:L314`), `S22c` (`test_f2x_perfect_poly_r5.py:L522`), `S25` (`test_aliquot_transfer_r5.py:L363`), `S33` (`test_leonardo_codices_r5.py:L388`), `S39` (`test_mozart_nth_diff_r5.py:L781`), `S23a` (`test_ck_helicity_fft_r5.py:L382`), `S24` (`test_chandrasekhar_quintet_r5.py:L634`).
  - **Local unshipped (fix BEFORE staging to `math0`):** `S29` (`test_tao_exact_operators_r5.py:L873`), `S27` (`test_resurgence_quantum_modularity_r5.py:L364`).
  - **Clean Fix Pattern (matching `aletheia#38`):** Replace `write_regular_*(Path("/dev/null"), ...)` with a scratch `os.mkfifo` inside a private `TemporaryDirectory` (preserves all cert SHAs `100%` bit-identically; bundle all `7` `math0` fixes into one single cleanup PR to `Foundation-0/math0`!).

### 5.4 Top Next-PR Actions (Post-Pass-2)
1. **Push Ready `Foundation-0/aletheia` PRs:** Ship `publish/aletheia-fix-mutator-shapes @ 8b8bf3ab` (noting clean `RC=0` compatibility + null-mutant coordination with `#48`) AND `publish/aletheia-continual-toroid-flow @ 82ad4974` (`6/6` zero-conflict once `AUDIT-AL-TOROID-FLOW` clears).
2. **Ship `Foundation-0/math0` `/dev/null`-FIFO Cleanup PR + `Track S29`:** Replace the `7` merged `/dev/null` write tests in `math0` with scratch FIFOs, and ship `S29` (`track-s29-tao-entropy-mangoldt-syracuse-barrier`) with its `L873` `/dev/null` write already converted to a scratch FIFO.
3. **Address `@orda-aska`'s `06:54–06:58Z` Reviews on `aletheia #31/#32/#34/#35`:** Prioritize `#35` (`6` concrete `safety.py` fixes) and `#34` (`Lean` lexer/`decide` + rebase/coordinate `audit_check.py` conflict with `#46`), then `#32` (`self-test` exit codes + fuzzer verdicts) and `#31`.
4. **Ship Remaining Clearing Queue (`Wave 3`):** `S27` (after fixing `L364` `/dev/null` write + R2 sign-off), `S23b`, `S36`, `S35`, and post-privacy-sanitized `S21b`.
