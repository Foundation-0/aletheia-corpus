# Wave-26 & Wave-27 Public GitHub Contribution & Tracker Execution Plan (`SOP-14` / `SOP-15`)

- **Generated (UTC):** `2026-11-29T23:25Z` | **Mode:** Strictly Read-Only Audit (`0` git pushes, `0` PRs opened, `0` issue comments posted, `0` GPU allocations)
- **Scope:** Map all **13 R2-cleared (`0H/0M`)** Wave-26 & Wave-27 verified tracks (`S209, S211, S212, S213, S216, S218, S220, S223, S224, S225, S226, S228`, plus **`S231`** which cleared R2 at `#5285`) AND **`S230`** (**ON HOLD** pending external R5/R6 `0H/0M` clearance per `#5286`) into **21 non-conflicting, CI-verified public PRs** across all **11 target repositories** (`Foundation-0/{math0,quotient-lp-bounds,aletheia,bayt-al-hikma,cave-expedition,continuum}` and `Moissanite-Labs/{silistack,siliquant,silikernels,silisense,weft}`).
- **Live Verification Note:** At cutoff (`#5286`), **`S231`** (`EXP-Q110c`) cleared blinded 2-CLI R2 (`PASS | 0H / 0M / 4L`, `AUDIT-S231-QA-SELFDISTILL-R2.md`), elevating `S231` to **READY (`Wave 5`, `PR-19`)**. **`S230`** (`EXP-Q111c`) passed all `10/10` R4 items (`0H`), but R5 (`AUDIT-S230-HINGED-ANNA-R5.md`) flagged `2` AST-scanner MEDs (`S230-R5-M1`/`M2`) + `2` LOWs, so **`PR-20` (`S230`) remains HARD-GATED** until R5 fixes close and R6 clears `0H/0M`.

---

## 1. Live Target Repository Audit (`11/11` Public `isPrivate == false`, Open PR Conflict Map, & `SOP-14`/`SOP-15` Rules)

All `11` target repositories were audited live via `gh api` / `gh pr list` / `gh issue list`.

| Public Repository (`private=false`) | Default & Live `HEAD` (`main`) | `code-scanning/default-setup` | Open PRs (Do Not Clobber / Serialize) | Breakthrough Tracker Issue(s) (`SOP-15`) | Key Repo CI & Lane Constraints |
|---|---|---|---|---|---|
| **`Foundation-0/math0`** | `main` @ `7c11233e0394` (`PR #57` merged) | **`not-configured`** *(has `.github/workflows/codeql.yml` on `main` — do NOT add duplicate `codeql.yml`)* | **`22` open PRs:** `#50` (`studies/track-s21e-*`), `#49` (`studies/track-s20e-*`), `#48` (`studies/s94-*`), `#43` (`studies/s87-*`), `#42` (`studies/s89-*`), `#37` (`s21b`), `#36` (`s43`), `#35` (`s35`), `#34` (`s37`), `#33` (`s23a`/`s23b`), `#32` (`s36`), `#31` (`s27`), `#30` (`s29`), `#24` (`audit109r`), `#23` (`audit102r/110r/111r`), `#21` (`round9`), `#20` (`round8`), `#17` (`round4`), `#9` (`AREAS.md`), `#4` (`results/codetables`), `#3` (`gfq`), `#1` (`claude/*`); **plus pre-pushed branch `feat/sidon-gramian-heritage-lean4` @ `8a464193`** | **`#54`** (`OPEN`: *"[Breakthrough Tracker] Active Exact-Arithmetic Witnesses, Formal Obstructions & Cross-Domain Bridges"*) | Strictly additive `studies/<slug>/` + `.github/workflows/<slug>-ci.yml`; **NEVER edit root `README.md`, `AREAS.md`, `ci.yml`, or `codeql.yml`**. Pure-`Init` Lean `4.36.0` (`packages=[]`), `0` axioms, `0` bare `assert`/`float`/`Div`/`Pow`. |
| **`Foundation-0/quotient-lp-bounds`** | `main` @ `f01502d3e0a0` (`PR #10` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`1` open PR:** `#5` (`expedition/farkas-peeling-and-doob-homotopy` -> `studies/expedition-farkas-peeling/`) | **NONE YET** *(open issues: `#1`, `#11` only — create `[Breakthrough Tracker]` issue per `SOP-15` upon PI sign-off)* | `SHA256SUMS` pins only 6 root files (`verify.py`, `verify_independent.py`, `certificate.json`, `tests/test_verify.py`, `README.md`, `PROOF.md`); `.github/workflows/verify.yml` runs `unittest discover -s tests -p 'test_*.py' -v` & `git diff --exit-code`. Keep root `SHA256SUMS` files untouched. |
| **`Foundation-0/aletheia`** | `main` @ `aacab79fa54a` (`PR #136` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`5` open PRs:** `#131` (`studies/wave21-exact-operators/`), `#130` (`.agents/`, `AGENTS.md`, `aletheia/context_hygiene.py`), `#109` (`evidence/track-s110-*`), `#107` (`evidence/track-s109-*`), `#96` (`evidence/track-s105-*`) | **`#110`** (`OPEN`: *"[Breakthrough Tracker] Active Aletheia Method Discoveries, Cross-Repo Convergences & Frontier Ideas"*); also `#27` (v2.2 RFC), `#13` | **2 hard CI rules:** (1) `tests/test_aletheia_cli.py:1532` (`test_28`) bans `"4-mode"`, `"four isolated"`, and adjacent `-I -B -W error` / `-I -O -B -W error`; (2) `spec/twin_contract.json` (`aletheia.cites_known_audits`) fails `twin-check` on any uncited `AUDIT-*` in `evidence/**/*.md`. Put additive formal studies in `studies/<slug>/` with zero `AUDIT-*` strings. |
| **`Foundation-0/bayt-al-hikma`** | `main` @ `a66b43d1f897` (`PR #21` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`2` open PRs:** `#19` (`studies/malecns-wave22-neuro-bridge/`), `#10` (`verification/outside-audit-20261122/`) | **`#14`** (`OPEN`: *"[Breakthrough Tracker] Classical-Modern Exact-Operator Interpositions, Primary Corpus Mining & Heritage Capture"*) | `verify.yml` runs `verify_all_standalone.py` pinning 60 root/seminar files; follow `PR #21` pattern (`studies/<slug>/` + dedicated `.github/workflows/verify-*.yml`) so root `verify_all_standalone.py` is undisturbed. |
| **`Foundation-0/cave-expedition`** | `main` @ `3156ffc6daaa` (`PR #32` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`4` open PRs:** `#30` (`verify.yml`, `symbiosis/historical-operators/`), `#27` (`symbiosis/track-s17..s19*`), `#26` (`symbiosis/track-s20c-*`), `#1` (Round-10 / `AUDIT_LOG.md`) | **`#31`** (`OPEN`: *"[Convergence Map] Six Exact-Operator Convergences Across Silicon, Post-Training, Convex Geometry, Multi-Agent Cohomology & Formal Verification"*) | Follow `PR #32` pattern (`studies/<slug>/` + dedicated `.github/workflows/verify-*.yml`); preserve `check_003` pin (`ae239507...`), `twin-coherence.yml` (`twin-check`), and `check_tracked_private_paths.py` (never track `synthesis/`, `probes/`, `branches/`, `repos/`, `gemini-session*`). |
| **`Foundation-0/continuum`** | `main` @ `c88b7d5f0ad1` (`PR #20` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`4` open PRs:** `#23` (`anthology` root txt/py), `#19` (`site/continuum-pages` `tools/build-condensed.mjs`), `#8` (`audits/2026-11-22/`), `#1` (`c0ntinuum`) | **`#21`** (`OPEN`: *"[Breakthrough Tracker] Active Exact-Arithmetic Witnesses, Metric Curvature Triad & Continuum Bridges"*) | Follow `PR #20` pattern (`studies/<slug>/` + dedicated `.github/workflows/verify-*.yml`, 3-mode `-I` parity + zero-stdout test runner + LF/symlink/bytecode checks). |
| **`Moissanite-Labs/silistack`** | `main` @ `73b70049564d` (`v0.1.0`) | **`not-configured`** *(has `.github/workflows/codeql.yml` on `main` — do NOT add duplicate `codeql.yml`)* | **`0` open PRs**; **`1` un-PR'd remote branch:** `feat/smoke-runner-and-hf-audit` (`+1` commit touching `silistack/errors.py`) | **`#1`** (`OPEN`: *"[Breakthrough Tracker] silistack v0.1.0: End-to-End Moissanite Labs LLM Stack DAG & Reproducibility Manifest"*) | `ci.yml` enforces strict `rx_internal` regex (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `P22x/P23x`, `S18x`, `#3xxx..#5xxx`), zero bare `assert`s, zero ELFs/weights, `make test-3mode`. Note: `SILISTACK_ISSUE1_REPLY_DRAFT.md` was already posted on `#1` at `2026-11-29T23:10:38Z` (`ahrazzle`). |
| **`Moissanite-Labs/siliquant`** | `main` @ `275ee6c2eff1` (`PR #128` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`2` open PRs:** `#129` (`v2-hadamard-pareto-wire`, `MERGEABLE/BLOCKED`: `siliquant/codecs/*`, `tests/test_siliquant_v2_cpu.py`, `Makefile`, `README.md`, `pyproject.toml`, `.github/workflows/ci.yml`), `#126` (`CONFLICTING/DIRTY`: `docs/data.json`, `docs/hub.html`, `studies/ternary-a16-carving-lockout/`) | **`#77`** (`OPEN` cross-org survey tracker — active `@43therean` updates); also `#25`, `#50`, `#133` | **CRITICAL:** `.github/workflows/site-hub-check.yml` triggers on `studies/**` and runs `python3 site/build_hub.py --check` (`studies_index()` scans every `studies/*/README.md` into `docs/data.json` + `docs/hub.html`). **Serialize** `studies/` PRs one at a time after `#129` merges and `#126` is resolved so `docs/{data.json,hub.html}` never collide! |
| **`Moissanite-Labs/silikernels`** | `main` @ `9867a8ff70bf` (`PR #19` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`0` open PRs** | **`#2`** (`OPEN`: *"Holosphere"* — 46 comments incl. `@43therean` `#19` update); follow-up issues `#18`, `#20`, `#13`, `#7` | Follow `PR #19` (`exact16_freivalds_secded/`) + dedicated `.github/workflows/verify-*.yml` (`-O2 -Wall -Wextra -Werror` + `-fsanitize=address,undefined -fno-sanitize-recover=all`, non-VNNI/AVX2/AVX-512 feature checks, `3x -I`, zero internal IDs). |
| **`Moissanite-Labs/silisense`** | `main` @ `94815d400047` (`PR #16` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`1` open PR:** `#6` (`DRAFT`: `silisense/razor.py`, `tests/run_all.py`, `tests/test_razor_r5.py`) | **`#1`** (`OPEN`: *"[Breakthrough Tracker] Active Silicon Physics Invariants, Closed-Loop Governor Ideas & HoloSphere Convergence"*) | `tests/run_all.py` auto-discovers `tests/test_*.py` (0 live sensor opens `/dev/snd,/dev/video*`, 0 skips, 3-mode `-I` parity). Keep PRs disjoint from `razor.py`, `tests/run_all.py`, and `tests/test_razor_r5.py` so `PR #6` is untouched. |
| **`Moissanite-Labs/weft`** | `main` @ `6f1611518f0a` (`PR #238` merged) | **`configured`** *(NEVER add `codeql.yml`)* | **`7` open PRs:** `#240`/`#239`/`#181`/`#180` (`papers/03-*`, `papers/evidence/*`, `scripts/dual_morphogenesis*`, `weft/runtime/plasm/{identifiability_gate,synaptic_flow}`), `#182` (`weft/runtime/plasm/causal_synaptic_gate.py`), `#173` (`CONFLICTING`: `docs/interfaces/I3-*`, `site/assets/js/*`, `weft/runtime/aywa/*`), `#171` (`papers/01-*`, `weft/runtime/mac/*`, `weft/runtime/plasm/plasm.py`) | **`#241`** (`OPEN`: *"Proposal: shared diagnostics for common-mode collapse, read-side addressing and layer-wise distillation in delta-rule memory retrofits on frozen backbones"*) & **`#230`** (bounds tracker) | **CRITICAL:** `scripts/check_lanes.py` **FAILS CI** if files are added to `experiments/`, `audit/`, `incidents/`, `notes/`, `docs/program/{experiments,audit}/`, or new `docs/design-notes/` (those belong in `weft-loom`). Code/tests in `weft/runtime/invariants/` or `studies/` pass `check_lanes.py`. CI also checks `dco.yml` (`Signed-off-by` via `git commit -s`) and `test -z "$(git status --porcelain)"`. |

### Global `code-scanning/default-setup` Rule (`SOP-14`)
- **Rule:** Check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` before adding `.github/workflows/codeql.yml`.
- **Action Across All `11` Target Repos:**
  - `9` repos (`quotient-lp-bounds`, `aletheia`, `bayt-al-hikma`, `cave-expedition`, `continuum`, `siliquant`, `silikernels`, `silisense`, `weft`) have `code-scanning/default-setup == "configured"` -> **NEVER add `codeql.yml`**.
  - `2` repos (`math0`, `silistack`) have `code-scanning/default-setup == "not-configured"` AND **already ship `.github/workflows/codeql.yml` on `main`** -> **NEVER add a duplicate `codeql.yml`** on PR branches.
  - **Result:** `0/21` planned PRs add `codeql.yml`.

---

## 2. Readiness Audit of `$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/` (`Foundation-0/math0` `S209` PR) & Tracker Comment Drafts

### 2.1 Live Verification Summary (`pr_math0_conjectures_heritage/`)
- **Repo / Branch / Base:** `Foundation-0/math0` branch `feat/sidon-gramian-heritage-lean4` @ **`8a464193b75840808c54a61dea5e2bdd289de091`** (ALREADY pushed to `origin/feat/sidon-gramian-heritage-lean4`, `1` commit ahead of live `origin/main` @ `7c11233e0394ecde2fc113684ef2530a96e7d105`, clean working tree, DCO `Signed-off-by` present).
- **Merge & Conflict Check:** `git merge-tree --write-tree origin/main HEAD` -> **`RC=0`** (`9e6a2c2f2941b5813a78bc2724beb77142754fac`). Touches **`12` strictly additive files** (`studies/sidon-gramian-heritage/*` + `.github/workflows/sidon-gramian-heritage-ci.yml`) — **0 edits** to root `README.md`, `AREAS.md`, `ci.yml`, or `codeql.yml`, and **0 overlap** with any of `math0`'s `22` open PRs.
- **Internal-ID & Hygiene Gates (`PASS`):**
  - PR diff regex scan (`12` changed files): **`0` internal-ID hits** (`Track S*`, `S209`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#4xxx/#5xxx`, `unix_home_path` all `0`).
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/studies/sidon-gramian-heritage" --safety-scan --include-host-hygiene` -> **`PASS`** (`11/11` files, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety/path findings).
  - Workflow `.github/workflows/sidon-gramian-heritage-ci.yml` (`6,942 B`, SHA-256 `77698367b1f578d572291a616c35bc19aba559be7ef51ce80e5bc52c0eaf9df1`) -> `audit-check` **`PASS`**.
- **Lean `4.36.0` & Python `3x -I` Execution (`PASS`):**
  - `PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --live-lean --check` -> **`PASS`** (`lean_theorems_zero_axioms: 21`, `negative_controls_killed: 20`, `overall_pass: true`, `lean_verification_mode: "live_lean_verified"`, `core_payload_sha256: dcfd8a8ed8a58f886fb00ebd0b0c1b5413d6edf8fda50eeaf51f1e6bbf79b7f7`, `payload_sha256: 663fbc04dae12cb1852744de3714c98a14d824e300847e21373f928d9f3643de`).
  - `3x -I` isolated parity (`--static-lean --check --json` under `-I -B`, `-I -O -B`, `-I -B -W error`): **bit-identical** (`8c194d82c5901243fb2500317da74d7a614d08bedce1870a2afeb9a69c34eead`).
  - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --test` -> **`5/5 OK`** (`8.519s`), working tree remains clean.
- **Pinned PR Artifact SHA-256s:**
  - `ConjecturesAndHeritage.lean` (`177,641 B`): `452561d889d491e8e1b0f7eed462f96928b2f819122deea08f3197a6a31ca2c0`
  - `VerifyAxioms.lean` (`1,813 B`): `97c93aec31357e495a0e466f8a4d973273299839e255c77d9f8bbca1057c96ca`
  - `axiom_audit.log` (`1,931 B`): `6f9f43acb7d0aff73516a0956740f1c54a257b1dc03d9ded08871b2b5cf621c0`
  - `verify_conjectures_heritage.py` (`142,733 B`): `8aa2f8650d32df1e8c8ec53063b8c45613e77892037885fd7f78c2ff47f73202`
  - `conjectures_heritage_certificate.json` (`8,109 B`): `0aa4b299ba40d21704701c97039e4c6dc1b209b57a2eb8a407b858a4ed6fd6ca`
  - `conjectures_heritage_spec.json` (`3,920 B`): `6293d9d00757b4616ae12feffe3c648fbb2b76d9587703676e19603ea75beb81`
- **Action Needed:** Branch is ready right now to open a non-draft PR (`gh pr create -R Foundation-0/math0 --base main --head feat/sidon-gramian-heritage-lean4 ...`), wait for all CI + CodeQL checks to go GREEN, verify `mergeable == MERGEABLE`, post the two tracker comments below, and then remove `$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/` per brief cleanup rule.

### 2.2 Ready-to-Post Zero-Internal-ID Tracker Comment Drafts (Fill `<PR_NUM>` & `<CI_RUN_URL>` Post-CI)

#### Draft A — `Foundation-0/math0#54`
```markdown
`[EXACT_VERIFIED]` **PR #<PR_NUM> Update (`8a464193b75840808c54a61dea5e2bdd289de091`):**

- Opened [PR #<PR_NUM>](https://github.com/Foundation-0/math0/pull/<PR_NUM>) adding [`studies/sidon-gramian-heritage/`](https://github.com/Foundation-0/math0/pull/<PR_NUM>) (**`21/21` zero-axiom `[]` pure-`Init` Lean `4.36.0` theorems** — `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx` — verified via `lake build`, `lake env leanchecker --fresh ConjecturesAndHeritage`, and `VerifyAxioms.lean`):
  - **Sidon / $B_2[1]$, Singer Difference Sets, `C1a`, & `OQP #23` (`7` theorems):** Universal Sidon difference bound `k(k-1) <= 2N`, exact Singer modular difference sets for $q \in \{2, 3, 4\}$ in Lean (`[0,1,3]` mod `7`, `[0,1,3,9]` mod `13`, `[0,1,4,14,16]` mod `21`) + $q \in \{2, 3, 4, 5, 7\}$ and exhaustive Erdős–Turán $N=11$ sharpness (`[0,1,4,9,11]`) in pure $\mathbb{Q}$, `C1a` `24`-bin witness (`C_1a <= 1112/675`) + `1,319`-bin AlphaEvolve V2 witness (`23131646967312383/15388639436412025`), and exact `d=2` Bloch tetrahedral ETF (`4x4` Gramian, off-diagonals `1/3`, frame potential `8`, cleared sum `192`).
  - **Constructive Combinatorial Cores (`8` theorems):** `unit-diameter-v2` universal upper-triangular elimination bound `<= n(n-1)` + `1260 < 1434 = A136184(36)` separation (`n=2..6` BFS `[1, 4, 8, 12, 19]`, `64` order-`36` runs); `consecutive-cycle-diameter-v2` universal path bounds (`253` graphs, `80,201` pairs); `heisenberg-distance-clt` universal lower/sandwich bounds and variance `6 * sum = M^2(M^2-1)` (`13` Cayley BFS groups, `H_14(Z/2)` / `H_7(Z/4)` DP); and `rank-two-prime-power` sharp `4q-4` lower bound + `q=5` extension witness (`625` `q=3` controls + `q in {5,7,25,49}`).
  - **`ISMI` / `OpenITI` Classical Algebraic Heritage (`6` theorems):** Al-Karajī (`ISMI /person/76981`, `/text/97990`) `sum(k^3) = (sum k)^2`; Al-Samawʾal (`ISMI /person/24831`, `/text/102132`) universal $\mathbb{Z}$-indexed Laurent monomial monoid law and table convolution; and Ibn al-Haytham (`ISMI /person/74095`, `OpenITI 0430IbnHaytham.Manazir.ALCorpus00006-ara2`) summation-by-parts and universal `30 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` (explicitly rejecting `denom = 15`).
- **Pure-$\mathbb{Z}/\mathbb{Q}$ Verifier (`verify_conjectures_heritage.py`):** `20/20` negative controls killed, `5/5` `--test` unit checks, `3x -I` bit-identical parity (`payload_sha256 = 663fbc04dae12cb1852744de3714c98a14d824e300847e21373f928d9f3643de`, `core_payload_sha256 = dcfd8a8ed8a58f886fb00ebd0b0c1b5413d6edf8fda50eeaf51f1e6bbf79b7f7`), plus `.github/workflows/sidon-gramian-heritage-ci.yml`.
- **GitHub Actions CI & CodeQL GREEN:** <CI_RUN_URL>
```

#### Draft B — `Foundation-0/bayt-al-hikma#14`
```markdown
### `[EXACT_VERIFIED]` Al-Karajī, Al-Samawʾal Laurent Monoid & Ibn al-Haytham `denom=30` Fourth-Power Sum in Pure-`Init` `Lean 4.36.0` (`math0` PR #<PR_NUM>)

Opened [`Foundation-0/math0#<PR_NUM>`](https://github.com/Foundation-0/math0/pull/<PR_NUM>) (`studies/sidon-gramian-heritage/`, commit `8a464193b75840808c54a61dea5e2bdd289de091`, CI GREEN: <CI_RUN_URL>), formalizing **`6` classical heritage theorems** inside a **`21/21` zero-axiom pure-`Init` Lean `4.36.0` module** (`0` Mathlib/Std, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `lake env leanchecker --fresh ConjecturesAndHeritage` `RC=0`), anchored directly to `ISMI` and `OpenITI` primary sources:

- **Al-Karajī (`ISMI /person/76981`, `/text/97990`):** `al_karaji_sum_cubes_eq_sum_sq` and `al_karaji_sum_cubes_cleared_universal` ($\sum_{k=1}^n k^3 = (\sum_{k=1}^n k)^2$ and $4 \sum_{k=1}^n k^3 = n^2(n+1)^2$ proved universally by induction, plus `n = 0..40` pure-$\mathbb{Q}$ replay).
- **Al-Samawʾal (`ISMI /person/24831`, `/text/102132`):** `al_samawal_laurent_monomial_index_law` and `al_samawal_laurent_table_mul_exact` (universal $\mathbb{Z}$-indexed Laurent polynomial exponent monoid law and exact tabular polynomial multiplication convolution across `26` evaluation points, honoring `OWN_TERMS_FIRST` tabular exponent shifts).
- **Ibn al-Haytham (`ISMI /person/74095`, `OpenITI 0430IbnHaytham.Manazir.ALCorpus00006-ara2`):** `ibn_al_haytham_cube_to_fourth_identity` and `ibn_al_haytham_sum_fourth_powers_universal` — universal discrete summation-by-parts $(n+1)\sum k^3 = \sum k^4 + \sum_{j=0}^{n-1}\sum_{k=0}^j k^3$ yielding exact cleared identity `30 * sum(k^4) = n(n+1)(2n+1)(3n^2 + 3n - 1)`, with an explicit adversarial negative control rejecting denominator `15`.
- **Verification:** `verify_conjectures_heritage.py` (`20/20` negative controls killed, `3x -I` bit-identical, `payload_sha256 = 663fbc04dae12cb1852744de3714c98a14d824e300847e21373f928d9f3643de`).
```

---

## 3. Master Track-to-Repo Coverage Matrix (`14` Tracks -> `21` PRs Across `11` Public Repos)

| Track | R2/Latest Audit Status | Key Verified Artifacts & Counts | Mapped Public Repo PR(s) & Cross-Repo Tracker Links |
|---|---|---|---|
| **`S209`** (`EXP-Q106a`) | **R2 PASS** (`0H/0M`) | `21/21` pure-`Init` Lean 4.36.0 (`ConjecturesAndHeritage.lean`), `20/20` R5 | **PR-01** (`Foundation-0/math0` **READY @ `8a464193`**) + **PR-16** (heritage slice -> `bayt-al-hikma`); Trackers: `math0#54`, `bayt-al-hikma#14` |
| **`S211`** (`Q107c/Q108a,d,e`) | **R2 PASS** (`0H/0M`) | `22/22` pure-`Init` Lean 4.36.0 (`HypersphereTensorsTorus.lean`), `biruni_corpus_manifest.json`, `20/20` R5 | **PR-06** (`Foundation-0/math0`) + **PR-16** (Al-Bīrūnī *Istīʿāb* -> `bayt-al-hikma`); Trackers: `math0#54`, `bayt-al-hikma#14`, `continuum#21` |
| **`S212`** (`Q108b/c`) | **R2 PASS** (`0H/0M`) | `20/20` pure-`Init` Lean 4.36.0 (`StronglyPolyLPAndParity.lean`), `D_+D_-=I`, sparse Farkas, parity oracle, `20/20` R5 | **PR-07** (`Foundation-0/math0`) + **PR-12** (`Foundation-0/quotient-lp-bounds`); Tracker: `math0#54` (+ new `quotient-lp-bounds` tracker) |
| **`S213`** (`EXP-Q107a`) | **R2 PASS** (`0H/0M`) | `20/20` pure-`Init` Lean 4.36.0 (`RLVRInfoBounds.lean`), Goodhart `eps=1/1000` latch, `120` `8k` traces, `20/20` R5 | **PR-13** (`Foundation-0/aletheia`); Trackers: `aletheia#110`, `math0#54` |
| **`S216`** (`EXP-Q99b`) | **R2 PASS** (`0H/0M`) | `s216_had16_avx512_kernel.c` (ASan/UBSan + `-O2 -Werror` + AVX2/AVX-512BW/VNNI `u<=128`), `256-D` `Had.16.3_256*D*H_16`, `20/20` R5 | **PR-03** (`Moissanite-Labs/silikernels`) + **PR-18** (`silisense` ISA sentinel) + **PR-21** (`siliquant/codecs/`, post-`#129`); Trackers: `silikernels#2`, `siliquant#77`, `silisense#1` |
| **`S218`** (`EXP-Q104b`) | **R2 PASS** (`0H/0M`) | `20/20` pure-`Init` Lean 4.36.0 (`MesaNetAnd2DCA.lean`), `LDLT` SPD guard, bimodal CG, `2-DCA`/`k-DCA`, `24/24` R5 | **PR-08** (`Foundation-0/math0`) + **PR-17** (`Moissanite-Labs/weft`); Trackers: `math0#54`, `weft#241` |
| **`S220`** (`EXP-Q105c`) | **R2 PASS** (`0H/0M`) | `0-bpw` `k_bias` RoPE separation (`27,286 -> 14.24` WT2, `2.09 bpw`), live RTX 3080 (`PARTIAL_UNLOCK`, NVML `69.39 W`) | **PR-04** (`Moissanite-Labs/siliquant` bundled KV study) + **PR-02** (`silistack` manifest/codec gate) + **PR-21** (`siliquant/codecs/`); Trackers: `siliquant#77`, `silistack#1` |
| **`S223`** (`EXP-Q105f`) | **R2 PASS** (`0H/0M`) | Full-128D `H_8 kron Had.16.3` (`2.5625` / `3.0625 bpw`, `100%` PK, `+9.64 dB` K Walsh), live RTX 3080 (`PARTIAL_UNLOCK`) | **PR-04** (`Moissanite-Labs/siliquant`) + **PR-02** (`silistack`) + **PR-21** (`siliquant/codecs/`); Trackers: `siliquant#77`, `silistack#1` |
| **`S224`** (`Q111a/Q112b,c,d`) | **R2 PASS** (`0H/0M`) | `24/24` pure-`Init` Lean 4.36.0 (`S224.lean` + `S224/Poly.lean`), `V120` `22.2388°` / `V720` `13.8923°` / `64 B` / `60->2` LUT / `p_L q p_R` / `ANNA` vs `EpiJEPA`, `30/30` R5 | **PR-05** (`Foundation-0/math0`) + **PR-11** (`Moissanite-Labs/silikernels` `64 B`/LUT Lean contract) + **PR-16** (Girih/Kāshī/Ṭūsī heritage -> `bayt-al-hikma`) + **PR-02** (`silistack`); Trackers: `math0#54`, `silikernels#2`, `bayt-al-hikma#14`, `silistack#1` |
| **`S225`** (`EXP-S225-KV`) | **R2 PASS** (`0H/0M`) | `26`-arm RTX 3080 KV showdown (`Paley` `2.59`, `H_8 x Had.16.3` `3.06`, `V720-64B` `4.02`, dominated `V120`) + `14.65M` block pruning audit (`FALSIFIED`, `43` R5) | **PR-04** (`Moissanite-Labs/siliquant` bundled KV study) + **PR-02** (`silistack` manifest sync) + **PR-21** (`siliquant/codecs/`); Trackers: `siliquant#77`, `silistack#1` |
| **`S226`** (`Q110a/b`) | **R2 PASS** (`0H/0M`) | `24/24` pure-`Init` Lean 4.36.0 (`DDlogZSetAndMean.lean`), Z-set `delta_distinct`, `0hq/mean` `220` CoC cases, Welford, `24/24` R5 | **PR-09** (`Foundation-0/math0`) + **PR-14** (`Foundation-0/aletheia`) + **PR-16** (Al-Khwārizmī/Al-Kāshī carry -> `bayt-al-hikma`); Trackers: `math0#54`, `aletheia#110`, `bayt-al-hikma#14` |
| **`S228`** (`Q113a..d/Q109b`) | **R2 PASS** (`0H/0M`) | `24/24` pure-`Init` Lean 4.36.0 (`HexagonEchelonPureInit.lean`), `R_8`, `Q(sqrt(3))` Hagedorn, `PT-13`, App. G Row 8, `-4/3` `TB-SDA`, Delsarte LP, `Echelon` `O(slr)`, `28/28` R5 | **PR-10** (`Foundation-0/math0`) + **PR-15** (`Foundation-0/continuum`) + **PR-14** (`aletheia` `TB-SDA`) + **PR-12** (`quotient-lp-bounds` Delsarte) + **PR-16** (`bayt-al-hikma`); Trackers: `math0#54`, `continuum#21`, `aletheia#110`, `bayt-al-hikma#14` |
| **`S231`** (`EXP-Q110c`) | **R2 PASS (`#5285`)** (`0H/0M/4L`) | `SiliQwen-2.0` `K=2` zero-label QA self-distillation honest `FALSIFIED` (`KG-1..4=F/F/F/T`), `ZO-BOLT` `144.5x` var cut, `Q-RGE2`, `92` R5, NVML `Lock`+join gate (`78.17 W`, `0.008256 J/tok`) | **PR-19** (`Foundation-0/cave-expedition` Law-4 empirical study) + **PR-18** (`Moissanite-Labs/silisense` NVML `Lock`+`is_alive` guard) + **PR-17** / comment on `weft#241`; Trackers: `cave-expedition#31`, `silisense#1`, `weft#241` |
| **`S230`** (`EXP-Q111c`) | **R5 NEEDS-FIX (`#5286`)** (`0H/2M/2L` — **HOLD**) | Hinged `ANNA + max(0, H_min - S_epi)^2` honest `FALSIFIED` (`KG-1..4=T/F/F/T`), `r_eff=exp(H)` `t*~1.53128` inflection & `r in {2,3,4}`/`{6,10}` pure-`Q` bounds, `72` R5, NVML `39.44 W` | **PR-20** (`Foundation-0/cave-expedition`, **GATED on R5/R6 `0H/0M`**) + `weft#241` common-mode diagnostic follow-up; Tracker: `cave-expedition#31`, `weft#241` |

---

## 4. Exact Wave-Ordered PR Execution Plan (`Wave 1` -> `Wave 5`, `21` PRs)

### Wave 1 — Immediate Ready PR & Tracker Sync (`1` PR Already Pushed)

#### `PR-01`: `Foundation-0/math0` — Sidon/Singer, `C1a`, `OQP #23` ETF, Discrete Cores, & `ISMI`/`OpenITI` Heritage (`S209`)
- **Status:** **PUSHED & READY** (`$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/`, branch `feat/sidon-gramian-heritage-lean4 @ 8a464193` -> `main @ 7c11233e`, `git merge-tree RC=0`).
- **Source Track Files (`$HOME/Projects/expedition/track-s209-formal-conjectures-ismi/`):** `ConjecturesAndHeritage.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s209_exact.py`, `PREREG_S209.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`.
- **Target Public Files (`12`, 0 collisions):** `studies/sidon-gramian-heritage/{ConjecturesAndHeritage.lean,VerifyAxioms.lean,axiom_audit.log,verify_conjectures_heritage.py,conjectures_heritage_certificate.json,conjectures_heritage_spec.json,README.md,REPORT.md,lakefile.toml,lake-manifest.json,lean-toolchain}` + `.github/workflows/sidon-gramian-heritage-ci.yml`.
- **CodeQL (`not-configured`):** Already has `codeql.yml` on `main` -> do NOT add `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
  cd "$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/studies/sidon-gramian-heritage"
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --live-lean --check --json > /tmp/p1.json
  PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_conjectures_heritage.py --live-lean --check --json > /tmp/p2.json
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_conjectures_heritage.py --live-lean --check --json > /tmp/p3.json
  cmp -s /tmp/p1.json /tmp/p2.json && cmp -s /tmp/p1.json /tmp/p3.json && rm -f /tmp/p1.json /tmp/p2.json /tmp/p3.json
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --test
  ```
- **Execution:** Open PR (`gh pr create -R Foundation-0/math0 --base main --head feat/sidon-gramian-heritage-lean4 ...`), wait for GREEN CI + CodeQL, post Draft A on `math0#54` & Draft B on `bayt-al-hikma#14`, then delete `$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/`.

---

### Wave 2 — Core `Moissanite-Labs` Stack Sync, C11/AVX-512 Kernel, & Bundled KV Breakthroughs (`3` PRs)

#### `PR-02`: `Moissanite-Labs/silistack` — Hardened `smoke.py`, `6/13` Repo & HF Flagships Manifest Sync (`S220/S223/S224/S225` + `silistack#1` `C9`)
- **Branch -> Base:** Coordinate/extend `feat/smoke-runner-and-hf-audit` (currently `+1` commit modifying `silistack/errors.py`) -> `main @ 73b70049564d`.
- **Source Artifacts:** `$HOME/Projects/expedition/scratch/WAVE27_SILISTACK_PEER_INPUTS.md` (`C9` spec), `$HOME/Projects/silistack/{stack_manifest.json,silistack/*,tests/*}`, `$HOME/Projects/expedition/track-s224-silistack-600cell-lean/`, `$HOME/Projects/expedition/track-s225-kv-600cell-paley-had16/`.
- **Target Public Files (disjoint, 0 open PRs):** `stack_manifest.json` (sync `6/13` pinned SHAs: `siliquant`, `silikernels`, `holosphere`, `silisense`, `siliqwen`, `siligemma` + HF Flagships collection `SiliQwen-2.0`/`SiliSphere`), `silistack/smoke.py` (`git fetch --depth 1 <pinned_sha>`, `rev-parse` verification, ancestor-only `-I -B` `PYTHONPATH`, deterministic `smoke_receipt_sha256`, `shell=False` allowlist, `--offline`/`--online` CI split, codec boundary assertions), `silistack/{errors.py,cli.py}`, `tests/test_silistack_cpu.py`, `.github/workflows/ci.yml` (`--offline` smoke step).
- **CodeQL (`not-configured`):** `codeql.yml` already on `main` -> do NOT add duplicate `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 make test-3mode
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B silistack/cli.py smoke --offline --json
  ```
- **Tracker:** `Moissanite-Labs/silistack#1` (reply already posted at `23:10:38Z`; post PR link update once CI GREEN).

#### `PR-03`: `Moissanite-Labs/silikernels` — `Sloane Had.16.3` `256-D` Anti-Collapse & Exact-16 Split-Scale `u <= 128` C11/AVX-512 Kernel (`S216`)
- **Branch -> Base:** `feat/had16-avx512-rht-splitscale` -> `main @ 9867a8ff70bf` (`0` open PRs).
- **Source Track Files (`$HOME/Projects/expedition/track-s216-had16-avx512-rht/`):** `s216_had16_avx512_kernel.c`, `verify_s216_exact.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `PREREGISTRATION.md`.
- **Target Public Files:** `had16_avx512_rht/{had16_avx512_kernel.c,had16_avx512_verify.py,verdict.json,README.md,REPORT.md}` + `.github/workflows/verify-had16-avx512-rht.yml` (modeled strictly on `verify-exact16-freivalds-secded.yml`).
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  tmpdir="$(mktemp -d)"
  gcc -O2 -std=c11 -Wall -Wextra -Werror had16_avx512_rht/had16_avx512_kernel.c -lm -o "$tmpdir/had16_o2"
  gcc -O1 -g -std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all had16_avx512_rht/had16_avx512_kernel.c -lm -o "$tmpdir/had16_san"
  "$tmpdir/had16_o2" && "$tmpdir/had16_san"
  cd had16_avx512_rht
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 $flags had16_avx512_verify.py --live-c --check --json
  done
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B had16_avx512_verify.py --test
  ```
- **Tracker:** `Moissanite-Labs/silikernels#2`.

#### `PR-04`: `Moissanite-Labs/siliquant` — Bundled KV-Cache Breakthrough Study: `0-bpw` `k_bias` + `H_8 kron Had.16.3` + `Paley P_128` vs `V120/V720-64B` & `14.65M` Block Audit (`S220 + S223 + S225`)
- **Branch -> Base:** `studies/kv-cache-kbias-had16-v720-showdown` -> `main @ 275ee6c2eff1` (**WAIT/SERIALIZE** until `PR #129` merges and `PR #126` conflict on `docs/{data.json,hub.html}` is resolved!).
- **Source Track Files:**
  - `$HOME/Projects/expedition/track-s220-kv2bit-ropebias-had16/{run_s220_kv2bit_ropebias.py,paired_outcomes.json,STAGE1_VERDICT.json,STAGE1_REPORT.md}`
  - `$HOME/Projects/expedition/track-s223-kv-full128-had16/{run_s223_kv_full128_had16.py,paired_outcomes.json,STAGE1_VERDICT.json,STAGE1_REPORT.md}`
  - `$HOME/Projects/expedition/track-s225-kv-600cell-paley-had16/{run_s225_kv_showdown.py,paired_outcomes.json,STAGE1_VERDICT.json,STAGE1_REPORT.md}`
- **Target Public Files:** `studies/kv-cache-kbias-had16-v720-showdown/{README.md,REPORT.md,verify_kv_showdown_offline.py,test_kv_showdown_r5.py,kbias_had16_verdict.json,full128_had16_verdict.json,kv_26arm_showdown_verdict.json,paired_outcomes_s220.json,paired_outcomes_s223.json,paired_outcomes_s225.json}` + updated `docs/{data.json,hub.html}` (regenerated via `python3 site/build_hub.py`) + `.github/workflows/verify-kv-kbias-showdown.yml`. Must preserve honest `PARTIAL`/`FALSIFIED` labels + live NVML telemetry + uncontrolled laptop disclaimer!
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B site/build_hub.py --check
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B site/test_build_hub.py
  cd studies/kv-cache-kbias-had16-v720-showdown
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 $flags verify_kv_showdown_offline.py --check
  done
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_kv_showdown_r5.py
  ```
- **Tracker:** `Moissanite-Labs/siliquant#77` (and cross-link `#25`).

---

### Wave 3 — Pure-`Init` Lean `4.36.0` Formalization Wave on `Foundation-0/math0` (`6` Mutually Disjoint PRs)

All `6` PRs below are strictly additive under separate `studies/<slug>/` directories + dedicated `.github/workflows/<slug>-ci.yml` workflows, **never** modifying root `README.md`, `AREAS.md`, `ci.yml`, or `codeql.yml` (`code-scanning=not-configured`, `codeql.yml` already on `main`), and completely disjoint from all `22` open `math0` PRs and `PR-01`. Every Lean module builds with `packages = []` under `leanprover/lean4:v4.36.0` and passes `lake env leanchecker --fresh <Module>` + `VerifyAxioms.lean` (`0` axioms, `0` `sorry`).

| PR | Feature Branch -> `main` | Source Track & Files | Target Public Directory & Workflow | Theorem / R5 Scope | Standard Lean 4.36.0 + `3x -I` CI Commands | Tracker |
|---|---|---|---|---|---|---|
| **`PR-05`** | `feat/coxeter-600cell-rope-epijepa-lean4` | `track-s224-silistack-600cell-lean/`: `S224.lean`, `S224/Poly.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s224_exact.py`, `test_s224.py` | `studies/coxeter-h4-600cell-rope-epijepa/` *(rename `S224*` -> `Coxeter600CellHopfEpiJEPA*`)* + `.github/workflows/coxeter-600cell-ci.yml` | **`24/24`** pure-`Init` (`V120` `22.2388°`, `V720` `13.8923°`, `64 B`, `60->2` LUT, `p_L q p_R` + `k_bias`, `ANNA` vs `EpiJEPA`, Girih/Kāshī/Ṭūsī); **`30/30`** R5 | `lake build` + `lake env leanchecker --fresh Coxeter600CellHopfEpiJEPA` + `VerifyAxioms.lean` == `axiom_audit.log` + `3x -I` (`--check`, `test_coxeter_600cell.py`) | `math0#54` (+ `bayt-al-hikma#14`) |
| **`PR-06`** | `feat/hypersphere-tensors-torus-lean4` | `track-s211-hypersphere-tensors-torus/`: `HypersphereTensorsTorus.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `biruni_corpus_manifest.json`, `verify_s211_exact.py` | `studies/hypersphere-tensors-torus/` + `.github/workflows/hypersphere-tensors-torus-ci.yml` | **`22/22`** pure-`Init` (`Monarch-2/TT`, Octonion Fano obstruction, `A_8^3`/Leech, `Cayley 2x2`, `(Z/16)^2` Verlet, Klein `V_4`, Al-Bīrūnī *Istīʿāb*); **`20/20`** R5 | `lake build` + `lake env leanchecker --fresh HypersphereTensorsTorus` + `VerifyAxioms.lean` + `3x -I` (`--live-lean --check --json`, `--test`) | `math0#54` (+ `bayt-al-hikma#14`, `continuum#21`) |
| **`PR-07`** | `feat/strongly-poly-lp-parity-lean4` | `track-s212-strongly-poly-lp-parity/`: `StronglyPolyLPAndParity.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s212_exact.py` | `studies/strongly-poly-lp-parity/` + `.github/workflows/strongly-poly-lp-parity-ci.yml` | **`20/20`** pure-`Init` (`D_+D_-=I`, Carathéodory sparse Farkas `<=rank(A)+1`, `Q`-parity fixed-point, 32-state 2-resource peeling); **`20/20`** R5 | `lake build` + `lake env leanchecker --fresh StronglyPolyLPAndParity` + `VerifyAxioms.lean` + `3x -I` (`--live-lean --check`, `--test`) | `math0#54` |
| **`PR-08`** | `feat/mesanet-2dca-lean4` | `track-s218-mesanet-2dca-lean/`: `MesaNetAnd2DCA.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s218_exact.py` | `studies/mesanet-2dca-cg-obstructions/` + `.github/workflows/mesanet-2dca-ci.yml` | **`20/20`** pure-`Init` (`MesaNet` SPD/LDLT/CG `<=n`, `2-DCA` Eckart-Young/`Lemma C.1`/`k-DCA`, `CUES`/`CayleySU2`/Freivalds/Al-Kāshī); **`24/24`** R5 | `lake build` + `lake env leanchecker --fresh MesaNetAnd2DCA` + `VerifyAxioms.lean` + `3x -I` (`--live-lean --check`, `--test`) | `math0#54` |
| **`PR-09`** | `feat/zset-incremental-coc-lean4` | `track-s226-ddlog-zset-mean-lean/`: `DDlogZSetAndMean.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s226_exact.py` | `studies/zset-incremental-coc-welford/` *(rename `.lean` -> `ZSetIncrementalAndCoC.lean`)* + `.github/workflows/zset-coc-ci.yml` | **`24/24`** pure-`Init` (`DDlog` Z-sets/`delta_distinct`, `0hq/mean` CoC `220` cases, Chan Welford, Al-Khwārizmī/Al-Kāshī carry); **`24/24`** R5 | `lake build` + `lake env leanchecker --fresh ZSetIncrementalAndCoC` + `VerifyAxioms.lean` + `3x -I` (`--live-lean --check`, `--test`) | `math0#54` (+ `bayt-al-hikma#14`) |
| **`PR-10`** | `feat/echelon-delsarte-schur-lean4` | `track-s228-hexagon-echelon-lean/`: `HexagonEchelonPureInit.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s228_exact.py` | `studies/echelon-delsarte-schur-lean4/` *(rename `.lean` -> `EchelonDelsarteSchur.lean`)* + `.github/workflows/echelon-delsarte-schur-ci.yml` | **`24/24`** pure-`Init` (`R_8^4=-I`, `Q(sqrt(3))` Hagedorn, `PT-13`, App. G Row 8, `-4/3` `TB-SDA`, Delsarte LP, `Echelon` `O(slr)` Bareiss, Al-Samawʾal/Al-Kāshī); **`28/28`** R5 | `lake build` + `lake env leanchecker --fresh EchelonDelsarteSchur` + `VerifyAxioms.lean` + `3x -I` (`--live-lean --check`, `--test`) | `math0#54` (+ `bayt-al-hikma#14`) |

---

### Wave 4 — Cross-Repo Domain Captures (`silikernels`, `quotient-lp-bounds`, `aletheia`, `continuum`, `bayt-al-hikma`, `weft`, `silisense`: `8` PRs)

#### `PR-11`: `Moissanite-Labs/silikernels` — `64 B` (`32 x uint16_t`) Packet & Token-Transposed `60 -> 2` Reg LUT Lean `4.36.0` Contract (`S224`)
- **Branch -> Base:** `feat/v720-64b-packet-lut-lean4` -> `main @ 9867a8ff70bf` (disjoint from `PR-03` `had16_avx512_rht/`).
- **Source Track Files:** Family 2 (`66 B != 64 B`, `(rad << 10) | idx` bijection, `60 -> 2` reg warp-tiling) from `track-s224-silistack-600cell-lean/S224.lean` + `verify_s224_exact.py`.
- **Target Public Files:** `lean/SixHundredCellPacketLUT.lean`, `lean/VerifyPacketLUTAxioms.lean` (extending `silikernels/lean/` beside `ProximityBarrierSilicon.lean`, `packages=[]`), `verify/verify_v720_packet_lut.py`, `tests/test_v720_packet_lut_r5.py`, `.github/workflows/verify-v720-packet-lut.yml`.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** `lake build SixHundredCellPacketLUT` + `lake env leanchecker --fresh SixHundredCellPacketLUT` + `3x -I` on `verify/verify_v720_packet_lut.py --check` & `tests/test_v720_packet_lut_r5.py`.
- **Tracker:** `Moissanite-Labs/silikernels#2`.

#### `PR-12`: `Foundation-0/quotient-lp-bounds` — Reciprocal Scaling `D_+ D_- = I`, Carathéodory Sparse Farkas (`<= rank(A)+1`), & Delsarte `S^3`/`E_8` LP Duals (`S212 + S228`)
- **Branch -> Base:** `feat/reciprocal-scaling-sparse-farkas-delsarte` -> `main @ f01502d3e0a0` (0 overlap with open `PR #5` `studies/expedition-farkas-peeling/` and 0 edits to the 6 `SHA256SUMS`-pinned root files).
- **Source Track Files:** Pillar 1 & 3 LP/Farkas witnesses from `track-s212-strongly-poly-lp-parity/verify_s212_exact.py` + Delsarte LP `N<=2d`/`E_8<=240`/`S^3<=132<720` from `track-s228-hexagon-echelon-lean/verify_s228_exact.py`.
- **Target Public Files:** `studies/reciprocal_scaling_sparse_farkas/{README.md,REPORT.md,verify_reciprocal_farkas.py,reciprocal_farkas_certificate.json}` + `tests/test_reciprocal_scaling_sparse_farkas.py` + `.github/workflows/verify-reciprocal-farkas.yml`.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  sha256sum -c SHA256SUMS
  python3 -O -B verify.py && python3 -O -B verify_independent.py
  python3 -O -B -m unittest discover -s tests -p 'test_*.py' -v
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    PYTHONDONTWRITEBYTECODE=1 python3 $flags studies/reciprocal_scaling_sparse_farkas/verify_reciprocal_farkas.py --check
  done
  ```
- **Tracker:** Open `[Breakthrough Tracker]` issue in `Foundation-0/quotient-lp-bounds` (`SOP-15`, pending PI sign-off).

#### `PR-13`: `Foundation-0/aletheia` — RLVR Information-Theoretic Bounds, Collective Punishment `15999x` Bound, & Goodhart `eps=1/1000` 4-Gate Airlock (`S213`)
- **Branch -> Base:** `feat/study-rlvr-info-bounds` -> `main @ aacab79fa54a` (disjoint from `PR #131, #130, #109, #107, #96`).
- **Source Track Files (`track-s213-rlvr-info-bounds/`):** `RLVRInfoBounds.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `verify_s213_exact.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `lean-*`, `lake*`.
- **Target Public Files:** `studies/rlvr_info_bounds/{RLVRInfoBounds.lean,VerifyAxioms.lean,axiom_audit.log,verify_rlvr_info_bounds.py,test_rlvr_info_bounds_r5.py,rlvr_info_bounds_certificate.json,README.md,REPORT.md,lakefile.toml,lake-manifest.json,lean-toolchain}` + `.github/workflows/rlvr-info-bounds-ci.yml`.
- **Aletheia Hard CI Rules:** Strictly avoid `test_28` 4-mode strings (`-I -B -W error` adjacent to `-I -O -B -W error`) and place docs in `studies/`, not `evidence/` (`twin_contract.json`), with zero `AUDIT-*` tokens.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** `lake build RLVRInfoBounds` + `lake env leanchecker --fresh RLVRInfoBounds` + `VerifyAxioms.lean` + `3x -I` on `verify_rlvr_info_bounds.py --live-lean --check` + `test_rlvr_info_bounds_r5.py` + `python3 -I -B -m aletheia audit-check studies/rlvr_info_bounds --safety-scan`.
- **Tracker:** `Foundation-0/aletheia#110`.

#### `PR-14`: `Foundation-0/aletheia` — Incremental $\mathbb{Z}$-Set `delta_distinct` / FK Containment, CoC Differential Invariants, & `TB-SDA` `-4/3` Shared-Basis Truncation Audit (`S226 + S228`)
- **Branch -> Base:** `feat/study-zset-coc-tbsda-audits` -> `main @ aacab79fa54a` (disjoint from `PR-13` and `#131/#130/#109/#107/#96`).
- **Source Track Files:** Z-set/Auto-Ontology `>=9/10` FK containment + `0hq/mean` `220`-case CoC differential kernel from `track-s226-ddlog-zset-mean-lean/verify_s226_exact.py` + `-4/3` `TB-SDA` shared-basis truncation counterterm audit from `track-s228-hexagon-echelon-lean/verify_s228_exact.py`.
- **Target Public Files:** `studies/zset_coc_tbsda_audits/{README.md,REPORT.md,verify_zset_coc_tbsda.py,test_zset_coc_tbsda_r5.py,zset_coc_tbsda_certificate.json}` + `.github/workflows/zset-coc-tbsda-ci.yml` (honors `test_28` & `twin_contract.json`).
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** `3x -I` on `verify_zset_coc_tbsda.py --check` & `test_zset_coc_tbsda_r5.py` + `python3 -I -B -m aletheia audit-check studies/zset_coc_tbsda_audits --safety-scan`.
- **Tracker:** `Foundation-0/aletheia#110`.

#### `PR-15`: `Foundation-0/continuum` — Exact $\mathbb{Q}(\sqrt{3})$ Hagedorn, `PT-13` Schur Scheme Invariance, Eighth-Turn `R_8`, & `-4/3` Cutoff Counterterm (`S228`)
- **Branch -> Base:** `feat/schur-hagedorn-cutoff-counterterm` -> `main @ c88b7d5f0ad1` (0 overlap with `PR #23, #19, #8, #1`).
- **Source Track Files:** Family 1 (`R_8^4=-I`, `Q(sqrt(3))` Hagedorn `z(x_H)=1`, `PT-13` Schur invariance, `-4/3` cutoff counterterm `res=-4/51`) from `track-s228-hexagon-echelon-lean/verify_s228_exact.py`.
- **Target Public Files:** `studies/schur-hagedorn-cutoff-counterterm/{README.md,REPORT.md,verify_schur_hagedorn.py,test_schur_hagedorn.py,schur_hagedorn_certificate.json}` + `.github/workflows/verify-schur-hagedorn.yml` (matching `verify-curvature-triad.yml`: 3-mode `-I` parity + zero-stdout test runner + LF/symlink/bytecode check).
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_schur_hagedorn.py --check` + zero-stdout `test_schur_hagedorn.py`.
- **Tracker:** `Foundation-0/continuum#21` (also cross-link `S211` `Cayley 2x2` vs `S^3`/flat $L_\infty$ curvature obstruction in `#21`).

#### `PR-16`: `Foundation-0/bayt-al-hikma` — Standalone Pure-`Init` Lean `4.36.0` Heritage Suite: Al-Karajī, Al-Samawʾal, Ibn al-Haytham, Al-Bīrūnī, Girih, Al-Khwārizmī, & Al-Kāshī (`S209 + S211 + S224 + S226 + S228`)
- **Branch -> Base:** `feat/classical-laurent-biruni-kashi-lean4` -> `main @ a66b43d1f897` (disjoint from `PR #19` `studies/malecns-wave22-neuro-bridge/`, `PR #10`, and root `verify_all_standalone.py`).
- **Source Track Files:** Heritage theorem slices + pure-$\mathbb{Q}$ verifiers from `S209` (Karajī/Samawʾal Laurent/Haytham `denom=30`), `S211` (Al-Bīrūnī *Istīʿāb* + `biruni_corpus_manifest.json`), `S224` (Girih $\frac{1}{2}\mathbb{Z}[\varphi]$/Kāshī/Ṭūsī), `S226` (Al-Khwārizmī group-completion/Al-Kāshī base-60), `S228` (Al-Samawʾal *al-Bāhir* Ruffini/Al-Kāshī `Z[sqrt(2)]` cubic polish).
- **Target Public Files:** `studies/classical-laurent-biruni-kashi-lean4/{ClassicalAlgebraAndOpticsHeritage.lean,VerifyAxioms.lean,axiom_audit.log,biruni_corpus_manifest.json,verify_heritage_lean4.py,test_heritage_lean4_r5.py,heritage_lean4_certificate.json,README.md,REPORT.md,lakefile.toml,lake-manifest.json,lean-toolchain}` + `.github/workflows/verify-classical-lean4-heritage.yml`.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** `lake build ClassicalAlgebraAndOpticsHeritage` + `lake env leanchecker --fresh ClassicalAlgebraAndOpticsHeritage` + `VerifyAxioms.lean` + `3x -I` on `verify_heritage_lean4.py --live-lean --check` & `test_heritage_lean4_r5.py`.
- **Tracker:** `Foundation-0/bayt-al-hikma#14`.

#### `PR-17`: `Moissanite-Labs/weft` — `MesaNet` `LDLT` SPD Guard, Adaptive Bimodal CG Stagnation Detector, & Spectral Condition Cap (`S218` + `weft#241` Diagnostic)
- **Branch -> Base:** `feat/mesanet-spd-cg-readout-guard` -> `main @ 6f1611518f0a` (0 conflict with `#240, #239, #182, #181, #180, #173, #171`).
- **Source Track Files:** Pillar 1 `LDLT` SPD / BF16 residual stagnation / `kappa` cap witnesses from `track-s218-mesanet-2dca-lean/verify_s218_exact.py`.
- **Target Public Files (`check_lanes.py`-compliant):** `studies/mesanet-spd-cg-readout-guard/{README.md,mesanet_spd_cg_guard.py,test_mesanet_spd_cg_guard.py,mesanet_spd_guard_certificate.json}` (NEVER add files to `experiments/`, `audit/`, `notes/`, or `docs/design-notes/`!). Commit with `git commit -s` (`dco.yml`).
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  python3 -m unittest discover -s scripts -p test_check_lanes.py
  python3 scripts/check_lanes.py
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    PYTHONDONTWRITEBYTECODE=1 python3 $flags -m unittest discover -s studies/mesanet-spd-cg-readout-guard -p 'test_*.py'
  done
  test -z "$(git status --porcelain)"
  ```
- **Tracker:** `Moissanite-Labs/weft#241` (post empirical diagnostic summary linking `PR-17` & `PR-19`'s `S231` read-side SNR/variance findings; also reference `weft#230`).

#### `PR-18`: `Moissanite-Labs/silisense` — Thread-Safe NVML Shutdown Guard (`Lock` + `not thread.is_alive()`) & `u <= 128` / `-1` ISA Feature Sentinel (`S231 + S216`)
- **Branch -> Base:** `feat/nvml-thread-safety-and-isa-sentinel` -> `main @ 94815d400047` (disjoint from `PR #6` `silisense/razor.py`, `tests/run_all.py`, and `tests/test_razor_r5.py` because `tests/run_all.py` auto-discovers `tests/test_*.py`).
- **Source Artifacts:** `NvmlEnergyMonitor` `Lock` + retry join + pre-`nvmlShutdown()` `not thread.is_alive()` invariant from `track-s231-qa-selfdistill-k2/run_s231_qa_selfdistill.py` + `cpu_features` `-1` ISA sentinel & `u <= 128` overflow telemetry contract from `track-s216-had16-avx512-rht/`.
- **Target Public Files:** `silisense/nvml_thread_guard.py`, `tests/test_nvml_thread_safety_r5.py`, `docs/NVML_THREAD_SAFETY_AND_ISA_GUARDS.md`.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 make test-3mode
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 $flags tests/run_all.py
  done
  ```
- **Tracker:** `Moissanite-Labs/silisense#1`.

---

### Wave 5 — Law-4 Honest Empirical Falsifications (`cave-expedition`, `1` Ready + `1` Gated) & Post-`#129` `siliquant` Runtime Codec (`3` PRs)

#### `PR-19`: `Foundation-0/cave-expedition` — Zero-Label QA 4-Choice `head_logprobs` Self-Distillation Falsification & `ZO-BOLT` / `Q-RGE2` Audit (`S231` — **CLEARED R2 @ `#5285`**)
- **Branch -> Base:** `feat/qa-selfdistill-zobolt-falsification` -> `main @ 3156ffc6daaa` (disjoint from `PR #30, #27, #26, #1`).
- **Source Track Files (`track-s231-qa-selfdistill-k2/`):** `PREREG.json`, `run_s231_qa_selfdistill.py`, `paired_outcomes.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` (with `AUDIT-S231-QA-SELFDISTILL-R2.md` `PASS` verified).
- **Target Public Files:** `studies/qa-selfdistill-zobolt-falsification/{README.md,REPORT.md,verify_qa_selfdistill_offline.py,test_qa_selfdistill_r5.py,qa_selfdistill_spec.json,qa_selfdistill_verdict.json,paired_outcomes.json}` + `.github/workflows/verify-qa-selfdistill-zobolt.yml`. Must state honest `FALSIFIED` result (`ARC-Easy -0.42 pp`, Step-0 `SNR < 0.71`, `-100%` capture) alongside `ZO-BOLT` `144.5x` variance cut + live NVML `78.17 W` / `0.008256 J/tok` + uncontrolled laptop disclaimer.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:**
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verification/check_tracked_private_paths.py
  cd studies/qa-selfdistill-zobolt-falsification
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 $flags verify_qa_selfdistill_offline.py --check
    CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 $flags test_qa_selfdistill_r5.py
  done
  ```
- **Tracker:** `Foundation-0/cave-expedition#31` (+ cross-link comment on `Moissanite-Labs/weft#241`).

#### `PR-20`: `Foundation-0/cave-expedition` — Hinged Spectral-Floor `ANNA + max(0, H_min - S_epi)^2` Falsification & `r_eff = exp(H)` Inflection Scope (`S230` — **HOLD UNTIL R5/R6 `0H/0M` PASS**)
- **Gate (`HARD HOLD`):** **DO NOT stage or push** until `@fixer-s230` closes `S230-R5-M1`/`M2` + `L1`/`L2` (`#5286`) AND external 2-CLI R6 re-audit posts **`PASS (0H/0M)`**.
- **Branch -> Base:** `feat/hinged-spectral-floor-collapse-audit` -> `main @ 3156ffc6daaa` (disjoint from `PR-19` and `#30, #27, #26, #1`).
- **Source Track Files (`track-s230-hinged-anna-gpu/`):** `PREREG.json`, `run_s230_hinged_anna_gpu.py`, `outcomes.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`.
- **Target Public Files:** `studies/hinged-spectral-floor-collapse-audit/{README.md,REPORT.md,verify_hinged_anna_offline.py,test_hinged_anna_r5.py,hinged_anna_spec.json,hinged_anna_verdict.json,outcomes.json}` + `.github/workflows/verify-hinged-spectral-floor.yml`. Includes pure-$\mathbb{Q}$ `rank(Cov) >= r_floor` & `r_eff=exp(H)` `t*~1.53128` (`r in {2,3}` counterexamples, `r=4` boundary, `r in {6,10}` atanh/2-branch proofs), honest `FALSIFIED` task verdict, `72+` R5 probes, and NVML `39.44 W` + uncontrolled laptop disclaimer.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** Same `check_tracked_private_paths.py` + `3x -I` (`verify_hinged_anna_offline.py --check`, `test_hinged_anna_r5.py`) inside `studies/hinged-spectral-floor-collapse-audit/`.
- **Tracker:** `Foundation-0/cave-expedition#31` (+ common-mode collapse diagnostic cross-link on `Moissanite-Labs/weft#241`).

#### `PR-21`: `Moissanite-Labs/siliquant` — Runtime Codecs: `256-D Had.16.3_256*D*H_16`, `0-bpw` `k_bias` KV Separator, `H_8 kron Had.16.3`, `Paley P_128`, & `V720-64B` (`S216 + S220 + S223 + S225`)
- **Gate (`SERIALIZED`):** Launch strictly **AFTER `siliquant#129` (`v2-hadamard-pareto-wire`) merges** onto `main` (and after `PR-04` if `README.md` or `docs/` overlaps).
- **Branch -> Base:** `feat/codecs-had16-256d-and-kbias-kv` -> `main` (post-`#129`).
- **Source Track Files:** Exact orthogonality, integer matrix constructors, `0-bpw` linear-RoPE `k_bias` separation, and `V720 32 x uint16_t = 64 B` bit-packer from `track-s216-*`, `track-s220-*`, `track-s223-*`, `track-s225-*`.
- **Target Public Files:** `siliquant/codecs/{kv_kbias.py,full128_rht.py,v720_64b.py}` + `siliquant/codecs/__init__.py` + `tests/test_siliquant_v2_kv_codecs_cpu.py`.
- **CodeQL (`configured`):** Omit `codeql.yml`.
- **Build & CI Commands:** `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 make test-3mode` + `python3 -I -B tests/test_siliquant_v2_kv_codecs_cpu.py` across `-I -B`, `-I -O -B`, `-I -B -W error`.
- **Tracker:** `Moissanite-Labs/siliquant#77` (+ `#25`, `#133`).

---

## 5. Mandatory Pre-Push Hygiene, Zero-Internal-ID Checklist, & Safe Git Rules (`SOP-14`)

Raw expedition directories (`track-s209*`..`track-s231*`) contain **106 to 1,236** internal-ID tokens (`Track S*`, `S2xx`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `PREREGISTRATION`, `STAGE1_*`, `council-*`, `probe-*`). **Every promoted PR branch MUST pass ALL 8 gates below in an isolated clone before `git push`:**

1. **Zero Internal-ID Regex Gate (`0` Hits Required across PR Diff):**
   - Scan every added/modified file (code, Lean comments, JSON keys/strings, `README.md`, `REPORT.md`, workflow `.yml`, commit message, PR body, and issue tracker comment) for:
     - `Track S\d+`, standalone `S2\d{2}`, `EXP-Q\d+\w*`, `KG-[1-4]`, `SOP-\d+`, `CS-\d+`, `AUDIT-[A-Z0-9-]+`, `#4\d{3}`, `#5\d{3}`, `PREREGISTRATION`, `STAGE1_VERDICT`, `STAGE1_REPORT`, `council-*`, `probe-*`, `expedition/track-*`, `unix_home_path` / `mac_users_path`.
   - Rename filenames/Lean modules cleanly (e.g., `S224.lean` -> `Coxeter600CellHopfEpiJEPA.lean`, `DDlogZSetAndMean.lean` -> `ZSetIncrementalAndCoC.lean`, `HexagonEchelonPureInit.lean` -> `EchelonDelsarteSchur.lean`, `verify_s2xx_exact.py` -> descriptive topic verifier).
2. **`aletheia audit-check` Gate (`PASS`, Never `-I`):**
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_STAGED_DIR> --safety-scan --include-host-hygiene` (exit `0`: `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `symlink_count=0`).
3. **Pure-`Init` Lean `4.36.0` Replay (where applicable):**
   - Verify `lakefile.toml` has `0` external dependencies (`lake-manifest.json` `"packages": []`), run isolated temp `lake build`, `lake env leanchecker --fresh <Module>`, and `lake env lean VerifyAxioms.lean` matching `axiom_audit.log` byte-for-byte (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), leaving zero `.lake/` inside git.
4. **C11 UBSan + ASan Gate (for `silikernels` `PR-03`):**
   - Compile clean with `-O2 -std=c11 -Wall -Wextra -Werror` (`stderr == ""`) AND `-O1 -g -std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (`RC=0`, `0` stderr).
5. **3-Mode Isolated Python Parity (`R4`, `0` Bare `assert`, `0` Bytecode):**
   - Run every verifier and R5 suite with `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""` across `-I -B`, `-I -O -B`, and `-I -B -W error` and assert `cmp -s` bit-identical output (`test_28` safe on `aletheia`!).
6. **`code-scanning/default-setup` Check:**
   - Verified `0/21` PRs add `.github/workflows/codeql.yml` (prevents SARIF collision on `9` configured repos and duplicate workflow on `math0`/`silistack`).
7. **Merge-Tree & Repo-Specific Checks:**
   - Run `git merge-tree --write-tree origin/main HEAD` (`RC=0`). Run repo-specific checks (`site/build_hub.py --check` on `siliquant`; `scripts/check_lanes.py` + `git commit -s` on `weft`; `check_tracked_private_paths.py` on `cave-expedition`; `sha256sum -c SHA256SUMS` on `quotient-lp-bounds`; `test_28`/`twin_contract.json` on `aletheia`).
8. **Accountable-Human Git & Push Hygiene:**
   - Require explicit accountable-human sign-off prior to any `git push`, `gh pr create`, or `gh issue comment`. Sign commits (`git commit -s`), never `--draft`, never `--admin`, never `--force`, and execute standalone `git -C <dir> push origin <branch>` without `cd ... &&`/`;` chains.
