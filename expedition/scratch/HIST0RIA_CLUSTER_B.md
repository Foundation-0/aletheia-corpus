# `hist0ria` Cluster B Excavation Report (`math0#77`, `aletheia#145`, `cave-expedition#38`)

Read-only portal excavation of Cluster B from the `Foundation-0/hist0ria` wave (inspected `2026-12-04T04:33–04:38Z`). All three PRs were authored by `zero-aska` (git commit author `mithrax-exo`, co-authored by `Claude Fable 5.2`) as `OPEN` **Draft** PRs (`N0` known mathematics / methodology re-verified; no human review yet).

---

## 1. Repo & PR Ledger + SOP-9 Hygiene

| `owner/repo` | `isPrivate` | PR# | State / Draft | `headRefOid` | `mergeable` / `mergeStateStatus` | CI Check-Runs | Diff (`files`, `+/-`) |
|---|---|---|---|---|---|---|---|
| `Foundation-0/math0` | `false` | `#77` | `OPEN` (`Draft`) | `e67f6a4e4d2215a919a9180a36a5ced0050e4560` | `MERGEABLE` / `BLOCKED` | `18/19 SUCCESS`, `1 IN_PROGRESS` (`Lean verification`) | `5` added (`+885/-0`) |
| `Foundation-0/aletheia` | `false` | `#145` | `OPEN` (`Draft`) | `a43eba83ecc7ffa01c8ea63eddffe5ed808703b5` | `MERGEABLE` / `UNSTABLE` | `11/15 SUCCESS`, `4 IN_PROGRESS` (`verify-r4-r5` 3.11/3.13 ×2) | `10` (`4` add, `6` mod, `+811/-6`) |
| `Foundation-0/cave-expedition` | `false` | `#38` | `OPEN` (`Draft`) | `d7f305d273c0f894bb674311c866e6896854e681` | `MERGEABLE` / `CLEAN` | `22/22 SUCCESS` (`post-affine-class`, `aletheia-audit`, Lean, CodeQL) | `6` (`4` add, `2` mod, `+1988/-0`) |

### SOP-9 Branch, Open-PR, and Collision Check
- **`Foundation-0/math0`:** `19` branches (`main` protected at `df559baf3167ea8a11d01676673445474a88f3d9`); `15` open PRs (`#3, #4, #42, #43, #48, #49, #60–#64, #66, #67, #76, #77`). PR `#77` (`studies/hipparchus-schroeder-instance`) adds only `.github/workflows/hipparchus-schroeder-ci.yml` and `studies/hipparchus-schroeder-instance/*`; zero overlap with other open PRs, and `results/`, `catalog.json`, `CONTENTS.md`, `RESULTS.md`, `history.md`, and frozen statements are untouched.
- **`Foundation-0/aletheia`:** `49` branches (`main` at `5fd1a241a83ad3c151265bd2039a204055e71f4b`); `8` open PRs (`#96, #107, #109, #130, #131, #138, #139, #145`). PR `#145` (`domain/history-of-science`) touches `README.md`, `THEORY.md`, `CHANGELOG.md`, `docs/start/index.html`, `domains/README.md`, `evidence/EXTERNAL_EVIDENCE.md`, plus new `domains/history-of-science-and-transmitted-sources.md`, `examples/law2b_transmitted_number/*`, and `tests/test_example_law2b_transmitted_number.py`. Zero edits to `aletheia/`, `spec/`, or `schemas/`. No active file conflicts (`MERGEABLE`).
- **`Foundation-0/cave-expedition`:** `19` branches (`main` at `4ae533e541440c2a7551d7a9cb44c7a08dc2c44b`); `7` open PRs (`#1, #26, #27, #30, #34, #35, #38`). PR `#38` (`feat/historical-operators-post-affine-class`) edits `.github/workflows/verify.yml` and `symbiosis/historical-operators/README.md` and adds 4 files in `symbiosis/historical-operators/`. Zero edits to `verify_historical_operators.py`, `historical_operators_certificate.json`, `verification/checks/`, `verification/outside/`, or `verification/AUDIT_LOG.md`; no path overlap with `#1, #26, #27, #30, #34, #35`.

---

## 2. Core Objects (Law 5 `OWN_TERMS_FIRST`: Native Terms → Exact Operators → Invariants → Verification)

### 2.1 `Foundation-0/math0` PR `#77` — Hipparchus's 103,049 & Plutarch's 310,952
- **Own terms (Phase 1):** Plutarch reports from Hipparchus (2nd c. BCE) `103,049` compound propositions formed from `10` simple propositions (*On Stoic Self-Contradictions* 1047D; *Table-Talk* 732F prints `101,049`, restored to `103,049`), and `310,952` compound propositions involving a negation (`TRANSMITTED_FIRST=103049`, `TRANSMITTED_FIRST_VARIANT=101049`, `TRANSMITTED_SECOND=310952` typed in by hand; `attributions_checked_by_this_program=false`).
- **Exact operators & invariants (`studies/hipparchus-schroeder-instance/hipparchus_schroeder_verify.py`):**
  1. **Instance of `results/oeis-a281000` Statement (1):** For $T(n,k) = \binom{2n+1}{2k+1}\mathrm{Cat}(n-k)$ and little Schröder numbers $s = \mathrm{A001003}$ ($s(0)=1$, Narayana sum $s(n)=\sum_{j=1}^n 2^{j-1} N(n,j)$), $\sum_{k=0}^{\lfloor n/2 \rfloor} T(n-k,k) = s(n+1)$ is recomputed for $n=0..40$. At $n=8$, the unique matching index gives `24310 + 60060 + 18018 + 660 + 1 = 103049 = s(9)`. Six independent counts agree on `103,049`: `antidiagonal_sum`, `schroeder_by_narayana`, `schroeder_by_recurrence`, explicit enumeration `list_bracketings(10)`, `bracketings_by_forest_count`, and `kirkman_cayley` dissections of an 11-gon (`[1, 44, 616, 4004, 14014, 28028, 32032, 19448, 4862]`, full triangulations `4862 = catalan(9)`).
  2. **Second number (`310,952` vs `310,954`):** Visits all $s(10) = 518,859$ bracketings of a negation leaf followed by 10 leaves via `stream_bracketings(11, table)` and counts `first_group_size(tree) == 2` (negation governs one constituent), cross-checked against `beginning_constituents_total` (no enumeration) and $(s(9)+s(10))/2 = 310,954$. Records exact mismatch `model_minus_transmitted = 2` (`verdict: "open: neither candidate is certified"`):
     - *Candidate A (Netz / Acerbi 2003):* `one_letter_neighbours(310952)` yields `40` Greek alphabetic-numeral single-letter perturbations (zero rank omitted because zero has no letter); only `negation_governs_exactly_one_constituent` (`310,954`) of `11` tested rules falls inside (`0/10` others), and `101,049` is likewise one rank-letter from `103,049`.
     - *Candidate B (unbracketed row omitted):* `unbracketed_readings(10)` gives `2` readings (`NOT (x1..x10)` and `(NOT x1) x2..x10`); `310954 - 2 = 310952` (`310954 - 1 = 310953` is also 1 letter away), noted as rejected in Acerbi (2003).
- **Verification status:** Pure Python `int` stdlib (`0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s; canonical JSON `payload_sha256=955fe40ef6bf236df259ef8d003493d2bdda4e9c8074cc4a7d869d6409375547`). `test_hipparchus_schroeder.py` runs known-answer tests, `26` must-fail controls, certificate tampering/forgery checks, and AST hygiene across `-I -B`, `-I -O -B`, `-I -B -W error`. New CI workflow `Hipparchus Schroeder Instance Exact CI` passes on Python `3.11/3.12/3.13`. No new Lean files (existing Lean proof is `lean/Math0/Frontier/OEIS/A281000.lean`); `aletheia mutate` not run.

### 2.2 `Foundation-0/aletheia` PR `#145` — History of Science Domain Pack & Law 2b Demo
- **Own terms (Phase 1):** Adds the 7th Domain Adaptation Pack (`domains/history-of-science-and-transmitted-sources.md`) for transmitted numbers, tables, and procedures in historical texts, updating pack counts (`6` → `7`) in `README.md`, `THEORY.md`, `docs/start/index.html`, `domains/README.md`, adding an `evidence/EXTERNAL_EVIDENCE.md` `PR-only` row for `Foundation-0/hist0ria`, and logging in `CHANGELOG.md`.
- **Exact operators & methodology rules:**
  1. **Domain mapping of Law 1–5, Own-Terms-First, and Law 2b:** Maps transmitted-source moves onto 5 of the 7 morphism families (`T1_GAUGE_SIMILARITY`, `T2_AFFINE_BREGMAN`, `T3_METRIC_CHART`, `T6_SUBSPACE_PROJECTION`, `T7_ORDER_DOMAIN_RESIDUAL`; `T4`/`T5` none proposed; scribal slips explicitly non-morphism 1-DoF-per-figure candidates).Codifies three `G2` constraint-counting rules learned from correcting `hist0ria` (`f5704fc`): derived figures do not double-count, mathematical facts are not text constraints, and parameters must be calibrated on a subset and evaluated on held-out figures (or leave-one-out). Enforces exact `int`/`Fraction`/`math.isqrt` brackets (zero floats) and anchor provenance.
  2. **Executable Law 2b demo (`examples/law2b_transmitted_number/run_demo.py` → `aletheia.gates_v2.certify_transformational_steelman`):**
     - *Rescued case (Liu Hui, 263 CE, radius `10^6 hu`):* `true_squared_sides()` via exact `isqrt` brackets at `PRECISION=10**40` proves `G0` literal failure (`267949192431 != 267949193445`). Searches `12` pre-declared `T7_ORDER_DOMAIN_RESIDUAL` conventions (`PLACES=0..5`, `MODES=("floor","nearest")`, `transform_dof=2`, `transform_rank=1`); `4` fit `side_12`, and uniquely `(1, "floor")` reproduces all `5` held-out targets (`3` independent constraints: `side_24, side_48, side_96`, excluding derived `quarter_48, quarter_96`). Null panel of `12` tables (`10` ±1-unit shifts on held-out targets + `2` true cut/rounded tables) yields `0/12` passes (`max_null_rate=1/10`) → `CERTIFIED_TRANSFORMED_EXACT` (`dof_margin=1`).
     - *Refused case (Shen Kuo, 1088 CE small-print note "52" vs main text "43"):* `myriads_needed(lines) = (len(str(3**(lines*lines))) - 1) // 4`; `21` lines yields `52` (`19` needs `43`), giving `dof=1, constraints=1` and `9/50` nearest counts reachable → refused by `G1_NULL_FALSE_PASS_EXCEEDED` (and `G2_DOF_EXCEEDS_CONSTRAINTS` even if nulls were clean).
     - *Seven must-fail controls:* verifies exact gate refusal codes `G4_RAW_FALSIFIED_FORBIDDEN`, `G0_LITERAL_CLAIM_NOT_FAILED`, `G3_SILENT_GOALPOST_MOVING`, `G2_DOF_EXCEEDS_CONSTRAINTS`, `G1_INSUFFICIENT_NULL_RESOLUTION`, `G2_NOT_FIXED_GLOBALLY`, and `G1_TRANSFORMED_TARGET_FAILED`.
- **Verification status:** Pure Python stdlib (`int`/`Fraction`/`isqrt`, zero floats, zero bare `assert`s; uses `**` exact `int` power), `19` tests in `tests/test_example_law2b_transmitted_number.py`, R4 3-mode parity (`PASS LAW2B_TRANSMITTED_NUMBER rescued=1 refused=1 controls=7`). PR body reports `411 tests` (`0` failures, `1` skipped), `13/13` mutants killed, `audit-check --strict`, `gate-v2 --self-test`. CI currently `11/15 SUCCESS` (`verify-r4-r5 (3.12)` ×2, `twin-coherence` ×2, `evidence-tracks` ×2, `CodeQL` ×5), `4` (`3.11`/`3.13`) `IN_PROGRESS`.

### 2.3 `Foundation-0/cave-expedition` PR `#38` — Post's Affine Class Companion for Bamana `RM(1,4)`
- **Own terms (Phase 1):** Places the `32` affine Boolean functions on `GF(2)^4` already certified under the Bamana item in `symbiosis/historical-operators/verify_historical_operators.py` (`bamana_rm14_codewords = 32`, `bamana_rm14_orth_a16_verified = true`) inside Emil Post's 1941 five-class functional-completeness classification (`zero_preserving`, `one_preserving`, `monotone`, `self_dual`, `affine`). Explicitly scoped as `N0` known mathematics adding no ethnographic claim.
- **Exact operators & invariants (`symbiosis/historical-operators/verify_post_affine_class.py`):**
  1. **Live sibling binding & P1 (Three routes to `RM(1,4)`):** Imports `verify_historical_operators` (`vho`), reads `vho.pingala_nasta_bits(4, k)` point order and live `vho.run_theorem_t2()` fields (`32` and `True`). Verifies set equality across Route A (`c0 ^ (a.x)` on sibling points), Route B (fast binary Möbius transform over all `65,536` 4-input tables filtering `algebraic_degree <= 1`; degree counts `[-1..4] = [1, 2, 32, 2048, 32768, 65536]`), and Route C (`XOR` + `NOT` closure of the 4 coordinate projections). Confirms `GF(2)` closure, weights `{0:1, 8:30, 16:1}`, pairwise Hamming distances `{8:480, 16:16}`, and `0/512` 1-bit perturbations remaining in the family.
  2. **P2 (Post's 5-class theorem on all `65,535` nonempty 2-input connective sets):** Compares brute-force composition closure (`4,096` triple compositions) against `escapes_every_class` on all `65,535` sets: `65,535/65,535` exact agreement (`64,800` complete, `735` incomplete, `26` closures, sole complete `{NOR, NAND}`). Leave-one-class-out controls misjudge `{zero:216, one:216, monotone:12, self_dual:0, affine:212}` sets (`affine` sole obstruction on `212` sets, e.g. `{XOR, TRUE}`). Exhibits 3-input witness `{MAJORITY, NOT}` escaping the other 4 classes while generating a `16/256` self-dual closure.
  3. **P3 (2-input affine slice):** Proves parity test equals degree $\le 1$ on the `8` affine binary connectives (`512/512` compositions affine), `{XOR, TRUE}` generates all `8`, each of the `8` non-affine connectives completes `{XOR, TRUE}`, `{AND, XOR}` generates the `8` zero-preserving connectives, and embedding 2-input connectives into `GF(2)^4` hits `96/96` affine vs `0/96` non-affine inside the `32`, covering `22/32` while `10/32` require `3` or `4` variables (`popcount(moebius & linear_mask) >= 3`).
- **Verification status:** Pure `int` stdlib (zero floats, zero `math.log`, zero bare `assert`s; strict JSON parser rejecting floats & duplicate keys; double-SHA256 certificate `payload_sha256=f177b750...`, `certificate_sha256=461e6283...`), `23` tests in `test_post_affine_class_r5.py` (including re-signed forgery refusal and boolean-for-int confusion), `22/22` CI checks `SUCCESS` (`post-affine-class` 3-mode + `aletheia-audit`). **Declared gap:** `aletheia mutate` (`175` sites) verdict is `NOT_SHOWN` (only 1 site killed by hand in `POST_AFFINE_CLASS_REPORT.md`).

---

## 3. Author-Graph & Cross-PR Dependency Architecture (SOP-10)

### 3.1 The 6-PR `hist0ria` Hub-and-Spoke Cluster (Opened `2026-12-04T03:40Z–04:17Z`)
All 6 PRs were opened as Drafts by `zero-aska` (commits by `mithrax-exo` + `Claude Fable 5.2`). Searching GitHub (`gh search prs "hist0ria"` and `gh search prs --author zero-aska`) finds **no other PRs** referencing `hist0ria`; `Foundation-0/hist0ria` has only PR `#1` and `2` branches (`main`, `excavation/other-houses-and-transformed-fits`).

```
                      Foundation-0/hist0ria#1 (Draft, ca267752, 03:40:54Z)
                 [other-houses (14 checks) | transformed-fits (8 cases) | METHOD | atlas (12 tests)]
                 /           |                |                |               \
                v            v                v                v                v
   incentre-lattices#114  math0#77      aletheia#145   cave-expedition#38  bayt-al-hikma#27
     (0e425763, 04:01Z) (e67f6a4e,04:02Z)(a43eba83,04:11Z)(d7f305d2,04:15Z)(e9459d12,04:17Z)
     Nine Chapters 9.16  Hipparchus 103049  7th domain pack  Post affine class  al-Kashi polygons
     + tangent-sphere    -> A281000 (1)    + Liu Hui / Shen  -> Bamana RM(1,4) + Liu Hui 1/3 &
     -> t*, 2-chem       + Plutarch 310952   Kuo Law 2b demo   (`vho.run_t2`)   Seki/Aitken rules
```

### 3.2 Dependency & Coupling Edges
- **Upstream → Downstream (`hist0ria#1` → 5 spokes):** Every spoke cites `Foundation-0/hist0ria#1` (`Draft`) as its source study (`math0#77` README; `aletheia#145` pack, demo README, `CHANGELOG.md`, and `evidence/EXTERNAL_EVIDENCE.md`; `cave-expedition#38` PR body and `POST_AFFINE_CLASS_REPORT.md` Thread 5; `incentre-lattices#114`; `bayt-al-hikma#27`).
- **Downstream → Hub (`hist0ria#1` `README.md` at `ca26775`):** Commit `ca26775` edited only `hist0ria/README.md` after `f5704fc` to link all 5 downstream draft PRs under *"Where this went"* and list unsubmitted `atlas` items (`Minggatu` → `math0`, `al-Khalīl` → `bayt-al-hikma`, Law 2b family spec adoption → `aletheia`, plus `continuum` notes not opened).
- **Code-level runtime / spec coupling:**
  - `hist0ria#1` (`run_law2b_gate.py`) consumes `aletheia.gates_v2.certify_transformational_steelman` at `main` (`5fd1a24`), so `aletheia#145` has **no** gate-code dependency blocking `hist0ria#1`.
  - `cave-expedition#38` (`verify_post_affine_class.py`) dynamically imports `verify_historical_operators` (`main`) and asserts `bamana_rm14_codewords == 32` and `bamana_rm14_orth_a16_verified is True`.
  - `math0#77` mirrors `results/oeis-a281000` (`main`) formulas/Narayana definitions without importing or editing `results/` or `lean/`.
- **Recent sibling `zero-aska` cross-repo indexing PRs:** `Foundation-0/ground0#3` (open, registers 8 entries across main/pending PRs), `Foundation-0/f0#70` (open, Workbench site), `Proven-Commons/proving-grounds#4` (open), `Foundation-0/continuum#16` (merged) & `#23` (open Anthology), `Foundation-0/fractals#62` (open).

---

## 4. Turn-0 Interposition (`HIST0RIA_INTERPOSE_B.json`), Anomalies & Forward Unlocks

### 4.1 `portal_ingest_interpose.py` Summary (`5/7` Pillars Hit, `8` RAG Hits)
Ran domain-stripped mathematical primitives through `portal_ingest_interpose.py --title "hist0ria-cluster-B" --json` (`schema: aletheia.turn0_interpose.v1`, `law5_guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`):
- **Pillars hit (`5/7`):**
  1. `architecture_silicon` (`score=2`: `spectral`, `recurrence`) → `track-s164` (`FWHT_256` / `Monarch-3` / `bent4`), `track-s126` (`HoloEmit`), `track-s189` (`SiliSphere`), `track-s156b` (`FWHT_256 x bent4`).
  2. `historical_heritage` (`score=2`: `fixed-radix`, `recurrence`) → `track-s164`, `track-s138` (`bayt-al-hikma` interposition), `repo:Foundation-0/bayt-al-hikma`, `portal:P193`.
  3. `optimization_quantization` (`score=2`: `ternary`, `fixed-radix`) → `track-s77`, `track-s31`, `track-s67` (`A16_BlockH4`), `track-s175d`.
  4. `physical_engineering` (`score=1`: `degrees of freedom`) → `track-s21h`, `track-s21d`, `track-s20a`, `track-s37`.
  5. `verification_swarm` (`score=1`: `fail-closed`) → `track-s160`, `track-s168`, `track-s201`, `track-s147`.
  - *Pillars at `0`:* `pure_math_formal` (missed regex due to plural `"certificates"` / `"tropical semiring"` not matching `"tropical quadrature|feynman"`; covered structurally by `math0` + RAG hits) and `bio_connectome` (genuinely `N/A` for Cluster B).
- **Top `EXACT_OPERATOR_VERIFIED` RAG hits (`8/8`):**
  - `track:track-s21b-escher-self-application-dual-miner` (`rrf=115/594`, `ppr=9293/1000000`)
  - `tradition:T3_south_asian_prosody_grammar_kerala` (`rrf=137/783`, `ppr=313/50000`)
  - `tradition:T7_mediterranean_african_gears_sona_gf2` (`rrf=71/420`, `ppr=559/100000`) — exact structural match to `cave-expedition#38` Bamana `GF(2)` parity!
  - `track:track-s62b-aletheia-ceer-engine` (`rrf=7/50`, `ppr=1777/500000`)
  - `track:track-s143-south-asia-exact-operators` (`rrf=1/8`, `ppr=4521/1000000`)
  - `track:track-s164-fourier-mux-holosphere-v5` (`rrf=4/33`, `ppr=217/50000`)
  - `repo:Foundation-0/ramanujan` (`rrf=2/17`, `ppr=2087/500000`)
  - `track:track-s156b-bias-monarch2-fwht-head` (`rrf=331/2847`, `ppr=929/250000`)

### 4.2 Anomalies, Review Opportunities & Forward Unlocks
1. **Mutual Draft Citation & Commit-Pin Drift (`SOP-18` / Merge Order):** All 3 Cluster B PRs cite `Foundation-0/hist0ria#1` as a `Draft` / `PR-only` source, while `hist0ria#1` (`ca26775`) cites all 5 downstream PRs. Additionally, `aletheia#145` `evidence/EXTERNAL_EVIDENCE.md` pins `hist0ria#1` at commit `f5704fc`, whereas `hist0ria#1` HEAD is `ca26775` (same `verify_transformed_fits.py` SHA256 `64d1c842...`; only `README.md` changed). Merge `hist0ria#1` first (or stabilize its final commit), then update `EXTERNAL_EVIDENCE.md` and `hist0ria/README.md` when undrafting.
2. **Incomplete `aletheia mutate` Coverage (`cave-expedition#38`, `math0#77`):** `cave-expedition#38` explicitly flags `aletheia mutate` (`175` sites) as `NOT_SHOWN` (only 1 site killed by hand), and `math0#77` ran `audit-check` without `aletheia mutate`. Running full R5 mutation sweeps before ready-for-review closes the verification parity gap with `aletheia#145` (`13/13` killed).
3. **In-Progress CI Runs:** Wait for `math0#77` `Lean verification / Build and audit every result` (`1` job) and `aletheia#145` `verify-r4-r5 (3.11)` / `(3.13)` (`4` jobs) to complete before marking ready.
4. **Domain-Specific Subtle Points for Reviewers:**
   - *`math0#77` numeral-model mismatch caveat:* Candidate A (`one_letter_neighbours`) tests 1-character substitution in Greek *alphabetic* notation (omitting zero), while the Perseus source writes both numbers out in words (`README.md` notes this cleanly).
   - *`aletheia#145` Law 2b scope notes:* `run_demo.py` uses `ast.Pow` (`**`) on exact integers (permitted in `aletheia`, disallowed in `math0#77`'s stricter CI gate); the Liu Hui null panel has `N=12` perturbations (`max_null_rate=1/10`, just above `null_total >= 10` resolution floor); and `domains/history-of-science-and-transmitted-sources.md` permits `transform_dof=0` when a rounding place or constant is uniquely fixed by output notation/identity (admitted by `certify_transformational_steelman` as long as `t_dof < constraints` and `t_rank >= 1`).
5. **Forward Unlocks:**
   - **`RM(1,4)` ↔ `FWHT_256 x bent4` / `A_16` Hadamard Lattice (`Law 5`):** `cave-expedition#38` already ties Post's affine class `RM(1,4)` to `bamana_rm14_orth_a16_verified`; via the `bent4` Walsh-Hadamard transform (maximal Hamming distance from `RM(1,4)`), this connects directly to `HoloSphere-V5` (`track-s164`, `track-s156b`) and `SiliQuant` `A_16` / `BlockH4` codebooks (`track-s67`).
   - **`hist0ria` Atlas Ready-to-Port Candidates:** Atlas Test #6 (`Minggatu`'s Catalan power-series identity → `math0/results/oeis-a281000`), Test #4 (`Nine Chapters` 8.1 vs `aletheia` Bareiss certifier), and `T2_AFFINE_BREGMAN` / `T6_SUBSPACE_PROJECTION` worked demos to complete `domains/history-of-science-and-transmitted-sources.md`.
