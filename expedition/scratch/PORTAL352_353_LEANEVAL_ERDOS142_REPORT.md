# Portals 352 & 353 Excavation Report — `AxiomMath/LeanEval-solutions` & `0thernes/erdos-142-atlas`

- **Date:** `2026-12-02` (UTC)
- **Scope:** Full public verification (`SOP-9`, `SOP-18`), deep static & live Lean 4.35.0 / Python audit, author-graph & symmetric Hugging Face expansion (`SOP-10`, `SOP-18`), Turn-0 domain-stripped interposition (`SOP-19`, `SOP-16`), exact-operator transfer & obstruction analysis (`Law 5`), and disk-only upstream candidate staging (`SOP-23`).
- **Novelty & Oracle Tag (`Law 4`):** `N0` (excavation & independent verification of public repositories); `exact` (live Lean 4.35.0 `#print axioms`, live 312-case SHA-256 clause & witness replay, exact `Fraction` sandwich check `D=1..51`) + `anchor` (GitHub API & HF Hub metadata).

---

## 1. Public Verification & Repository Metadata (`SOP-9`, `SOP-18`)

Both target repositories were verified **`private: false`** (`visibility: public`) via standalone `gh api` calls, with full branch, PR, and issue enumeration:

| Portal | Repository | `private` | License | Stars | Lang | Default Branch (`HEAD`) | Non-Default Branches (`ahead`/`behind`) | PRs (Open / Closed) | Issues | Files |
|---|---|---:|---|---:|---|---|---|---|---:|---:|
| **352** | `AxiomMath/LeanEval-solutions` | `false` | `Apache-2.0` | `5` | Lean | `main` (`0d9be0a3aaad5d3c5479e7ea883224f9e040e07c`) | `0` | `0` / `0` | `0` | `89,602` (`89,563` `.lean`) |
| **353** | `0thernes/erdos-142-atlas` | `false` | `Apache-2.0` | `0` | Python | `main` (`a740261f4749ca3ad85f6b8181aa8536285c6fd6`) | `5` — all `ahead_by=0` (`claude/dossier-pages-dec1` `-148`, `claude/erdos142-continue-dec1` `-151`, `claude/papers-audit-dec1` `-144`, `claude/registers-audit-dec1` `-142`, `codex/verify-edition-20261201` `-160`) | `0` / `4` (`#1..#4` merged `2026-12-01`) | `0` | `1,841` (`94` `.lean`, `359` `.py`) |

### `0thernes/erdos-142-atlas` Commit `19b251ba` vs `HEAD` (`a740261f`)
- Commit `19b251ba955560c2474137db12ee5db503b33e38` (*"Publish the merged source for the period-54 and interval-365 results"*) sits before the final 1 December verification wave (`HEAD` adds `grok-dossier/lab/verified_sat/replay-2026-12-01/*`, `GrokMaxCardEnum.lean`, `docs/research/interrupted-audit/*`, and updated manifests).
- **Exact diff of the 4 PI-cited files between `19b251ba` and `HEAD`:**
  - `grok-dossier/lab/g1_consistency.py`: **0 bytes changed**.
  - `grok-dossier/lab/g1_consistency.json`: **0 bytes changed**.
  - `papers/suite/p1/src/07_novelty.md`: **0 bytes changed**.
  - `lab/neon_plateau_replay/README.md`: **+5,111 bytes** added between `19b251ba` and `HEAD` (section *"Earlier construction and exact finite maxima"* citing Halbeisen & Halbeisen 2005 for $T=\{0,1,3,4,9,10,12,13\}\pmod{27}$, proving $f_{3,D}(27q+14)=8(q+1)$ for $19\le D\le 26$ via $27f_{3,19}(n)\le 8n+104$, and recording Lean/C++ scope and Raff–Zeilberger priority).

---

## 2. Deep Audit — Portal 352 (`AxiomMath/LeanEval-solutions`)

### Architecture, Toolchain & Coverage
- **Benchmark Target:** [`leanprover/lean-eval`](https://github.com/leanprover/lean-eval) (`private=false`, `Apache-2.0`, `55`★), a comparator-based Lean 4 benchmark (`321` total problem manifests; `138` members in frozen `v1.toml`, `2` in `v2.toml`).
- **Lean Toolchain & Dependencies:** `leanprover/lean4:v4.35.0` in both Lake projects (`autoImplicit = false`, `relaxedAutoImplicit = false`):
  - `stacks/` (`8,837` files, `allowNonModules = true`): `mathlib4` (`56a00585`) + `AxiomMath/Stacks` (`c496df0d`). Solves **6** algebraic-geometry / analytic-number-theory problems (`8` main declarations): Weil conjectures (`11,352` new / `1.5M` reused lines), Ramanujan–Petersson for $\tau$ (`111K` / `1.5M`), Petrow–Young Dirichlet Weyl bound (`338K` / `1.5M`), Kollár–Lieblich–Olsson–Sawin topological reconstruction (`304K` / `2.0M`), Sawin–Shusterman Chowla & twin primes over $\mathbb{F}_q[T]$ (`74,198` / `1.6M`, 2 thms), and Faltings' theorem / Mordell conjecture (`89,296` / `988K`, 2 thms).
  - `cfsg/` (`80,760` files): `mathlib4` (`07406378`) + `TauCetiProject/TauCeti` (`1f9b4414`) + `AxiomMath/CFSG` (`965a0775`). Solves **5** group-theory problems, each provided both **unconditionally** (`Solution.lean` via `CFSGComparator.classification`) and **conditionally** (`SolutionConditional.lean` parameterized by `hCFSG : TauCeti.ClassificationStatement.{0}`): Absolute profinite rigidity of $\mathrm{PSL}(2,\mathbb{Z}[\omega])$ (`531K` / `3.6M`), 5-transitive finite groups (`32,890` / `3.6M`), Nikolov–Segal strong completeness (`145K` / `3.6M`), Ore conjecture (`1.5M` lines across `77,674` files! / `3.6M`), and Schreier conjecture (`45` / `807K`).
- **Notable Proof-Engineering Mechanisms:**
  - Lean 4.35 **`module` / `public import` / `public section` encapsulation** in `cfsg/LeanEval/Ore/Solution.lean` so clients load only the public statement closure instead of private bodies of ~50,000 sporadic/Lie certificate modules.
  - **Kernel-dense (`KDense`) certificate reduction** (`quickRfl`, explicitly never `native_decide`) paired with meta-level table-packing commands (`#krows_multi`, `#fixkit_tables`) whose outputs are re-checked inside the Lean kernel (`FixKit.Sound`).
  - Machine-readable `formalization.yaml` (v0.4 schema) + `comparator/*.json` configs declaring exact `challenge_module`, `solution_module`, `theorem_names`, and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.

### Static Hygiene & Vacuity Audit (`sorry` / `axiom` / `native_decide` / `unsafe`)
- **`sorry`:** GitHub code search returned `65` files (`16` deliberate `Challenge/*/{Clean,Fast}.lean` benchmark statement stubs + `3` YAML/TOML config mentions + `46` `.lean` files under `cfsg/` & `stacks/`). Parsing ALL `46` non-Challenge `.lean` files with a nested Lean comment/string stripper verified **`46/46` comment-only mentions, `0` real code `sorry` occurrences**.
- **`native_decide`:** `4` search hits (`cfsg/LeanEval/Ore/Sporadic/MLoc/{G27/Id,NonReal/Kd62,NonReal/Kd94,NonReal/Kd104}/Main.lean`) — ALL `4` are doc comments explicitly stating *"verified by kernel reduction (`quickRfl`, never `native_decide`)"*; **`0` real `native_decide` calls**.
- **Custom `axiom`, `implemented_by`, `ofReduceBool`, `trustCompiler`, `extern`:** `9` hits for `"axiom "` — ALL `9` are doc comments or `formalization.yaml`/`ATTRIBUTION.md` text (**`0` custom `axiom` declarations**); `0` hits for `implemented_by`, `ofReduceBool`, `trustCompiler`, `extern`.
- **`unsafe`:** `2` hits (`cfsg/LeanEval/Ore/Sporadic/{HNK,FixKit}/Cmd.lean`), both `liftTermElabM <| unsafe evalConst ...` inside compile-time `elab` macro commands that pack `Nat` tables for subsequent kernel-checked proofs (`FixKit.Sound`) — they do **not** inject `Lean.trustCompiler` into theorem axiom closures.
- **Evaluator / Scope Limitation (Honest Law-4):** Full live `lake build` of `LeanEval-solutions` was not executed locally (would require downloading multi-GB Mathlib/Stacks/CFSG/TauCeti `.olean` caches and building 89k files); `formalization.yaml` explicitly marks `review.status: self-assessed` (`AxiomProver` autonomous synthesis). No defects found to stage upstream (`SOP-23`: none).

---

## 3. Deep Audit — Portal 353 (`0thernes/erdos-142-atlas`)

### Audit of the 4 Cited Files
1. **`grok-dossier/lab/g1_consistency.py` & `g1_consistency.json`:**
   - Re-executed live against committed OEIS b-files `bA003002.txt` (`N=0..211`, SHA `6efd1e6a...`), `bA003003.txt` (`N=1..142`), `bA003004.txt` (`N=1..115`), `bA003005.txt` (`N=1..147`): **`0` violations** (increment `r[n]-r[n-1] in {0,1}`, subadditivity `r[m+n]<=r[m]+r[n]`, `k`-monotonicity `r_k(n)<=r_{k+1}(n)`), **`24/24` sandwich checks PASS** ($\beta_k(D) \le r_k(L)/L \le (1+D/L)\beta_k(D)$ at $L=(k-1)D+1$), **exact JSON equality** with committed `g1_consistency.json`.
   - **Extended Independent Verification:** We extended the `k=3` sandwich oracle across ALL `D=1..51` (`L=3..103` using `06_records.md` Table 1 exact $\beta_3(D)$ and `bA003002.txt`): **`51/51` PASS**.
   - **Code & Edge-Case Findings:** (a) Bare CWD-relative paths fail unless invoked from `grok-dossier/lab/`; (b) `d.setdefault(0,0)` would not catch a corrupted `0` row, and neither base identities ($r_k(n)=n$ for $1\le n<k$, $r_k(k)=k-1$) nor $\beta_k(D)$ monotonicity are checked; (c) random-deletion heuristic picks $p=\sqrt{N/(2\cdot\text{nap})}=0.09782$ (density $p/2=0.04891$) rather than the optimal $p^*=\sqrt{N/(3\cdot\text{nap})}=0.07987$ (density $\frac{2}{3}p^*=0.05325$, $+8.87\%$); correctly exposed the atlas's 10× typo (`0.003` vs $N^{-2/3}=0.02821$).
2. **`lab/neon_plateau_replay/README.md`:** Documents the independent C++17 overlap-graph replay ($14,273,328$ vertices, $19,925,242$ edges, $129$ relaxation rounds, integer potential $h(0)=104 \implies 27 f_{3,19}(n) \le 8n+104$) paired with the period-27 word `000001011010001000010000011` (Halbeisen & Halbeisen 2005) yielding $\beta_3(D)=8/27$ and exact finite maxima $f_{3,D}(27q+14)=8(q+1)$ for $19\le D\le 26$. Honest computer-assisted labeling.
3. **`papers/suite/p1/src/07_novelty.md`:** Rigorously separates **known** (`r_k(N)` values in OEIS A003002–A003005, $r_3(212)\in\{43,44\}$ Ergezer 2026, $s_3=\Theta(\sqrt{N})$ Csajbók–Nagy 2025, Bloom's tautology note), **new as infrastructure/computation** (312 CakeML-checked LRAT proofs, rows $71\le N\le 84$), and **new as far as searched** ($\beta_3(D)$ for $19\le D\le 51$, $\mathrm{SA}_1=4N/7$, $\mathrm{SA}_{R2}<N/2$ for $N\ge 17$), while explicitly acknowledging MathSciNet/zbMATH were not searched.

### Live Lean 4.35.0 Audit of the `G2` `r_k(N) >= t <-> SAT` Theorem & Axiom Hygiene
We built `ProgressionClauses`, `SatPrefixCounter`, `G2SequentialCounter`, `IntervalMaximum`, and `Witness211` **live on local Lean `v4.35.0`** (zero Mathlib, pure `Init`) and ran `#print axioms`:
- **Axiom Hygiene (`PASS`):**
  - `G2SequentialCounter.exists_extension_iff`, `G2SequentialCounter.g2_model_iff`, `G2SequentialCounter.missing_overflow_counterexample`: `[propext, Classical.choice, Quot.sound]`
  - `Erdos142Sat.satisfies_rows_iff_apFree`: `[propext, Classical.choice, Quot.sound]`; `outside_interval_counterexample`: `[propext, Quot.sound]`
  - `SatPrefixCounter.{rows_determine_cells, canonical_rows, interval_clauses_iff, exists_extension_iff}`: `[propext, Classical.choice, Quot.sound]`
  - `ErgezerWitness211.cardinality`: **no axioms (`[]`)**; `admissible`: `[propext, Quot.sound]`; `lower211`: `[propext, Classical.choice, Quot.sound]`
  - **`sorry` / `native_decide` / custom `axiom`:** **0** in all finite/G2/witness proofs. The sole `sorry` in `lean/Erdos142Patched.lean:160` is the open Erdős #142 conjecture (`erdos_142_patched`), completely absent from all finite theorem axiom closures.
- **Edge Cases (`k=2`, `t=1`, `t=N`, `N=0`) & Exact Scope of `G2SequentialCounter.g2_model_iff`:**
  - Preconditions are `hk : 2 ≤ k`, `ht : 1 ≤ t`, `hn : t ≤ n`. Thus `k=2` is cleanly supported (`APFreeList 2 S` enforces $|S|\le 1$), `t=n` and `t=1` have explicit branches in `clauses n t` (with `t=n=1` matching both), and `n=0` is cleanly excluded by `1 ≤ t ≤ n` (no vacuous misuse). Two built-in negative counterexamples (`missing_overflow_counterexample`, `outside_interval_counterexample`) guard against encoding vacuity.
  - **Verified Structural Gap #1 (Missing Top-Level `r k n` Bridge Theorem):** `G2SequentialCounter.g2_model_iff` proves only the **fixed-`bits` projection**:
    `(∃ aux, Erdos142Sat.satisfies (selected bits n) (Erdos142Sat.rows k n) ∧ satisfies bits aux (clauses n t)) ↔ APFreeList k (selected bits n) ∧ t ≤ (selected bits n).length`.
    It does **not** actually state or prove `(∃ bits aux, ...) ↔ t ≤ Erdos142Patched.r k n`! We proved that exact 25-line pure-`Init` bridge theorem (`g2_sat_iff_le_r`) live in Lean 4.35.0 (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) and staged it as an upstream candidate (`SOP-23`).
  - **Verified Structural Boundary #2 (Typed `Lit` vs Flat DIMACS `Int`):** `ExportG2Counter.lean` assigns DIMACS variable numbers via `StateM (Std.HashMap (Nat × Nat) Nat)`; injectivity/equisatisfiability of that numbering is not proved in Lean, only checked finitely on the 312 instances + `1≤n≤9` (honestly disclosed in `lab/astra_audit/encoding-proof.md`).

### Live 312-Instance SHA-256 Replay & Exact Status of `N=212`, `r_3(212)`
- **312-Instance Replay (`ALL LIVE PASS`):**
  - `grok-dossier/lab/verified_sat/replay-2026-12-01/verify.py`: **PASS** — `312` nontrivial UNSAT cases (`k=3: 75 [N=3..77]`, `k=4: 64 [N=4..67]`, `k=5: 98 [N=5..102]`, `k=6: 75 [N=6..80]`), `326` lower-bound witnesses verified, `14` trivial `T>N` rows distinguished, `6,714,592,070` LRAT bytes bound to HOL4-verified `cake_lpr` (`s VERIFIED UNSAT`) receipts.
  - `grok-dossier/lab/verified_sat/lrat_replay.py --check-archive`: **PASS** (`312` archived receipts agree).
  - `lab/astra_audit/verify_grok_encoding.py`: **PASS** (`312` historical CNF SHA-256 matched; `111,333` AP + `344,624` cardinality clauses; `8,194` small-`N` Horn closure checks).
  - `lab/astra_audit/check_lean_clauses.py`: **PASS LIVE** — compiled Lean `ExportProgressionClauses` + `ExportG2Counter` match **312/312** historical CNF SHA-256 digests + 6/6 mutation controls!
  - **Verified Bug in `replay-2026-12-01/verify.py` (Reproduced Live):** Line 116 checks `if args.table == HERE / "cases.tsv": check_manifest(...)`. Because `HERE` is `.resolve()`d absolute, passing a relative `--table` pointing to the exact same `cases.tsv` **silently skips `check_manifest`** (reproduced live: corrupted `run.json` exited `rc=1` with default flag, `rc=0` with relative `--table`!). Additionally, `verify.py` omits `cnf_sha256_match is True`/`drup_sha256_match is True` on `results.jsonl` and strict `type(...) is int` checks on `N`/`claimed_r`/`lrat_bytes`. (Note: `run.json["source_sha256"]["lrat_replay.py"]` differs from `HEAD` intentionally because `run.json` pins historical `source_revision` `a79f9736`, where we verified the SHA matches `adb83cd52b6d...`.)
- **Exact Verified Status of `N=212`, `r_3(212) ∈ {43, 44}` (`OPEN`):**
  - **`t=43` Lower-Bound Witness (`VERIFIED`):** Mehmet Ergezer's (`arXiv:2606.04016v1`) 43-site subset of `[1, 211]` (`lab/witness211/N212_K43_witness.json`, SHA `41377c0d...`) is verified live in Python (`lab/witness211/verify.py`: `11,025` interval triples, `12,341` occupied triples, `0` violations), in Lean 4.35.0 (`ErgezerWitness211.lower211 : 43 ≤ r 3 211`, zero custom axioms), and by direct DIMACS clause evaluation (`grok-dossier/lab/r3_212/check_model.py`: `0` false clauses on `N=211,T=43` [`8,381` vars / `549,147` clauses] and `N=212,T=43` [`8,425` vars / `552,951` clauses]).
  - **`t=44` Upper Bound (`OPEN — NO DRAT/LRAT CERTIFICATE`):** `N=212` is **outside** the 312-instance `cake_lpr` table (which ends at `N=77` for `k=3`). At `N=212, T=44` (`8,594` vars, `575,257` clauses), `check_model.py` rejects only the specific 43-site model (`1` false clause: final cardinality bound). Both `kissat` (interactive timeout) and HiGHS MILP (`lab/out/r3_212_milp.json`: 600.51s timeout, `fun=-37.0`, `mip_gap=0.189`) were inconclusive, and the subadditivity split bound $\min_{1\le a\le 211} (r_3(a)+r_3(212-a))=44$ (attained at $a=1,211$) cannot separate 43 from 44. Thus $r_3(212)\in\{43,44\}$ remains **strictly open** with **no UNSAT certificate**.

---

## 4. Author-Graph, Symmetric HF & Outbound Link DAG (`SOP-10`, `SOP-18`)

- **`AxiomMath` GitHub (`78` public repos, `1,557`★; `0` direct HF org repos):** Top sibling Lean/tooling portals: `axplorer` (`202`★), `axiom-lean-engine` (`193`★, MIT), `CFSG` (`181`★), `Stacks` (`158`★), `Putnam2025` (`117`★), `IMO2026` (`106`★), `erh-totally-real` (`85`★), `PrimeGapsLib` (`50`★), `axle-mcp-server` (`38`★, MIT), `RamanujanPetersson` (`25`★), `Weil` (`22`★), `MMP` (`10`★), `Mordell` (`7`★), `gdm-formal-conjectures` (`5`★), `erdos-public`, `lean-metrics`. On Hugging Face, third-party mirrors exist (`introvoyz041/AxiomMath`, `MoteMath/lean-builds-AxiomMath-*`) and unrelated LeanEval datasets (`formalmathatepfl/lean-eval-benchmark`, `EPFL-LARA/lean-evaluation-benchmark`, `humanfia-lab/lean-eval-source`).
- **`0thernes` (Alexander S. Donahue) GitHub (`95` public repos, `122`★; `0` HF repos):** Massive zero-Mathlib Lean 4.35.0 six-kernel formalization portfolio, notably sibling `erdos-142-frontier-dossier` (`23` Lean thms, Rust $\beta_3(19..26)=8/27$), `0thernes-research-archive` (canonical SHA-256 + RFC 3161 archive), `apollonian-sandpile-markov` (`884` decls), `clifford-radon-stabilizers` (`929` decls), `weyl-magic-{obstruction,stabilizer}-frontier`, `zero-error-torus-frontier`, `unsolved-mathematics`, `unsolved-problems-mega-atlas`.
- **Depth 1 → 2 Outbound DAG (all GitHub nodes verified `private=false`):**
  - Portal 352 → `leanprover/lean-eval` (`55`★, `321` problems) → `ImperialCollegeLondon/AnnalsChallenge` (`31`★); Portal 352 → `AxiomMath/Stacks` (`158`★), `AxiomMath/CFSG` (`181`★), `TauCetiProject/TauCeti` (`351`★), `leanprover-community/mathlib4`, `mathlib-initiative/formalization.yaml` schema, 9 Annals/IHÉS/JEMS DOIs.
  - Portal 353 → `erdosproblems.com/142`, OEIS `A003002`–`A003005`, Halbeisen & Halbeisen (2005, EMS), Raff–Zeilberger (2009, `arXiv:0907.2831v2` + thesis), Ergezer (`arXiv:2606.04016v1`), `arXiv:2611.40206v1`, `leanprover/elan`, `casey/just`.

---

## 5. Turn-0 Interposition (`SOP-19`, `SOP-16`) & Exact-Operator Synergies / Obstructions

Saved Turn-0 gate output: `scratch/INTERPOSE_PORTAL352_353.json` (`3/7` lexical hits: `pure_math_formal`, `architecture_silicon`, `optimization_quantization`; manual Law-5 adjudication across all 7 pillars below):

| Pillar | Exact-Operator Synergy | Hard Law-5 Obstruction / Boundary |
|---|---|---|
| **Pure Math & Lean (`M5`, `EXP-Q123 Arm C`, `math0`)** | (1) `erdos-142-atlas`'s 94 zero-Mathlib Lean 4.35.0 files (`lean/`, `grok-dossier/lean-core/`, `neon4-dossier/lean/`) are a **direct out-of-distribution pure-`Init` evaluation suite** for `M5` (`aletheia-lean-triage`, 239K INT8 MLP) and `EXP-Q123 Arm C` (`-23.48%` solved calls, 0 false accepts) + `math0`. (2) `LeanEval-solutions`'s `module`/`public section` visibility, `comparator/*.json`, `formalization.yaml` v0.4, and `quickRfl` kernel-dense certificates transfer cleanly to `math0` & `aletheia --lean-audit`. | `LeanEval-solutions` depends on multi-million-line Mathlib + Stacks + CFSG/TauCeti (`up to 3.6M` reused lines), **strictly incompatible** with `M5` / `EXP-Q123 Arm C`'s pure-`Init` grammar — do NOT mix Mathlib tactic vocabularies into pure-`Init` micro-models without domain separation. |
| **Silicon / `OptiFab` (`EXP-Q126 Arm 4` CMOS `SOLG` + RTX 3080 `__shared__` SRAM & Arm 1 AVX2)** | `erdos-142-atlas`'s Lean-verified `g2_k3` CNFs give an **exact, non-synthetic combinatorial SAT benchmark suite** with sharp SAT (`T=r_3(N)`) vs UNSAT (`T=r_3(N)+1`) transitions: `N=10` (`34` vars/`70` cl), `N=20` (`120`/`290`), `N=30` (`251`/`648`), `N=50` (`611`/`1,706`), `N=77` (`1,319`/`3,897`). `N=10..50` fit completely inside RTX 3080 (`sm_86`) `48–100 KiB` `__shared__` SRAM and small CMOS `SOLG` circuits to test real witness-finding `pJ/solve` and SAT/UNSAT relaxation-energy separation! | **Completeness & Scale Wall:** Continuous Kirchhoff/*Physarum*/CMOS `SOLG` solvers are **incomplete** — they can discover SAT witnesses (lower bounds $r_3(N)\ge T$, checkable in $O(T^2)$ exact integer math) and probe phase-transition energy gaps, **but CANNOT emit DRAT/LRAT UNSAT refutation proofs** to certify $r_3(N)<T$. Moreover, `N=212, T=44` (`8,594` vars, `575,257` clauses) exceeds single-SM `__shared__` SRAM without hierarchical decomposition. |
| **Verification Swarm (`aletheia`, `M2`)** | `erdos-142-atlas`'s 3-tier chain (Lean typed-clause iff + Lean clause exporter SHA-256 binding to 312 historical CNFs + HOL4-verified `cake_lpr` + negative tamper theorems) transfers directly as a reusable `aletheia` SHA-256 replay + tamper-control template. | `verify.py` relative-path manifest bypass and missing `cnf_sha256_match` check confirm why `aletheia` enforces `.resolve()` canonical paths and fail-closed `type(x) is int`. |
| **Quantization / Bio / Historical Heritage (`SOP-16` `Bayt al-Hikma`)** | None (`N0`). | **Honest `SOP-16` / Law-5 wall:** Zero exact-operator transfer to `SiliQuant`/`Weft`, `S102` bio connectome, or `Foundation-0/bayt-al-hikma` classical Islamic scientific heritage texts (no vocabulary smuggling). |

---

## 6. Staged Upstream Candidates (`SOP-23` — Disk Only, NOT Posted)

- **`AxiomMath/LeanEval-solutions`:** None (0 real `sorry`, 0 `native_decide`, 0 custom `axiom`s detected).
- **`0thernes/erdos-142-atlas`:** **4 concrete verified catches** staged in `scratch/plans/UPSTREAM_DRAFTS/PORTAL352_353_UPSTREAM_CANDIDATES.md`:
  1. `verify.py:116` relative `--table` path silently bypasses `check_manifest` (`run.json`) — live-reproduced.
  2. `verify.py:23-27,76-92` omits `cnf_sha256_match`/`drup_sha256_match` validation on `results.jsonl` and strict `type(...) is int` bool-guards.
  3. `lean/G2SequentialCounter.lean` missing top-level `g2_sat_iff_le_r` theorem bridging `g2_model_iff` to `Erdos142Patched.r k n` — 25-line pure-`Init` Lean 4.35.0 proof live-verified (`0` `sorry`, standard axioms).
  4. `grok-dossier/lab/g1_consistency.py` CWD-relative I/O, missing `r[0]==0` / base-case / `beta` monotonicity checks, and `D<=13` staleness (`D=1..51` verified 51/51 PASS).
