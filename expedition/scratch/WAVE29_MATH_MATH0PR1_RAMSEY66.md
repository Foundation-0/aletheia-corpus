# Wave-29 Excavation: `Foundation-0/math0` PR `#1` Merge + `Ergodex-Labs/Ramsey-6-6-result`

**Scout:** `scout-w29-f0-math` | **Date:** `2026-11-30` | **Mode:** CPU-only Read-Only (`SOP-9/10/16/18/19/22`, Law-2, Law-4)

---

## 1. `Foundation-0/math0` PR `#1` Merge & Open-PR Mergeability Audit

### 1.1 PR `#1` Merge Telemetry
- **Merge Commit:** `78410ae01f11ea8d1e8a6405b841ba3381466f54`
- **Merged At:** `2026-11-30T10:50:10Z` (`+133,068` additions, `0` deletions, `656` changed files)
- **Lean Toolchain & Dependencies (`lean/lean-toolchain`, `lean/lakefile.toml`):**
  - `leanprover/lean4:v4.33.1` with `mathlib` (`v4.33.1`) and `formal_conjectures` (`google-deepmind/formal-conjectures` pinned at `c77fdd446d23539302aa73bcfae4a9fa962b8382`).
  - **Axiom & Statement Gate (`lean/Math0/Audit.lean`):** `#math0_audit` permits ONLY `[propext, Classical.choice, Quot.sound]` (rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` / `native_decide`, custom axioms). `#math0_proves` / `#math0_refutes` / `#math0_answers` / `#math0_refutes_every_answer` enforce syntactic `stripMData` type equality against pinned upstream statements.
- **Theorem Inventory (`catalog.json`, `RESULTS.md`):** **153 verified results** (`112` `OEIS-frontier/*` + `41` `Arxiv/*`, `Books/*`, `ErdosProblems/*`, `GreensOpenProblems/*`, `OEIS/*`):
  - `74` `new-result` (all 74 judged `routine` by independent assessors)
  - `55` `known-result-first-formalization`
  - `17` `known-result-already-formalized`
  - `7` `misformalization` (including `ErdosProblems/142`, `319`, `409`, `1180`, `GreensOpenProblems/44`, `BugeaudDistributionModuloOne/Problem10_6`)
  - **Area distribution:** Discrete geometry (`81`), Number theory (`33`), Sequences and series (`16`), Combinatorics (`12`), Combinatorics + Number theory (`3`), Algebraic geometry / Nonassociative algebra (`2`), Algebraic geometry / Linear algebra (`1`), Real analysis (`1`), Group theory (`1`), Complex analysis (`1`).

### 1.2 Open-PR Mergeability Check (`Foundation-0/math0`)
All 12 open study/track PRs in `Foundation-0/math0` (`#42`, `#43`, `#48`, `#49`, `#60`, `#61`, `#62`, `#63`, `#64`, `#66`, `#67`, `#71`) report `mergeable: true` against newly merged `main` (PR `#1` placed its code under `lean/`, `results/`, `review/`, `scripts/`, `templates/`, `tests/`, `catalog.json`, `RESULTS.md`, `AREAS.md`, `CONTENTS.md`, whereas open PRs target `studies/`). Open PRs `#3` (`UNKNOWN`) and `#4` (`CLEAN` onto `#3`) are unrelated `gfq`/`codetables` tracks.

### 1.3 Exact-Operator Cross-Pollination (`OWN_TERMS_FIRST`)
- **`Foundation-0/quotient-lp-bounds` & `Foundation-0/aletheia`:** `OEIS-frontier/A278212` (`results/oeis-a278212/README.md`, `lean/Math0/Frontier/OEIS/A278212.lean`) proves Kagey's bishop/queen mobility conjecture via exact flow (LP-dual) certificates in Lean 4, with `A275815` adding a 1-page charging proof for $n \ge 8$.
- **`Foundation-0/cave-expedition` & `Foundation-0/continuum`:** `Math0.Audit` (`stripMData` syntactic statement check) and matrix-inverse/Catalan-band theorems (`A127767`, `A127755`, `A281000`, `A123710`, `A350557`) provide candidates for pure-`Init` Lean `v4.36.0` extraction without Mathlib.
- **`Foundation-0/ramanujan`:** `ErdosProblems/835` ($J(18,9)$ chromatic number $\ge 11$), `ErdosProblems/1008` ($C_4$-free subgraphs), `ErdosProblems/1010` (Rademacher triangles), and `AREAS.md` §4 (small Ramsey numbers outside classical table).
- **`spectral-inertia`:** `AREAS.md` §2 Hardin transfer-matrix $D+r$ theorem + `A223395` ($4\times 4$ grid walks), `A320099` ($5\times n$ no-leaf subgraphs), `A121750` (deco polyominoes).
- **`Foundation-0/bayt-al-hikma` (`SOP-16`):** `A093726` ($[1+i; 1+i, \dots]$ convergents), `A356360` (continued-fraction prime denominators), `A005590` (Stern sequence fibbinary zeros), `A350900` (Dirichlet convolution).

---

## 2. `Ergodex-Labs/Ramsey-6-6-result` & Full `Ergodex-Labs` Portfolio (`SOP-9/10/18`, Law-2, Law-4)

### 2.1 Public Boundary & Portfolio Enumeration (`SOP-9/10/18`)
- `Ergodex-Labs/Ramsey-6-6-result`: `isPrivate == false` (`8` stars, default branch `main`, pushed `2026-11-30T07:59:58Z`). No other public repos exist under `orgs/Ergodex-Labs/repos`; sole contributor `EDexMath` (`https://github.com/EDexMath`) has `0` public repos under `users/EDexMath/repos`; Hugging Face `Ergodex-Labs` and `EDexMath` return `[]` for models and datasets.
- Non-`main` branches: none (`main` only). Open/closed PRs: `[]`.

### 2.2 Mathematical Claim & Architecture (`proof.tex`, `check_dual.py`, `verify.py`)
- **Exact Claims:**
  1. $R(5,6) \le 81$ (Theorem 1; prior SOTA $85$).
  2. $R(6,6) \le 144$ (Theorem 2; prior SOTA $160$ unpublished / $165$ Mackey 1994).
- **Method:** Flag Algebra ($m=7$ at $n=81$; $m=8$ color-orbit-averaged $p_H = p_{\bar H}$ into `6,090` orbits from `12,170` types at $n=144$) + Angeltveit–McKay neighborhood gluing (`src/verify_gluing_*.cpp`) + `8,321` LP and `91` SDP certificates (including the 2 headline certificates).
- **Zero-Float Certificate Format (`RAMSEY_DUAL_V1` in `check_dual.py`):**
  - Pure Python stdlib (`fractions.Fraction`), `assert`-guarded (refuses `-O` / `PYTHONOPTIMIZE`), canonical integer regex `_RE_INT`/`_RE_NAT`.
  - Every PSD block $Z_b = Z_{\text{int}} / D_b$ ($D_b > 0$) is certified either via integer Cholesky + diagonal dominance $R = 2^{2b} Z_{\text{int}} - D_b L_{\text{int}} L_{\text{int}}^T$ ($R_{ii} \ge \sum_{j\ne i}|R_{ij}|$) or exact-$\mathbb{Q}$ $LDL^T$ ($D_k \ge 0$).
  - Proves $\beta \le a^T x \le U$ with strict gap $\Delta = \beta - U > 0$:
    - **Order 81:** `87` PSD blocks, `1,722` columns, `308` eq, `185` le; $\beta_{81} = 1437226358112449149916958531 / 665665000000000000000000000000000$, $U_{81} = 0$, $\Delta_{81} = \beta_{81} > 0$.
    - **Order 144:** `233` PSD blocks, `7,194` columns, `280/401` eq, `624` le; $\beta_{144} = 5984714930496166891768480817316823133 / 40977977096875000000000000000000000000000000$, $U_{144} = 31592433925129868587 / 877818517375800000000000000000000$, $\Delta_{144} = 14022183626730058466334173851848316600619 / 96011400337978125000000000000000000000000000000 > 0$.

### 2.3 Local CPU Verification & Law-4 Audit Findings
- **`python3 -B verify.py quick`:** **PASS** (both exact-$\mathbb{Q}$ dual replays `Order 81` and `Order 144` verified locally).
- **`python3 -B tests/negative_tests.py . --workers 4`:** **100/103 PASS**, **Stage 1 PASS** (`5,329,007` BDM+AM25 `.g6` graphs verified $(K_s, I_t)$-free; `101` catalog cuts + `12` axiom-free $R(2,k)$ cuts, `0` violations; extremal graphs `37` $R(4,6,35)$, `328` $R(5,5,42)$, `Paley(101)` $\implies R(6,6)\ge 102$).
- **Law-4 Caveats / Quarantine Notes:**
  1. **Manifest SHA-256 Mismatch on `README.md` (`3/103` negative test failures):** `README.md` hash (`c648545f...`) differs from `MANIFEST.json` (`e116bb17...`) because the human-written statement header was prepended after `MANIFEST.json` generation, causing `verify_all.py` Stage 0 manifest check to reject unmodified `README.md`.
  2. **External Inputs (`proof.tex` §5):** Relies on published starting upper bounds ($R(4,6)\le 41$, $R(5,5)\le 46$) and **completeness/coverage** of McKay's `.g6` censuses (order-24 $(4,5)$ census of `352,366` classes and extreme-edge slices). Membership of bundled `.g6` graphs is verified locally; exhaustiveness of McKay's published census is an external literature dependency.
  3. **Full replay (`verify.py full`):** Not executed in this scout turn (16-worker C++/Python gluing + 8,321 LP / 91 SDP rebuild; recommended for Stage-1 follow-up).

---

## 3. Turn-0 Interposition (`SOP-19`) & Pure-$\mathbb{Q}$ Smith Ranking (`EXP-Q116a..e`)

- **`portal_ingest_interpose.py`:** `3/7` pillars hit (`pure_math_formal` score `4`, `architecture_silicon` score `3`, `optimization_quantization` score `1`), `8` RAG hits (`Foundation-0/quotient-lp-bounds`, `track-s212`, `track-s154`, `track-s102`, `track-s204`, `Foundation-0/ramanujan`, `Foundation-0/math0`, `Foundation-0/cave-expedition`).

| Rank | Experiment | Smith `EV/cost` ($\mathbb{Q}$) | `p_success` ($\mathbb{Q}$) | `cost` ($\mathbb{Q}$) | Target Repos & `<10m` CPU Kill Gate (`KILL_IF`) |
|---|---|---|---|---|---|
| `U-1` | `EXP-Q116a` | `63/4` (`15.7500`) | `9/10` | `1/2` | `aletheia` + `quotient-lp-bounds`: Port `RAMSEY_DUAL_V1` integer Cholesky+DD & `Fraction` $LDL^T$ verifier; cross-check `A278212` LP-duals. `KILL_IF`: any of 87+233 blocks fails independent `Fraction` $LDL^T$/DD within 5m. |
| `U-2` | `EXP-Q116b` | `53217/20000` (`2.6609`) | `729/1000` | `2/1` | `ramanujan` + `math0`: Test orbit-averaged Flag SDP ($p_H=p_{\bar H}$) + `ErdosProblems/835,1008` on Paley/Cayley Ramsey gaps. `KILL_IF`: fails to beat Lovász $\vartheta$ / Turán ceiling within 8m. |
| `U-3` | `EXP-Q116c` | `729/320` (`2.2781`) | `729/1000` | `2/1` | `cave-expedition` + `continuum`: Extract `Math0.Audit` `stripMData` + `A127755`/`A127767` inverse-Catalan to pure-`Init` Lean 4.36.0. `KILL_IF`: fails `lake build` without Mathlib within 8m. |
| `U-4` | `EXP-Q116d` | `2601/1600` (`1.6256`) | `2601/4000` | `2/1` | `bayt-al-hikma` (`SOP-16`): Verify `A093726` $\mathbb{Q}[i]$ CF convergents & `A356360`/`A005590` via Bareiss determinant invariants. `KILL_IF`: fails exact-$\mathbb{Q}[i]$ check for $n \le 200$ within 5m. |
| `U-5` | `EXP-Q116e` | `783/625` (`1.2528`) | `72/125` | `2/1` | `spectral-inertia`: Lift `A223395`/`A320099` transfer-matrix $D+r$ bounds to Bareiss exact-$\mathbb{Q}$ charpoly checks. `KILL_IF`: charpoly fails to match recurrence on first $D+r$ terms within 5m. |
