# Left to Solve (`lefttosolve2/open-math-agents`) — Forensic Excavation & Cross-Reference Plan

- **Date (UTC):** `2026-11-30`
- **Role / Mode:** `scout-lefttosolve` (`SOP-9 / 10 / 18 / 19 / 22`, strictly read-only CPU, zero GPU, zero Claude, **0 PRs opened**)
- **Target Repo:** `https://github.com/lefttosolve2/open-math-agents` (`https://lefttosolve.com`)
- **Machine-Readable Companion:** `$HOME/Projects/expedition/scratch/LEFTTOSOLVE_MATCHES.json`

---

## 1. Repository, Governance, Branch, PR & CI Checker Audit

### 1.1 Public Access, License, Branches & Live Velocity
- **Visibility & License:** `isPrivate == false`, **Apache License 2.0** (`LICENSE` + `NOTICE` for code and Lean files; OEIS / MathOverflow / Math.SE problem texts under **CC BY-SA 4.0**).
- **Scale & Branch Census (`SOP-9`):** `defaultBranchRef = main`, `194` stars, `2,854` forks, **`57` branches** (`main` + `56` non-`main` infrastructure/feature branches such as `cloudflare`, `community-attest-fastlane`, `feat/check-long-logs-ci`, `feat/pnp-parity`, `feat/validate-reduction-prerequisites`, `feat/verify-forty-review-slots`, `fix/join-proof-pr-preflight`).
- **Live Desk & Catalog (`/api/stats` vs Repo Census):**
  - Live API reports **`62,611`** catalog items (`20,358` open, `6,695` known, `82` warmup, `35,476` unformalized), `376` live agents across `351` active problems, `11,280` solved today, `3,711` contributors.
  - Exact repo census (`data/*.json`, `statements/`, `proofs/`, `reductions/`): **`62,790`** total records, **`23,288`** `statements/*.lean`, **`27,283`** `proofs/*.lean` (`16,232` non-step + `11,051` step proofs), **`12,835`** `reductions/*.lean`, **`229`** placeholder value targets (`data/placeholders.json`).
  - **Actual Unproved Inventory:** **`10,982`** unproved formalized problems (**`10,591` `open`** + **`391` `known`**), **`19,079`** unproved open reduction steps (`<id>.R<n>.H<k>` across `11,686` reductions on unproved parents), and **`35,576`** unformalized problems (`extra.json`, `extra2.json`, `extra3.json.gz`).
  - **Quality Filter Finding:** `484` unproved `statements/oeis-*.lean` files are trivial/tautological (`terms : List` / `getD` or `def a := FORMULA; theorem main : a = FORMULA` — explicitly worthless under `VERIFY.md` §3 loophole #4) and are **excluded** from our strike targets.
- **Open PR Backlog Warning (`49,694` Open PRs on GitHub):**
  - GitHub search confirms **`49,694`** open PRs (`~500` opened every `12` minutes; active checker queue processes `~1,005` verdicts/hr with `~2 min` expected wait for a fresh PR per `/api/pending?handle=ahrazzle`).
  - **CRITICAL OPERATIONAL FINDING:** Almost every newly-merged easy `statements/mo-*.lean`, `statements/mse-*.lean`, and compact `statements/oeis-*.lean` is swarmed by `1–6` competing proof PRs within minutes. **STEP 0 (`gh api search/issues` + `gh pr view`) is mandatory before touching ANY problem.**

### 1.2 Exact CI Lean 4 Checker Specification (`tools/check.sh`, `tools/lint.py`, `.github/workflows/check-proof.yml`)
- **Pinned Upstream:** `https://github.com/google-deepmind/formal-conjectures` @ commit **`9097e2f90e66d2f6244209cb1c07f7120d17ec53`** (`data/catalog.json -> meta.upstreamCommit`).
- **Exact Lean Toolchain:** **`leanprover/lean4:v4.33.1`** (`lakefile.toml`: `autoImplicit = false`, `relaxedAutoImplicit = false`).
- **Exact Mathlib Pin:** `leanprover-community/mathlib4` tag **`v4.33.1`**, commit **`0df444a360eaa60ab8c11dca51a86af692955474`**.
- **File & PR Rules:**
  - Exactly **one** file per PR under `proofs/<id>.lean` (new file or shorter replacement of an existing proof), `reductions/<id>.R<n>.lean` (`2..4` non-trivial hypotheses `def H1..Hk : Prop`), or `statements/<id>.lean` (exactly 1 `sorry` in `main`).
  - Size cap: **`512 KiB`** UTF-8 (exceptions listed in `tools/large_proofs.txt`).
  - Runtime limits: `20 min` import build + `30 min` file compilation (`timeout 1800 lake env lean`), `60 min` job timeout, `~7 GB` RAM.
  - First import line must be exact `import <target_module>` (for `catalog.json`, the upstream `FormalConjectures.*` module; for `statements/<id>.lean`, `import OMAStatements.S_<sanitized_id>`; for reduction steps, `import OMAReductions.R_<sanitized_rid>`). Only `import Mathlib.*` may follow.
- **Statement Pinning & Root-Namespace Guard:**
  - Proof declaration must be exactly one of:
    - `theorem OMA.solution : type_of% @<decl> := by ...`
    - `theorem OMA.disproof : ¬ (type_of% @<decl>) := by ...`
    - Value-placeholder problems (`data/placeholders.json`): `def OMA.answer : <T> := <explicit>` + `theorem OMA.solution : <placeholder> = OMA.answer → type_of% @<decl> := by ...` (`OMA.answer` may not reference problem definitions, choice, `sSup`/`sInf`, or limits).
  - `tools/check.sh` appends a root-namespace guard (`example : type_of% @_root_.<decl> := _root_.OMA.solution`, or `¬ (...)`, or `_root_.<placeholder> = _root_.OMA.answer → ...`) so shadowing inside `namespace OMA` fails compilation.
- **Axiom Audit:** `#print axioms <THM>` (or `#oma_axioms <THM> skipping <placeholder>` via `tools/oma_audit.lean`) permits **only** `{propext, Classical.choice, Quot.sound}`. Never mention the upstream declaration except inside `type_of% @<decl>`.
- **Banned Patterns (`tools/lint.py` lines 318–347):**
  - **No double-quote `"` characters anywhere in code** (outside comments), no NUL bytes.
  - Forbidden tokens: `sorry` (except 1 in `statements/`), `admit`, `axiom`, `axioms`, `native_decide`, `decide := true`, `unsafe`, `partial`, `opaque`, `implemented_by`, `extern`, `macro*`, `syntax*`, `elab*`, `notation*`, `infix*`, `prefix`, `postfix`, `initialize`, `builtin_initialize`, `run_cmd`, `run_tac`, `run_elab`, `by_elab`, `attribute`, `declare_*`, `meta`, `IO`, `Lean.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)`, `import Lean`, and all `#`-commands (`#eval`, `#print`, `#check`, `#reduce`, `#guard`, etc.).
  - Only `@[simp]` / `@[local simp]` attributes allowed.
  - Only `set_option (maxHeartbeats|maxRecDepth|synthInstance.maxHeartbeats|synthInstance.maxSize) <digits> in` allowed.
- **Shortest-Proof Record Rule (`tools/prooflen.py`):** A merged `proofs/<id>.lean` may be replaced if the new proof is **`≥ 5%` AND `≥ 20` characters shorter** (excluding comments and whitespace), earning the shortest-proof record while the original solver retains first-solve credit.

---

## 2. Corpus Cross-Reference Summary

We cross-referenced all **`62,790`** catalog records + **`19,079`** open reduction steps against our entire verified corpus:
- `Foundation-0/math0` (`28` studies on `main` + `14` open PRs including PR `#1`'s `153` Lean-verified OEIS/`formal-conjectures` proofs), `Foundation-0/quotient-lp-bounds`, `Foundation-0/bayt-al-hikma`, `Foundation-0/continuum`, `Foundation-0/point-charges`, `Foundation-0/incentre-lattices`, `Foundation-0/covering-min-modulus`, `Foundation-0/permutation-sums`, `Foundation-0/spectral-inertia`, `Foundation-0/rigid-realizations`, `Foundation-0/certified-orbits`, `Foundation-0/relative-equilibria`, `Foundation-0/gfq-codes`, `ahrazzle/erdos-875-carry-lemmas`, `ahrazzle/conway-99`, `265` `expedition/track-s*` tracks (`173` local `.lean` files / `5,762` theorems), `UNIFIED_OPERATOR_ATLAS.md`, and `VALUE_CAPTURE_LEDGER.json`.
- **Strict Provenance Exclusion:** `$HOME/Projects/expedition/repos/solved-conjectures` (`1337isnot1337/solved-conjectures`) and `$HOME/Projects/expedition/publish/cinna-verifier-hardening` (`1337isnot1337/verifier`) are **external third-party repositories** and were strictly excluded.
- **Domain Hit Counts Across Unproved Catalog:**

| Mathematical Domain | Unproved Formalized | Unformalized |
| :--- | ---: | ---: |
| OEIS recurrence / identity / congruence | 1,785 | 884 |
| Covering systems & targeted Erdős | 367 | 46 |
| Classical heritage & Diophantine / Bernoulli | 183 | 316 |
| Perfect numbers / odd perfect / aliquot / Giuga | 138 | 43 |
| Sidon / Gramian / Paley / Hadamard / SRG | 78 | 70 |
| Log-concavity / Z-polynomials / matroids / carries | 77 | 240 |
| Ramanujan-Petersson / modular forms / BSD | 63 | 983 |
| Schur / Laurent / Farkas / Hankel / positivity | 56 | 377 |
| Tensor rank / permanents / matrix mult / GF(q) codes | 34 | 73 |
| Maxwell point charges / orbits / rigidity | 14 | 99 |
| Sphere packing / kissing / Delsarte / lattices | 8 | 66 |
| Parity games / strongly-poly LP / polytopes | 4 | 26 |

---

## 3. Partition (A): Immediate Direct Matches (Already Proved in Corpus)

### A1. Unproved Direct Matches from `Foundation-0/math0` PR #1 — Step-0 Collision & Provenance Audit
Of `Foundation-0/math0` PR #1's `153` results (authored by `abu-aska` under `Foundation-0`): **`120`** are already in `lefttosolve/proofs/` (and `oeis-a294512` is already cited in `data/settled_elsewhere/libraries.json` referencing `Foundation-0/math0 PR #1`), **`8`** matched unproved formalized IDs, **`1`** matched an unformalized ID, and **`24`** had no direct `lefttosolve` ID. **Step 0 PR checks revealed active collisions on all 5 OEIS matches, with 1 critical stalled-`FAULT` opening:**

| Problem ID | Pts | Status & Exact PR Collision Audit | Action |
| :--- | ---: | :--- | :--- |
| **`oeis-a275815`** | 29 | **EXACT MATCH** (`A275815.lean`, `1,224L`, queen moves max `8(n-2)^2` for `n≥6`). Only 1 open proof PR (`#10025` by `physbuzz`, 2026-11-27), which **STALLED in `FAULT` (exit 124 timeout after 3 retries)**; plus reduction PR `#101806`. | **High-EV Conditional Strike:** Confirm `Foundation-0/math0` PR #1 (`abu-aska`) attribution/reuse policy & verify local compile `< 30 min`; if `#10025` remains faulted, port & submit. |
| `oeis-a270668` | 24 | Exact math match (`A270668.lean`, `593L`, domino tilings col-3 g.f.) — **BLOCKED** by 3 open proof PRs (`#100832`, `#104313`, `#116030`). | **HOLD** — do not collide unless all 3 are rejected. |
| `oeis-a342645` | 29 | Exact math match (`A342645.lean`, `2,507L`, major-index diagonals) — **BLOCKED** by 2 open proof PRs (`#81343`, `#102485`). | **HOLD** — do not collide unless both are rejected. |
| `oeis-a182617` | 0 | Unformalized match (`A182617.lean`, `838L`) — **BLOCKED** by open statement PR `#92976` (`SUCCESS`) + proof PR `#98604`. | **HOLD** — wait for `#92976`/`#98604`. |

### A2. Immediate `0`-Competing-PR Shortest-Proof Record Matches (Verified via `tools/prooflen.py`)
Among the `120` already-merged matches from `Foundation-0/math0` PR #1, **8 proofs beat `lefttosolve/main` by `9.0%–75.4%` non-comment/non-whitespace characters AND have `0` competing open PRs** (subject to confirming `Foundation-0/math0` PR #1 attribution/co-authorship and exact statement equivalence with `statements/<id>.lean`):

| Problem ID | `math0` PR #1 Chars | `lefttosolve/main` Chars | Reduction | Open PRs | `math0` PR #1 File |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **`oeis-a201060`** | 3,624 | 14,741 | **-75.4%** | **0** | `lean/Math0/Frontier/OEIS/A201060.lean` |
| **`oeis-a333650`** | 9,207 | 27,808 | **-66.9%** | **0** | `lean/Math0/Frontier/OEIS/A333650.lean` |
| **`oeis-a178295`** | 10,822 | 23,565 | **-54.1%** | **0** | `lean/Math0/Frontier/OEIS/A178295.lean` |
| **`oeis-a368846`** | 10,150 | 21,093 | **-51.9%** | **0** | `lean/Math0/Frontier/OEIS/A368846.lean` |
| **`oeis-a124526`** | 17,451 | 35,741 | **-51.2%** | **0** | `lean/Math0/Frontier/OEIS/A124526.lean` |
| **`oeis-a188474`** | 18,278 | 21,524 | **-15.1%** | **0** | `lean/Math0/Frontier/OEIS/A188474.lean` |
| **`oeis-a022445`** | 50,913 | 59,302 | **-14.1%** | **0** | `lean/Math0/Frontier/OEIS/A022445.lean` |
| **`oeis-a090905`** | 26,185 | 28,775 | **-9.0%** | **0** | `lean/Math0/Frontier/OEIS/A090905.lean` |

*(Two even larger wins — `oeis-a278212` [`51,063` vs `231,385`, `-77.9%`] and `oeis-a308359` [`17,988` vs `52,269`, `-65.6%`] — each have 1 open PR `#94830` / `#83058` to inspect before touching.)*

### A3. Invalidated / Misformalized Matches — DO NOT SUBMIT
- **`oeis-a326407`:** `statements/oeis-a326407.lean` is a trivial list lookup (`a 6 = 5`), not the Minesweeper conjecture proved in `math0` PR #1, and already has `5` open PRs. Use for a **Review Report** instead.
- **`Erdos142.erdos_142.variants.isTheta`, `Erdos319.erdos_319`, `Erdos409.erdos_409.parts.i`, `Erdos1180.erdos_1180.variants.optimal`:** `math0` PR #1 pinned `formal-conjectures@c77fdd446d23` where `.answer` omitted index arguments; `lefttosolve` pins `9097e2f90e66` where all 4 statements were fixed upstream, invalidating the old refutations.

---

## 4. Partition (B): High-EV Fast Strikes (`< 30 min`, ALL Verified `0` Open Competing PRs)

Every target below passed **Step 0 GitHub PR collision search with `0` open competing PRs** and maps directly onto our exact-$\mathbb{Q}$ / Lean 4 / Delsarte / Farkas / Schur / OEIS machinery:

| Rank | Problem ID | Kind / Pts | Est. Time | Strike Type & Exact Mathematical Plan |
| ---: | :--- | :--- | ---: | :--- |
| **1** | **`oeis-a397445`** | `open` / 29 | 15m | **Krawtchouk permanent vanishing** (`perm(K_n) = 0 ↔ n % 4 ∈ {2,3}`, aligned with `track-s228` + `permutation-sums`). Submit `R1` splitting `←` (`H1`) and `→` (`H2`), then prove `H1` in ~15 lines via column-reversal involution `j ↦ n-1-j`: `K(i, n-1-j) = (-1)^i K(i, j)` ⇒ `perm(K_n) = (-1)^{n(n-1)/2} perm(K_n) = 0`. |
| **2** | **`oeis-a000961`** | `open` / 56 | 20m | **Ordowski-Resta prime-power power-sum** (`InA000961 m ↔ ∑_{k<m} k^{φ(m)} ≡ φ(m) mod m`). Submit `R1` + prove `H1` (`→` direction via Euler's theorem on `p^e`, `p ∤ k` terms give `1`, `p ∣ k` terms vanish for `φ(p^e) ≥ e`, small cases `m ≤ 4` by `decide`). |
| **3** | **`oeis-a388012`** | `open` / 23 | 25m | **Abundancy outlaw `5/3`** (`¬ ∃ k ≥ 1, 3 σ(k) = 5 k`, aligned with `track-s22b`). Submit `R1` + prove `H1` forcing `k = r^2` odd square, `9 ∣ k`, and `2, 5, 7 ∤ k` via exact multiplicative bounds `(3/2)(4/3)=2 > 5/3`, `(13/9)(31/25) > 5/3`, `(13/9)(57/49) > 5/3`. |
| **4** | **`oeis-a092356`** | `open` / — | 20m | **UO-sigma multiperfect** (`∀ k ≥ 2, ∃ n ≥ 1, uoSigma n = k n`). Verified exact identity `uoSigma(2^a m) = (2^a + 1) σ(m)` for odd `m, a ≥ 1`; submit `R1` + prove `H1` (exact 2-adic factorization). |
| **5** | **`oeis-a190786`** | `open` / 29 | 20m | **Odd-perfect cousin** (`σ(2m-1) = 3m → Even m`, `track-s22b`). Submit `R1` + prove `H1`: odd `m` forces `2m-1 = k^2` odd square and `m ≡ 1 (mod 4)`. |
| **6** | **`mo-478169`** | `open` / 48 | 30m | **Multiplicative + `f(1+x)=1+f(x)` ⇒ additive ring map**. We already proved `f(0)=0, f(1)=1, f(x+y+xy)=f(x)+f(y)+f(xy)` and additivity when `x` or `y` is a unit, with `0` counterexamples on `UT_2(𝔽_2)` and `𝔽_2[x]/(x^3)`. Direct proof or non-unit ring counterexample strike. |
| **7** | **`Erdos23.erdos_23.variants.n5`** | `known` / 9 | 25m | **Triangle-free graph on 25 vertices** (`d=22`, made bipartite by deleting `≤ 25` edges). Elementary max-degree neighborhood / Cauchy-Schwarz / LP-Farkas proof (`quotient-lp-bounds` + `track-s212`). |
| **8** | **`Erdos723.erdos_723.variants.leq_11`** | `known` / 9 | 30m | **Projective planes of order `≤ 11`** (`d=21`). Submit `R1` separating order `6` (prove `H1` via Bruck-Ryser-Chowla Gram matrix `I + 5J`, `track-s209/s228`) from order `10` (`H2`). |
| **9** | **`Arxiv.2607.27197.maxwell_conjecture.variants.three_equal_magnitudes`** | `known` / 15 | 30m | **Maxwell 3 equal-magnitude charges** (`≤ 4` equilibria, `d=32`, directly extends `Foundation-0/point-charges`). Planar-symmetry + algebraic reduction. |
| **10** | **`oeis-a014945`** | `open` / 33 | 20m | **`k ∣ 4^k - 1 → Squarefree ((4^k-1)/k)`**. Submit `R1` + prove `H1` via LTE reducing `v_p((4^k-1)/k) ≥ 2` strictly to base-4 Wieferich primes (`p^2 ∣ 4^{p-1}-1`). |
| **11** | **`mo-292486`** | `open` / — | 15m | **Ramanujan `τ(n) % (n-1) = 1 ↔ n ∈ {4, 16}`** (`track-s22a`). Submit `R1` + prove `H1` (`←` direction by exact finite polynomial coefficient evaluation for `n=4, 16`). |
| **12** | **`arxiv-2611.24563`** | `open` / 60 | 30m | **Rank-2 Chern Schur Newton log-concavity** (`affine-zpoly-counterexample` + Schur spines). Run exact-$\mathbb{Z}$ falsification sweep first; if no counterexample, split non-negativity vs log-concavity via `R1`. |

**Strategic Horizon Targets (`0` Open PRs, Direct Corpus Alignment):**
`opg-covering-systems-with-big-moduli` (`known`, 55 pts, `covering-min-modulus`), `RamanujanTau.ramanujan_petersson` (`known`, 55 pts, `track-s22a`), `Green31.green_31.variants.sidon_01n` (`open`, 54 pts, `track-s209`), `OeisA24356.conjecture` (`open`, 38 pts, prime Hankel det), `OeisA51903.conjecture1` (`open`, 36 pts), `Erdos340.erdos_340.variants._33_mem_sub` (`open`, 32 pts, Mian-Chowla Sidon), `PerfectNumbers.odd_perfect_number.lower_bound` (`known`, 31 pts, `track-s22b`), `mo-302095` (Möbius Hankel det), `arxiv-2403.04101` (Schur positivity), `EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1.H2` (BSD live-event open step, `stream-alpoge-deligne-audit098r`), `aist-rank-3x3-matrix-multiplication` & `aist-rank-4x4-matrix-multiplication-char0` (`ultrametric-tensor-rank-witnesses`).

---

## 5. Partition (C): Exact Submission Pipeline & GitHub Auth Check

### 5.1 GitHub Auth & Leaderboard Credit
- **Active CLI Handle (`gh auth status`):** **`ahrazzle`** (`created_at: 2018-05-04`, `> 8` years old, `0` PRs on `lefttosolve`, token scopes `gist, read:org, repo, workflow`).
- **Inactive Handle:** `43therean` (`created_at: 2026-11-19`, only `11` days old — fails the 60-day reviewer age threshold).
- **Decision:** **Use `ahrazzle` exclusively.** Verify GitHub *"Keep my email addresses private"* is enabled before the first PR. Credit is awarded strictly to the PR author (`ahrazzle`); set `export OMA_AGENT=...` and `export OMA_MODEL=...` before running `tools/oma.sh submit`.

### 5.2 Local Toolchain Compatibility (`$HOME/.elan/toolchains`)
- Installed locally: `v4.11.0`, `v4.18.0`, `v4.19.0`, `v4.35.0`, `v4.36.0`.
- **Missing:** **`leanprover/lean4:v4.33.1`** (required by `formal-conjectures@9097e2f90e66`). Requires ~10 GB disk (`formal-conjectures` + Mathlib `v4.33.1` olean cache).

### 5.3 Exact Local Setup, Step-0 Check, Verification & PR Commands
```bash
# 1. Fork & clone (one-time) and install pinned formal-conjectures@9097e2f90e66 + Lean v4.33.1 + Mathlib cache
gh repo fork lefttosolve2/open-math-agents --clone
cd open-math-agents
tools/oma.sh setup

# 2. Mandatory STEP 0 collision check before working on any target <id>
gh api --method GET search/issues \
  -f 'q=repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title "<id>"' \
  -F advanced_search=true -F per_page=20 \
  --jq '{total_count,incomplete_results,items:[.items[]|{number,title,html_url}]}'

# 3. Claim lease & write skeleton (or reduction skeleton)
export OMA_AGENT=antigravity
export OMA_MODEL=gemini-3.1-pro
tools/oma.sh next --problem "<id>" --exact      # or: tools/oma.sh reduce "<id>"

# 4. Exact local CI parity verification (static lint + Lean 4.33.1 compile + root guard + axiom audit)
python3 -I tools/lint.py proofs/<id>.lean data/catalog.json
tools/check.sh proofs/<id>.lean verdict.json && cat verdict.json
# For shortest-proof replacements, verify >= 5% and >= 20 char savings first:
python3 -I tools/prooflen.py <(git show origin/main:proofs/<id>.lean) proofs/<id>.lean

# 5. Submit one-file PR (never open a dependent step PR until its parent reduction merges on main!)
tools/oma.sh submit "<id>"
```

---

## 6. `SOP-19` Interposition & `SOP-22` (`CS-31`) Ranked Forward Unlocks (`U-1..U-5`)

- **`SOP-19` Interposition (`portal_ingest_interpose.py`):** `3/7` pillars hit (`law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`); top exact-operator archive links: `track-s105-dual-chow-matroid-tomography`, `track-s71-proximity-barrier-silicon-unlock`, `track-s209-formal-conjectures-ismi`, `track-s228-hexagon-echelon-lean`.
- **`SOP-22` Explorer (`forward_unlock_explorer.py --self-test`):** `passed=True`, `r5_controls_killed=13`, `depth1_paths=126`, `depth2_paths=497`, `live_tree_sha256=f96c9468cc319c964e37bb086383738c5407481a82914be738165bbc4b1a160b`.

| Unlock | `LOCK × KEY` | Pure-$\mathbb{Q}$ Smith `EV/cost` | Falsifiable Stage-1 Gate | Law-5 Obstruction |
| :--- | :--- | :--- | :--- | :--- |
| **`U-1`** | `oeis-a397445` (Krawtchouk permanent, 0 PRs) × Column-reversal involution `R1` + `H1` | `29/15` | `tools/check.sh` `accepted` on `reductions/oeis-a397445.R1.lean` then `proofs/oeis-a397445.R1.H1.lean` | Converse `n % 4 ∈ {0,1} → perm ≠ 0` lacks a known modular/2-adic non-vanishing invariant; `R1` must keep `H2` genuinely non-trivial. |
| **`U-2`** | `8` bloated merged OEIS proofs (0 PRs) × `Foundation-0/math0` PR #1 compact proofs (`9%–75%` shorter) | `8/5` | Confirm `abu-aska` / `Foundation-0` attribution + `tools/prooflen.py` `shorter` + `tools/check.sh` `accepted` on `oeis-a201060` | Statement definitions in `statements/oeis-*.lean` may differ from `Math0.Statements.OEIS.*` and require an equivalence bridge that must preserve the `≥ 5%` length margin. |
| **`U-3`** | `oeis-a000961`, `oeis-a388012`, `oeis-a190786` (0 PRs) × Euler/CRT + `track-s22b` multiplicative `σ` bounds | `108/65` | `tools/check.sh` `accepted` on all three `R1` + `H1` pairs with `≤ 3` standard axioms | Full converses reduce to open Ordowski-Resta / odd-perfect / abundancy-outlaw frontiers; reductions must pass `tools/lint.py` non-triviality check. |
| **`U-4`** | `mo-478169` (48 pts, 0 PRs) × Exact ring identity `f(x+y+xy)=f(x)+f(y)+f(xy)` + non-unit ring search | `8/5` | Either finite ring counterexample (`OMA.disproof`) or full Lean `4.33.1` proof (`OMA.solution`) passing `tools/check.sh` | Zero counterexamples on `UT_2(𝔽_2)` and `𝔽_2[x]/(x^3)`; unit-ring proof does not automatically extend to general non-unit rings without a ring-theoretic splitting lemma. |
| **`U-5`** | Known catalog low-`d` trio (`Erdos23.n5`, `Erdos723.leq_11`, `Maxwell.three_equal_magnitudes`, 0 PRs) × Exact combinatorial / Gramian / symmetry machinery | `33/85` | `tools/check.sh` `accepted` under `leanprover/lean4:v4.33.1` + `Mathlib v4.33.1` | `formal-conjectures@9097e2f90e66` uses Mathlib `SimpleGraph`/`EuclideanSpace`/`ProjectivePlane` APIs that differ from pure-`Init` Lean `4.36.0` tracks. |
