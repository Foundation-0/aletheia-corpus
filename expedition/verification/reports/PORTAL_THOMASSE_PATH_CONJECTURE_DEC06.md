# Portal 536 Excavation & Adversarial Verification Report: `jbrukh/thomasse-path-conjecture`

- **Date / Agent:** `2026-12-06` (`thomasse-portal-scout`, `#7203`, `$0.00` CPU, `<400 MiB` RAM, zero GPU/PyTorch, strict `H4` 0-Claude)
- **Target Portal:** `https://github.com/jbrukh/thomasse-path-conjecture` (author: `jbrukh` / Jake Brukhman, CoinFund)
- **Verified Commit:** `main @ 808e0ad094d11804ab2bcfde141c853d553836cc` (`5` commits total, created `2026-12-06T03:48:44Z`, pushed `2026-12-06T05:20:18Z`, `2★`, `1` fork, `1` branch, `1` open PR `#1`, `0` open issues)
- **License & Quarantine Status:** **`license: null` (`spdx_id: null`, no root `LICENSE` file) — STRICT ZERO-COPY QUARANTINE (`Law 5` / `SOP-23`).** Zero lines of source code may be copied into `Foundation-0/*`, `Moissanite-Labs/*`, or `SiliGoedel-Qwen4` (`EXP-SGQ4-V1`) training corpora. Only non-copyrightable mathematical facts/operators, clean-room problem statements, and permissive (`Apache-2.0`) outbound tooling (`ammkrn/nanoda_lib`, `leanprover/lean4export`) are eligible for reuse.
- **Overall Verdict:** **`VERIFIED`** — Non-vacuous, faithful, standalone Pure-stdlib Lean `4.19.0` proof (`6,728` LOC across `44` `.lean` files + `ReplayAllDegrees.lean`, `0` Mathlib, `0` `sorry`/`admit`/`native_decide`/custom `axiom`s, `1,464` kernel-replayed declarations across `42` modules, `[propext, Classical.choice, Quot.sound]` only) of **Thomassé's Directed Path Conjecture** (Oberwolfach 2005, Problem 1; Bondy & Murty Appendix A Problem 70) and its sharpness for every $d \ge 1$.
- **Honest Novelty Tag (`Law 4`):** **`N0`** for our audit/verification (independent audit & clean-room oracle of an external landmark proof; author acknowledges OpenAI `GPT-6 Astra` & `GPT-6.2 Astra` assistance in `main.tex:698-700`). Four concrete `SOP-23` hygiene/quarantine findings logged (zero upstream PRs/issues opened without PI sign-off).

---

## 1. Full Repo, Branch, Commit & Open-PR Excavation (`SOP-9`, `SOP-18`)

### 1.1 Repository Structure & Commit History
- **Branches (`1`):** `main` (`808e0ad094d11804ab2bcfde141c853d553836cc`). No non-`main` branches.
- **Commits (`5`, all by Jake Brukhman on `2026-12-06`):**
  1. `6e585c194f` (`03:48:39Z`): Publish the manuscript and standalone Lean verification
  2. `f68c62d8b9` (`04:29:52Z`): Expand the proof exposition and document the known sharp bounds
  3. `1e829cc67c` (`04:39:35Z`): Include the explicit graph-statement check in Lean verification
  4. `52a095f29c` (`05:02:04Z`): Map the manuscript sections to the Lean proof and document the TeX build
  5. `808e0ad094` (`05:20:14Z`): Introduce Thomassé's directed path conjecture in the README
- **Repository Contents:**
  - Manuscript: `README.md` (`13` lines), `main.tex` (`744` lines, self-contained `amsart` LaTeX with inline `picture` diagram and bibliography), `thomasse-all-degrees.pdf`.
  - Standalone Lean `4.19.0` package under `lean/`: `lean-toolchain` (`leanprover/lean4:v4.19.0`), `lakefile.toml` (`warningAsError = true`, `0` external dependencies), `lake-manifest.json` (`"packages": []`), `verify.sh`, `ReplayAllDegrees.lean`, `nanoda.json`, `README.md`, `IndependentCheck.md`, `Thomasse.lean` (`1` LOC), `Thomasse/{Basic,Counting,PathExtension,Reduction}.lean` (`800` LOC), `Thomasse/Reassembly/{RowOrder,Grid,Offsets,Sample,Layout}.lean` (`1,086` LOC), and `34` modules under `Thomasse/AllDegrees/*.lean` (`4,841` LOC). **Total library LOC: `6,728` lines (`44` `.lean` files, plus `24` lines in `ReplayAllDegrees.lean`).**

### 1.2 Open PR `#1` Full Audit (`gopikannappan/thomasse-path-conjecture:mathlib-statement`)
- **PR `#1` (`open`, `2026-12-06T16:58:08Z`, head `6d17453399f87ae3cf8c13d60445fc63b6fddebc`, `0` comments, `0` reviews):** `"Add a Mathlib-native statement of the theorem (Digraph + Finset.card)"` by `gopikannappan` (`gk.monk`, `30` public repos including `cryptography-specs`, `Plonky3-lean`).
- **PR Body Claims:** Independently reproduced `sh verify.sh` (`1,464` decls in `42` modules, standard axioms only) and Rust `nanoda` cross-check (`Checked 3158 declarations with no errors`) on a separate Linux machine.
- **Exact Statement Added (`mathlib/ThomasseMathlib.lean`, `66` lines, separate Lake package pinned to Mathlib `v4.19.0`):**
  ```lean
  theorem ThomasseMathlib.thomasse {V : Type*} [Fintype V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj]
      (oriented : ∀ u v, G.Adj u v → ¬ G.Adj v u)
      {d : ℕ} (hd : 0 < d)
      (outdeg : ∀ v, d ≤ (univ.filter (G.Adj v)).card) :
      ∃ p : Fin (2 * d + 1) → V, Function.Injective p ∧
        ∀ i : Fin (2 * d), G.Adj (p i.castSucc) (p i.succ)
  ```
- **Diff Audit:** Clean, sound 40-line transport via `Fintype.equivFin V` + `Finset.card_bij` calling `Thomasse.AllDegrees.finitePath`. Note: upstreaming PR `#1` (or the core proof) into Mathlib is legally blocked until `jbrukh` adds an explicit `Apache-2.0` (or `MIT`) `LICENSE` file.

---

## 2. Independent Formal Verification & Adversarial Tomography (`Laws 2, 3, 4`)

### 2.1 Guarded Local Lean Build, Axiom Audit & Kernel Replay
Executed under `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait-seconds 60 --timeout-seconds 300 --exec -- sh .../repo/lean/verify.sh` (`RC=0`, `1m24s`, `Lake 5.0.0-6caaee8`, `Lean 4.19.0`):

1. **Escape-Hatch Static Scan (`0` hits across all `45` `.lean` files):**
   - Regex `\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|csimp|ofReduceBool|trustCompiler)\b`: **ZERO** code occurrences (only 2 docstring prose mentions: `Audit.lean:4` `"axiom dependencies"` and `Prefix.lean:23` `"partial function"`).
2. **`lake build` (`warningAsError = true`):** `46/46` jobs succeeded with **0 warnings, 0 errors**.
3. **Verbatim Kernel-Checked Public Theorem Signatures (`Thomasse/AllDegrees/Audit.lean`):**
   ```lean
   @thomasse : ∀ {V : Type u_1} {E : V → V → Prop},
     Thomasse.Oriented E → ∀ {T : List V} {d : Nat}, 0 < d → Thomasse.MinOut E T d → Thomasse.Long E T (2 * d)

   @thomasseExact : ∀ {V : Type u_1} {E : V → V → Prop},
     Thomasse.Oriented E → ∀ {T : List V} {d : Nat}, 0 < d → Thomasse.MinOut E T d →
       ∃ x L y, Thomasse.Walk E x L y ∧ (L ++ [y]).Nodup ∧ L ++ [y] ⊆ T ∧ L.length = 2 * d

   @finitePath : ∀ {n d : Nat}, 0 < n → 0 < d →
     ∀ (arc : Fin n → Fin n → Bool),
       (∀ (x y : Fin n), arc x y = true → arc y x = false) →
       (∀ (x : Fin n), d ≤ (List.filter (arc x) (List.finRange n)).length) →
       ∃ p : Fin (2 * d + 1) → Fin n,
         (∀ (i j : Fin (2 * d + 1)), p i = p j → i = j) ∧
         ∀ (i : Fin (2 * d)), arc (p i.castSucc) (p i.succ) = true

   Thomasse.AllDegrees.sharpness (d : Nat) :
     ∃ E T, Thomasse.Oriented E ∧ Thomasse.MinOut E T d ∧ ¬Thomasse.Long E T (2 * d + 1)

   @GraphStatement.statement : ∀ {n d : Nat}, n > 0 → d > 0 →
     ∀ (arc : Fin n → Fin n → Bool),
       (∀ (x : Fin n), arc x x = false) →
       (∀ (x y : Fin n), x ≠ y → ¬(arc x y = true ∧ arc y x = true)) →
       (∀ (x : Fin n), d ≤ GraphStatement.rowSum (arc x) (List.finRange n)) →
       ∃ p : Fin (2 * d + 1) → Fin n,
         (∀ (i j : Fin (2 * d + 1)), p i = p j → i = j) ∧
         ∀ (i : Fin (2 * d)), arc (p i.castSucc) (p i.succ) = true
   ```
   Also verified milestones: `@throughFour` (`0 < d → d ≤ 4 → ...`), `@throughSeven` (`0 < d → d ≤ 7 → ...`), `@largePacking`, `@criticalThreshold`, and `@GraphStatement.concrete` (`n = 7, d = 2`).
4. **Axiom Audit (`57/57` audited theorems in `Audit.lean`):**
   - `thomasse`, `thomasseExact`, `finitePath`, `sharpness`, `GraphStatement.statement`, `GraphStatement.concrete`, `cyclicTournament`, `cyclicRow`, `throughFour`, `throughSeven`, and `40` internal theorems: **`[propext, Classical.choice, Quot.sound]`**.
   - `cyclicOriented`, `cutCycle`, `longPinStarts`, `shortPinStarts`, `rootContradiction`, `lapBound`: **`[propext, Quot.sound]`** (`0` `Classical.choice`).
   - `EndFamily.mobileQualifies`, `EndFamily.release`: **no axioms at all (`[]`)**.
   - **Zero** `Lean.ofReduceBool`, **zero** `Lean.trustCompiler`, **zero** `sorryAx`, **zero** custom axioms.
5. **Independent Kernel Replay (`ReplayAllDegrees.lean`):**
   - Output: **`Kernel replay accepted 1464 declarations in 42 project modules.`** (`42` = all `43` `Thomasse.*` modules except `Audit.lean`, which holds only `#check`/`#print axioms` commands).
   - **Toolchain Note on `leanchecker --fresh`:** Invoking `$HOME/.local/bin/leanchecker --fresh` under Lean `v4.19.0` via `host_resource_guard.py --pool lean` exited `1` with `toolchain 'leanprover/lean4:v4.19.0' does not have the binary .../bin/leanchecker` (the standalone `leanchecker` binary was introduced in later Lean 4 releases). `ReplayAllDegrees.lean` uses Lean `4.19.0`'s built-in `Lean.Replay.Environment.replay` per-module kernel replayer as the exact equivalent, supplemented upstream by `lean4export` + Rust `nanoda_lib` (`3,158` decls, independently confirmed by PR `#1`).

### 2.2 Adversarial Vacuity & Statement-Fidelity Tomography
- **No hidden vacuity or misstated definitions:**
  - `Oriented E := ∀ x y, E x y → ¬ E y x` enforces BOTH irreflexivity (`x = y`) and asymmetry (`x ≠ y`).
  - `MinOut E T d := T ≠ [] ∧ ∀ x ∈ T, ∃ L : List V, L.Nodup ∧ d ≤ L.length ∧ ∀ y ∈ L, y ∈ T ∧ E x y` guarantees `d` *distinct* out-neighbors inside `T` even if `T` contains duplicates, and works for arbitrary (even infinite) ambient `V : Type u` and undecidable `E : V → V → Prop`.
  - `Walk E x L y` stores the exact sequence of vertices visited before `y` (`L.length` arcs); `(L ++ [y]).Nodup` enforces `L.length + 1` pairwise distinct vertices.
  - `finitePath` uses **zero** custom predicates in its signature (`Fin n → Fin n → Bool`, `List.finRange n`). `GraphStatement.statement` additionally separates `loopless`, `noOpposites`, and recursive `rowSum`, and `GraphStatement.concrete` applies it (`by decide`) to a concrete `7`-vertex oriented graph (`d = 2`) with missing edge `(5, 6)`, minimum indegree `0`, and `3` strong components (`{5}`, `{6}`, `{0..4}`), proving non-vacuity beyond tournaments.
  - `Sharpness.lean`: `cyclicArc d x y := (x < y ∧ y ≤ x + d) ∨ (y < x ∧ y + (2*d+1) ≤ x + d)` is genuinely a tournament on ALL of `Nat` (`cyclicOriented`, `cyclicTournament` need no `x < 2d+1` bound!) and restricts to the `d`-regular cyclic tournament on `{0, ..., 2d}` where any path has `≤ 2d+1` vertices (`≤ 2d` arcs).
- **Four Concrete `SOP-23` Audit Findings (Hygiene / Scope — ZERO Proof Bugs):**
  1. **`THOM-F1` [CRITICAL LEGAL/QUARANTINE]: Missing `LICENSE` (`license: null`).** Both `jbrukh/thomasse-path-conjecture` and sibling `jbrukh/dense-case-snc` lack a `LICENSE` file (all-rights-reserved by default). Blocks `SiliGoedel-Qwen4` training ingestion and prevents PR `#1` (`ThomasseMathlib`) from being legally upstreamed to Apache-2.0 Mathlib.
  2. **`THOM-F2` [ARCHITECTURAL TCB BLOAT — `CycleCuts.lean:2`]: Dead legacy `Thomasse/Reassembly/` (`1,086` LOC, `5` modules) pulled into the build & kernel replay.** Import-graph analysis shows `Thomasse/AllDegrees/CycleCuts.lean:2` imports `Thomasse.Reassembly.Layout` *solely* for the cyclic-indexing helpers `cyc`/`seg` (`~100` lines at `Layout.lean:83–200`), dragging in `RowOrder.lean` (`132`L), `Grid.lean` (`204`L), `Offsets.lean` (`94`L), `Sample.lean` (`150`L), and the unused grid-rewiring lemmas of `Layout.lean` (`506`L; header cites an earlier *"Lemma 9.2"*). Extracting `cyc`/`seg` into a standalone ~90-line module would trim `~1,000` LOC (`5` modules) from the build, `ReplayAllDegrees`, and `nanoda` export.
  3. **`THOM-F3` [MINOR BOUNDARY TIGHTENING]: Unnecessary `0 < d` hypothesis.** `sharpness (d : Nat)` already holds for `d = 0` (`1`-vertex graph, `0`-arc path), whereas `thomasse`, `thomasseExact`, `finitePath`, and `GraphStatement.statement` require `0 < d` even though `d = 0` holds trivially on any nonempty graph (`[v]`, length `0 = 2*0`).
  4. **`THOM-F4` [MINOR MANUSCRIPT WORDING — `main.tex:279-280`]:** Section 3 states *"Apply it to the newly closed cycle and a spare cycle of order $a$ to get $(d+2)+a \le 2d$."* At that step (minimizing total cycles among systems attaining threshold $a$), every spare cycle has order $\ge a$ (and at least one equals $a$ by maximality of $a$, though not explicitly recalled there); `Extremal.lean:206-207` cleanly uses only `a ≤ C.length` for any spare cycle `C`.

### 2.3 Mathematical Audit of `main.tex` (Sections 1–7)
Every step in `main.tex` (`744` lines) was hand-checked against the Lean modules:
- **§2 (Lemma 1, `Endpoints.lean`):** `R` = maximal qualifying set (`mobileQualifies`, `release`, `0` axioms), `Q` = invariant nonblank image (`imageInvariant`), `n = 2r - ℓ - i + z`, double-counting lower bound Eq. (1) (`extraHeadBound` via `sparseRow` internal-arc bound $\le \binom{i}{2}$), and shift-overlap identity Eq. (2) `2|X| = |X ∪ (X-1)| + |X ∩ (X-1)|` with overlaps forced into `Z = V \ (R ∪ Q)`.
- **§3 (`Extremal.lean`, `LargeSystem.lean`, `Support.lean`):** Sink SCC reduction (`sink`), existence of a system of order `> 2d` (`largePacking`), critical threshold `a` with `3 ≤ a ≤ d - 2` (immediately proving `throughFour`, `d ≤ 4`), and reserved minimum-count order-`a` cycle union `F` + maximal legal outside system `W` (`m ≤ 2d < m + |F|`).
- **§4 (`Prefix.lean`, `Return.lean`):** Protected prefix of length `max(0, k-1)` where `k = m + a - 2d ≤ a`; Eq. (3) forces `k ≥ 2` (`⇒ |F| = a`, single reserved cycle), `b = |P| - k ≥ 1`, and at least `z' + 1` overlaps in `Z` (`z' = z - (k - 1)`), forcing a return arc from `h` to position `q < k` closing cycle `J` of order `f` (`b + 2 ≤ f ≤ a`), with `u = |U| = 2d - a - b ≤ 2d - a - 1` and `u + a + f > 2d`.
- **§5 (`Starts.lean`, `CommonRoot.lean`):** Reachable set `T` from `F` in `G - W`, entry heads `A = N^+(T) ∩ W ⊆ U` (`2|A| ≥ u + 1` by strong induction on `d - |A| < d`), exit heads `Y = N^+(h) ∩ U` (`|Y| ≥ d - f + 2 ≥ d - a + 2`), and `S = σ^{-1}(Y)` (`|N^+(v) ∩ U| ≥ d - b`). Claim 5.1 (`commonHeads`): any vertex attainable on `U` from both `A` and `Y` has all `≥ d` outneighbors inside `U`.
- **§6 (Lemma 2, `Pinned.lean`, `TwoRoot.lean`):** For `n ≤ 2d - a - 1`, excludes (a) `A ∩ Y ≠ ∅` (already yielding `a ≥ 6` ⇒ `throughSeven`, `d ≤ 7`!), and (b) two-path pinned/free configurations `(i)` (`|K| > a`) and `(ii)` (marked internal arc `(x, γ)` with `γ ∈ Y`, `x → β`). Tightest endgame (`i = 0, ℓ = 2`): `2p_w ≥ a + z + 3` kills short paths (`≤ a + z + 2`) and forces exact equality on long paths (`≤ a + z + 3`), forcing all `z` vertices of `Z` to be nonroot overlaps ⇒ both roots `α, β ∈ R`, contradicting `|H| > a` on a witness exposing a root (`|H| = 1`).
- **§7 (`CycleCuts.lean`, `Surplus.lean`, `Intervals.lean`, `Laps.lean`, `CycleBalance.lean`, `Main.lean`):** `D = |A| + a - d ≥ 2`, `|A| - |S| ≤ D - 2`, nested maximal intervals `B_v = [α_v, v]` on `v`'s own cycle with `|B_v| ≤ a < L`, missing-arc charge `|A ∩ B_x| ≥ e_x ≥ D + c_x - 1`. Paper uses greedy `N`-lap disjoint selection giving `(N+1)t ≥ N(s + D - 1)` (`N = t + 1` ⇒ `t - s ≥ D - 1`); Lean (`Laps.lean:markLapBound`) proves the identical per-cycle inequality via periodic cumulative count `B(i+s) = B(i) + t`, yielding `|A| - |S| ≥ D - 1`, contradicting `≤ D - 2`.

---

## 3. Independent `0`-Shared-Code Exact Python Oracle (`Law 2` / `Law 3`)

- **Script:** `$HOME/Projects/expedition/scratch/portal_thomasse/oracle_verify.py` (`sha256: f0f401932f66ed4493d57794bffefddca47a776c6ec5fb309718f5fac1db7e84`, `0` shared repo code, `0` bare `assert`s, stdlib only).
- **Strict Execution Matrix:**
  - `python3 -I -B oracle_verify.py`: **`ORACLE_PASS` (`RC=0`)**
  - `python3 -I -O -B oracle_verify.py`: **`MODE_-I_-O_-B_PASS` (`RC=0`)**
  - `python3 -I -B -W error oracle_verify.py`: **`MODE_-I_-B_-W_error_PASS` (`RC=0`)**

| Oracle Test | Scope & Exact Method | Verified Result |
|---|---|---|
| **Test 1 — Exhaustive `n = 3, 4, 5`** | All `3^3 + 3^6 + 3^10 = 59,805` labeled oriented graphs; exact bitmask DP longest directed path | **`0` counterexamples.** `n=3`: `2` graphs with `d≥1` (both tight `lp=2`). `n=4`: `122` with `d≥1`, `0` with `d≥2`, `0` tight. `n=5`: `16,168` with `d≥1`, **`24` with `d=2`** (exact regular tournament count), **all `24/24` tight** (`lp=4`). |
| **Test 2 — Cyclic Sharpness `C_{2d+1}^d`** | Independent construction for `d = 0..12`; exact DP `lp = 2d` for `d = 0..6`; `Sharpness.lean` `cyclicArc` checked on `{0..3d+3}` | **100% PASS.** `min_out = min_in = d`, exact `lp = 2d`, and `cyclicArc` is a valid tournament on all of `{0..3d+3}` restricting to `C_{2d+1}^d`. |
| **Test 3 — `GraphStatement.asymmetric`** | Independent `7`-vertex non-tournament (`5`-cycle tournament + `2` zero-indegree sources `{5,6} → {0,1}`) | **100% PASS.** `min_out = 2`, `min_indeg = 0`, missing `(5,6)`, exact longest path length = **`5 ≥ 4 = 2d`**. |
| **Test 4 — Adversarial Stress Suite** | `300` oriented graphs (`d = 2..6`): sink+sources (`min_indeg=0`), greedy sparsified minimal-outdegree, `C_3`/`C_5` blowups | **`300/300` PASS** (`min_margin_over_2d = +1` on `n ≤ 13` exact DP subset). |
| **Test 5a — Lemma 1 (`Endpoints`)** | `500` random `(G, R, Q, X)` trials checking `n = 2r - ℓ - i + z`, Eq. (1) (`i=0` & `i>0`), Eq. (2) shift-overlap | **`500/500` PASS.** |
| **Test 5b — Lemma 2 (`TwoRoot` Bounds)** | Exhaustive `161,630` integer tuples `(d, a, n, z, ℓ)` (`d = 5..24`) checking all 4 regimes | **`161,630/161,630` PASS.** Exact **`5,460` sharp ties** occur **exclusively** at `(i=0, ℓ=2, n=2d-a-1)`, confirming why both roots must enter `R`. |
| **Test 5c — §7 Cyclic Interval-Lap** | `50` feasible random cyclic `(L, S, A, B_v)` charge instances verified against BOTH `t ≥ s+D-1` AND paper's greedy `N=t+1` lap selection | **`50/50` PASS**, with **`34/50` exact tight ties (`t = s + D - 1`)** proving the per-cycle inequality is sharp. |
| **Test 5d — Threshold Milestones (`d ≤ 50`)** | Exhaustive feasibility scan of `(d, a, b, u, |A|, |Y|)` for `d = 1..50` | `d ≤ 4`: `0` feasible (`throughFour`). One-root (`A ∩ Y = ∅`): `427,064` feasible tuples, ALL `a ≥ 6, d ≥ 8` (`throughSeven`), with **exact minimal boundary witness `(d=8, a=6, b=1, u=9, |A|=5, |Y|=4, D=3)`**! Full bound (`|A|-|S| ≥ D-1`): **`0` feasible tuples globally**. |
| **Test 6 — Sibling `dense-case-snc`** | Exhaustive `n=4, δ=1` (`122` graphs) + `450` adversarial `n = 2δ + 2` oriented graphs (`δ = 2, 3, 4`) | **`572/572` PASS** (every graph contains a Seymour vertex `|N_2(v)| ≥ |N_1(v)|`). |

---

## 4. `SOP-10` Author-Graph Expansion (`jbrukh`, `72` Public Repos) & Outbound `LINK_DAG` (`SOP-9`/`SOP-18`)

### 4.1 `jbrukh` (Jake Brukhman, CoinFund — `72` Public Owner Repos, `112` Followers)
Full `gh api users/jbrukh/repos?type=owner` scan (`isPrivate == false`, `0` private repos accessed):

| Repository | Pushed | Lang | Stars | License (SPDX) | Quarantine | Relevance / Highlights |
|---|---|---|---:|---|---|---|
| **`jbrukh/thomasse-path-conjecture`** | `2026-12-06` | Lean | `2` | **`null`** | `STRICT_ZERO_COPY` | **Target Portal 536.** Elementary proof + standalone Lean `4.19.0` (`6,728` LOC, `0` Mathlib, `1,464` replayed decls). |
| **`jbrukh/dense-case-snc`** | `2026-12-05` | Lean | `0` | **`null`** | `STRICT_ZERO_COPY` | **HIGH-SIGNAL SIBLING.** Proof that Seymour's Second Neighborhood Conjecture holds for `n ≤ 2δ + 2` (`462` LOC Lean `4.19.0` + Mathlib, `0` `sorry`/`admit`/`axiom`/`native_decide`, fixed-target capacity counting). |
| `jbrukh/go-banzhaf` | `2026-06-08` | Go | `9` | **`null`** | `STRICT_ZERO_COPY` | Banzhaf voting power index calculation (combinatorial game theory). |
| `jbrukh/skills` | `2026-03-10` | HTML | `12` | **`null`** | `STRICT_ZERO_COPY` | Agent skills for Claude Code. |
| `jbrukh/bayesian` | `2025-12-07` | Go | `815` | `NOASSERTION` | `QUARANTINED` | Flagship Naive Bayesian classifier in Go. |
| `jbrukh/gpt-jargon` | `2023-08-03` | Python | `238` | `MIT` | `PERMISSIVE_OK` | Natural-language pseudolanguage executed by LLMs (`jargon-vscode-support`, `langpal` also `MIT`). |
| *PR `#1` contributor:* `gopikannappan` | `2026-12-06` | Lean | — | — | — | `30` public repos (mostly forks: `cryptography-specs`, `Plonky3-lean`, `pequalnp-proofs`, `twist-vs-spice-char2`). |

### 4.2 Outbound `LINK_DAG` (`SOP-9` / `SOP-18`)
Machine artifact: `$HOME/Projects/expedition/scratch/portal_thomasse/LINK_DAG.json` (`15` nodes, `14` edges, cycle-free):
- **Permissive (`Apache-2.0`) Outbound Tooling & Formal Prior Art:**
  - `ammkrn/nanoda_lib` (`284★`, **`Apache-2.0`**, pushed `2026-12-05`, pinned `7aa17cf6`): independent Rust Lean 4 kernel typechecker.
  - `leanprover/lean4export` (`54★`, **`Apache-2.0`**, pushed `2026-11-30`, pinned `bae5a4a9`): plain-text Lean 4 declaration exporter.
  - `graph-theory-AI/graph-theory-rocq` (`4★`, **`Apache-2.0`**, pushed `2026-11-19`, pinned `f76aabde`): LLM4Rocq directed-path `k = 4, 5, 6, 7` Rocq proofs.
- **Primary Literature Cited:** Thomassé Oberwolfach 2005 Problem 1 (`sfu.ca/~mohar`), Bondy & Murty (2008, Problem 70), Jackson (1981, $\delta^+, \delta^- \ge d$), Bai & Manoussakis (`arXiv:1805.02999`, even $g \ge 4$ counterexamples), Cheng & Keevash (`10.1137/24M1648375`, $3d/2$ + all $g \ge 4$ counterexamples), Lelarge (ENS Oct 2026 Slide 28, $d \le 7$), Ren, Xue & Yang (`arXiv:2611.29486`, Nov 2026 asymptotic $2d - O(d\log\log d/\log d)$).

---

## 5. Stage A -> Stage B Operator Stripping, Turn-0 Interposition & Cross-Org Transfers (`Law 5`, `SOP-16`, `SOP-19`, `SOP-22`)

### 5.1 Raw Stripped Mathematical Operators
Stripping graph-theory domain prose reveals **four reusable exact combinatorial operators**:
1. **Local Endpoint-Reassignment Invariance (`EndFamily`):** On a fixed finite support covered by path(s) + disjoint cycles, maximal mobile endpoint closure `R` preserves the nonblank successor image `Q` identically across all local witnesses (`0` axioms), decomposing `V = R ∪ Q ∪ Z` (`n = 2r - ℓ - i + z`) and forcing consecutive non-`Q` targets (`X ∩ (X-1)`) into `Z`.
2. **Asymmetric Internal-Arc Cap Double Counting:** On any asymmetric relation (`E x y → ¬ E y x`), internal arcs on `I = R ∩ Q` are bounded by $\binom{|I|}{2}$, sharpening the extra-head average by `+1` whenever `I ≠ ∅` (`2∑_{w∈I} p_w ≥ i(2d - n + z + ℓ + 1)`). *(Same asymmetric cap operator drives `jbrukh/dense-case-snc`'s `internal_arcs_le_choose`!)*
3. **Sharp Boundary Root-Forcing (`i = 0, ℓ = 2`):** Tight integer inequalities (`a + z + 3 ≤ 2p_w ≤ a + z + 3`) force every element of `Z` to be consumed as a nonroot overlap, forcing both path roots into `R` and contradicting minimum path length (`|H| = 1 ≤ a`).
4. **Periodic Multi-Lap Disjoint-Interval / Cumulative Potential Inequality (`markLapBound`):** On a periodic `L`-cycle with `s > 0` marked positions and nested arcs satisfying `|A ∩ B_x| ≥ D + c_x - 1`, wrapping `N = t + 1` laps turns local overlap charging into the global excess bound `t - s ≥ D - 1`.

### 5.2 Turn-0 `SOP-19` Interposition Matrix (`interposition_turn0.json`, `sha256: 83bb53dc6fa42dd53c1e77cf572892eb6e4c1628f59876946a4505fbda05a2d9`)
Ran `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "jbrukh/thomasse-path-conjecture" --text "<stripped summary>" --json` (`3/7` automated hits; **mandatory Law 5 lexical-false-positive triage applied across all `7/7` pillars**):

| Pillar | Auto Hit / Score | Law 5 Ruling | Exact Operator Transfer or `NO_FORCED_BRIDGE` Justification |
|---|---:|---|---|
| **Pure Math & Formal Proofs (`Foundation-0/math0`, `ground0`)** | `HIT` (`3`) | **TRUE STRUCTURAL MATCH** | Pure-stdlib Lean 4 proof architecture (zero Mathlib) mirrors `Foundation-0/ground0` Pure-`Init` Lean `4.36.0` discipline; clean-room formalization of `EndFamily` + `markLapBound` + Thomassé's theorem (with `d=0` included) fits `ground0/06-combinatorics-*` & `math0` catalog (strictly `0` copied lines due to `license: null`). |
| **Verification & Swarm (`Foundation-0/aletheia`, `SiliGoedel-Qwen4`)** | `0` (auto) | **TRUE STRUCTURAL MATCH (MANUAL AUDIT)** | (1) Outbound **`Apache-2.0`** `lean4export` + Rust `nanoda_lib` enables **dual-kernel** independent verification of `ground0` Pure-`Init` proofs! (2) `GraphStatement.lean` pattern (zero-custom-predicate `Fin n → Bool` statement + concrete `by decide` non-vacuous witness) directly strengthens `aletheia` `CS-09` anti-vacuity gates. (3) **License firewall:** `license: null` **BLOCKS** `SiliGoedel-Qwen4` training ingestion, but clean-room theorem statements (`throughFour`, `throughSeven`, full Thomassé, `dense-case-snc`) are valid zero-leakage held-out eval benchmarks! |
| **Architecture & Silicon (`HoloSphere`, `SiliKernels`, `HoloEmit`)** | `HIT` (`2`) | **`NO_FORCED_BRIDGE` (LEXICAL FP)** | Automated hit fired strictly on words `"kernel"` (Lean typechecker kernel) and `"loops"` (graph self-loops). Zero operator match to GPU kernels or recurrent neural loops. |
| **Optimization & Quantization (`SiliQuant`, `Weft`, `PC-WSC`)** | `HIT` (`1`) | **`NO_FORCED_BRIDGE` (LEXICAL FP)** | Automated hit fired strictly on `"packing"` (vertex-disjoint path+cycle packing). Zero algebraic isomorphism with lattice sphere packing or weight-space Dual-Gram nullspace projection. |
| **Biological & Connectome (`Track S102` MaleCNS)** | `0` | **`NO_FORCED_BRIDGE`** | No structural bridge to signed biological connectome dynamics. |
| **Historical & Foundational (`Foundation-0/bayt-al-hikma`, `SOP-16`)** | `0` | **`NO_FORCED_BRIDGE`** | No historical Arabic/Islamic scientific manuscript treats oriented-graph minimum-outdegree path bounds; do not fabricate a heritage bridge (`SOP-16`). |
| **Physical & Manufacturing (`OptiFab`, `Caelis`, `Continuum`)** | `0` | **`NO_FORCED_BRIDGE`** | Discrete asymmetric directed-graph combinatorics has no forced operator isomorphism with continuous manifold dynamics (`Caelis`/`Continuum`) or `OptiFab`. |

### 5.3 Top Cross-Org Unlocks & Braiding Queue (`U-1..U-5`, Ranked by `EV/cost`)
1. **`U-1` (`EV/cost = 30/1`, `$0.00` CPU) — Dual-Kernel `nanoda_lib` Verification Prototype for `Foundation-0/ground0` & `aletheia`:** Evaluate `Apache-2.0` `leanprover/lean4export` + `ammkrn/nanoda_lib` compatibility with our Lean `4.36.0` Pure-`Init` packages so flagship `ground0` theorems gain a second independent Rust typechecker in addition to `leanchecker --fresh`.
2. **`U-2` (`EV/cost = 25/1`, `$0.00` CPU) — `aletheia` Anti-Vacuity Concrete Witness Rule (`CS-09` Upgrade):** Adopt the `GraphStatement.lean` triple-gate across `ground0`/`math0` Lean audits: (a) zero-custom-predicate core statement in `Init`/`Nat`/`Fin`/`Bool`, (b) explicit non-vacuous concrete instantiation proved `by decide` on an asymmetric/non-degenerate instance, and (c) explicit sharpness/obstruction counterexample theorem.
3. **`U-3` (`EV/cost = 20/1`, `$0.00` CPU) — Clean-Room Held-Out Eval Ladder for `SiliGoedel-Qwen4` (`EXP-SGQ4-V1`):** Add clean-room problem statements (NEVER upstream proofs!) for `throughFour` (`d ≤ 4`), `throughSeven` (`d ≤ 7`), `sharpness` (`C_{2d+1}^d`), and `dense-case-snc` (`n = 2δ + 2`) as a tiered zero-leakage combinatorial-Lean benchmark (`Apache-2.0` `graph-theory-AI/graph-theory-rocq` logged separately as Rocq prior art).
4. **`U-4` (`EV/cost = 15/1`, `$0.00` CPU) — Clean-Room Pure-`Init` Lean `4.36.0` Operator Modules in `Foundation-0/ground0`:** Independently formalize from scratch (zero copied lines!) the two reusable mathematical lemmas — `EndFamily` image-invariance (`0` axioms) + `markLapBound` periodic interval-lap inequality — plus Thomassé's theorem (including `d = 0`) and `C_{2d+1}^d` sharpness under `Apache-2.0`.
5. **`U-5` (`EV/cost = 12/1`, `$0.00` CPU) — `SOP-10` Follow-Up Queue on `jbrukh/dense-case-snc` + PI-Gated Upstream Issue (`SOP-23`):** Queue `jbrukh/dense-case-snc` (`n = 2δ + 2` Seymour SNC, `462` LOC Lean `4.19.0`, `license: null`) for full guarded verification; log polite issue-only note for `jbrukh/thomasse-path-conjecture` in `cartography/UPSTREAM_PR_QUEUE.md` (requesting explicit OSI `LICENSE` so PR `#1`/Mathlib can proceed, noting `Reassembly/` `1,086` LOC TCB extraction, `d = 0` boundary, and `main.tex:279-280` wording) — strictly held pending PI sign-off (`0` external PRs/issues opened).
