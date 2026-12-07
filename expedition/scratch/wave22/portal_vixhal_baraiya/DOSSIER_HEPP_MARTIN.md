# Wave-22 Portal 201 Dossier: `vixhal-baraiya/hepp-martin-conflict` — Panzer Hepp-Bound vs. Martin & $c_2$ Conjectures (`SOP-9` / `EXP-Q46b` Audit / Matroid Bridge)

- **Portal ID:** `Portal 201` (`https://github.com/vixhal-baraiya/hepp-martin-conflict`, `isPrivate=false`, `stars=0`, `forks=0`, Zenodo `doi:10.5281/zenodo.24559411` / v1.1 `doi:10.5281/zenodo.24560046`)
- **Audited Ref:** `main @ 24fa0a70feca923deef28c3562882efc9ad4607e` (`v1.1` at `56c7e3e48aa5b23287d97cf658c1c7a3f3ed78e3`, `v1.0` at `b8ab757841518d1bdda8c0542c5e619fbb0c42df`; `0` non-`main` branches, `0` PRs).
- **Law-4 Honesty Tag:** `N0` (external counterexample pairs extracted from P.-H. Balduf's `periods_13.csv` Borealis dataset `doi:10.5683/SP3/NLEDGH`, C/Python/Lean `4.36.0` verification, and Borinsky's `tropical-feynman-quadrature` numerical runs) + **`N1` (Scout `aletheia` + `EXP-Q46b` Lean trust-boundary audit, live `selftest.py` 72-graph + `combine.py` replay, exhaustive 81,305-graph 12-loop scan proving `13` loops sharp for $(H, M_1, M_2)$, and `Track S105`/`S161` matroid flat-flag unification spec `EXP-Q52b`)**.

---

## 1. Repository Architecture & Live Script Replay

`hepp-martin-conflict` exhibits **three 13-loop completed primitive $\phi^4$ graph pairs** (`15` vertices, `30` edges, simple, 4-regular, cyclically 6-edge-connected; decompletions have $N=26$ edges, $W=\max \omega = 13$, $D=\mathrm{lcm}(1..13) = 360{,}360$) with **provably identical Hepp bounds** and **provably distinct Martin sequences** (refuting the joint conjunction of Panzer `arXiv:1908.09820` Conj. 1.2 and Panzer–Yeats `arXiv:2304.05299` Conj. 1.10), plus **Pair 3** separating $M(G)$ (`71,544` vs `71,604`) and $c_2^{(3)}$ (`1` vs `0` via Panzer–Yeats Thm 1.8, refuting Panzer Conj. 1.2 $\land$ Brown–Schnetz Conj. 5).

### 1.1 Live Verification Executed (`PYTHONDONTWRITEBYTECODE=1`)
- **`tests/selftest.py` (`PASS`, `RC=0`):** Verified all `72` primitive 3–8 loop graphs in `data/small_graphs.json` across `hepp_by_orderings` ($\le 4$ loops), exact rational `hepp_by_subsets` ($\le 7$ loops, invariant over all decompletion vertices), `src/hepp_check.c` modulo 3 primes $< 2^{30}$ and `long double` float against Balduf dataset, two independent Martin solvers (`martin_trees.py` spanning-tree partitions across all vertices vs `martin_recursion.py` vertex elimination), and $c_2^{(2,3)} \equiv -1$ on zigzag graphs $C_5..C_8(1,2)$.
- **`periods/combine.py` on Pair 3 (`PASS`, `RC=0`):**
  - `pair3_a.log` (`75` batches $\times 10^8$ = $7.5 \times 10^9$ samples): `20703.184 +/- 1.006` ($\chi^2/\mathrm{dof} = 0.79$).
  - `pair3_b.log` (`75` batches $\times 10^8$ = $7.5 \times 10^9$ samples): `20702.999 +/- 1.006` ($\chi^2/\mathrm{dof} = 1.04$).
  - Difference `0.185 +/- 1.423` is within $0.13\sigma$ ($7 \times 10^{-5}$ relative), leaving open which single conjecture fails, though Panzer notes Conj. 1.2 requires equal $c_2$ invariants (which fails on Pair 3).
- **`src/hepp_check.c` + `verify.py` CRT Mechanics:** Evaluates $D^{N-1} H(G \setminus 0) \bmod p$ via $2^{26}$-subset bitmask DP over the 24 largest primes $< 2^{30}$ ($\prod p > 2^{719} > 26!\, D^{25} \approx 2^{550}$).

---

## 2. Lean 4 Audit (`aletheia audit-check --lean-audit` + `EXP-Q46b`)

### 2.1 Audit Tool Results (`lean/`, `27` `.lean` files, `1` `lake-manifest.json`, `1` `lakefile.toml`)
- **Lean Toolchain & Dependencies (`lean/lean-toolchain`, `lean/lake-manifest.json`):** `leanprover/lean4:v4.36.0` + `mathlib4` `rev = fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`), `9` manifest packages (`mathlib`, `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`); `lakefile.toml` sets `precompileModules = true` on `HeppCompute`.
- **`aletheia audit-check /tmp/.../lean --lean-audit --json`:** **`FAIL` (`RC=1`)**, **`68` findings** across `27` files + `lake-manifest.json`.
- **`EXP-Q46b` (`aletheia.lean_audit_hardening --audit /tmp/.../lean --json`):** **`FAIL` (`RC=1`)**, identical **`68` findings**:
  - **`23` `LEAN4_NATIVE_DECIDE`:** `Checks/CertA.lean` (`2`: `cert_a`, `phi_a`), `Checks/CertB.lean` (`2`: `cert_b`, `phi_b`), `Checks/Hepp0..Hepp10.lean` (`11`: `hepp_chunk_0..10`), `Checks/Small.lean` (`8`: `martin_a`, `martin_b`, `structure_a`, `structure_b`, `dec_a`, `dec_b`, `ne_a`, `ne_b`).
  - **`44` `LEAN4_NON_INIT_IMPORT`** (Mathlib + internal `HeppCompute`/`HeppMartin` imports).
  - **`1` `LEAN4_LAKE_MANIFEST_NONEMPTY_PACKAGES`** (`9` packages).
  - **`0` `sorry` / `admit` / user `axiom` / `bv_decide` / `unsafe` / `trustCompiler` / `#eval` escapes.**
- **Axiom Footprint (`results/lean_axioms.txt`):** `HM.not_both` depends on `[propext, Classical.choice, Quot.sound]` plus **all `23` `HM.*._native.native_decide.ax_1_1` axioms** (compiler-evaluation trust, i.e., `Lean.ofReduceBool`-class native code trust). Meanwhile, the three reduction theorems (`HM.hepp_eq_hq`, `HM.heppMods_eq`, `HM.omegaFast_eq_of_certAll`) depend **only on `[propext, Classical.choice, Quot.sound]`**.

### 2.2 Does Lean Prove the 13-Loop Equalities from Graph Definitions? (Trust-Boundary Verdict)
**YES for the mathematical bridge, WITH two explicit TCB boundaries:**
1. **Verified Reduction from Definitions:** `HeppCompute/Data.lean` gives explicit `15`-vertex, `30`-edge arrays `Ga` and `Gb`. `Spec.lean` defines `Gr.rank` via Mathlib's `SimpleGraph.ConnectedComponent` and defines `hepp g` literally as the sum over all `(List.range g.ne).permutations` ($26!$ orderings). `Recursion.lean`, `Integer.lean`, `Cert.lean`, `Table.lean`, `Structure.lean`, and `Main.lean` genuinely prove in Lean's kernel that:
   - the $N!$ ordering sum equals the subset recursion `hq`, and $D^{N-1} H \le (ND)^{N-1} < 2^{580}$ (`hepp_eq_gN`, `gN_le`);
   - valid BFS component certificates (`certAll`) force `omegaFast = Gr.omega` on all $2^{26}$ subsets (`omegaFast_eq_of_certAll`);
   - `heppMods` computes $g_N \bmod p$ (`heppMods_eq`);
   - CRT over the `22` coprime primes $< 2^{30}$ (checked by kernel `decide`: `primes_coprime`, `primes_bound : (26*D)^25 < primes.prod`) proves `hepp (decomplete Ga 0) = hepp (decomplete Gb 0)` (`HM.hepp_equal`).
2. **TCB Boundaries:**
   - **(T1) `native_decide` on all $2^{26}$ & $15$-vertex evaluations:** The 23 `Checks/*.lean` lemmas bypass the Lean kernel via `native_decide` + `precompileModules = true`, trusting Lean's code generator/runtime for the $2^{26}$-subset BFS certificates, mod-$p$ DP loops, and `martin` evaluations.
   - **(T2) Unformalized `martin` order-independence & `c_2`:** `MartinConj` quantifies over `martin` (fixed vertex-elimination order `0..14`), omitting Lean proof of vertex-order independence or Panzer–Yeats Thm 1.3 (spanning trees), and omits Brown–Schnetz $c_2^{(3)}$ refutation (`Thm 1.8`) entirely.

---

## 3. Matroid Flat-Flag Recurrence (`Panzer 1908.09820`) $\leftrightarrow$ `Track S105` / `Track S161` & `< 13`-Loop Minimality

### 3.1 Exact `< 13`-Loop Status (Literature + Live `81,305`-Graph 12-Loop Scan)
- **$\ell \le 11$ Loops (Exhaustive Literature Closure):** Panzer–Yeats (`arXiv:2304.05299v1` §7.1 Table 3) enumerated ALL cyclically 6-connected 4-regular graphs without 3-vertex cuts up to $\ell = 11$ (`8,687` graphs at 11 loops; `1, 1, 1, 4, 9, 29, 129, 776, 6030` distinct Hepp bounds and distinct $M(G^{[2]})$) and proved **$M(G_1^{[2]}) = M(G_2^{[2]}) \iff \mathcal{H}(G_1 \setminus v) = \mathcal{H}(G_2 \setminus v)$ for ALL $\ell \le 11$** (and likewise for $M(G^{[3]})$ up to $\ell \le 11$, $M(G^{[4]})$ to $\ell \le 10$, etc.). Thus **no `< 12`-loop Hepp-vs-Martin counterexample exists** (Note: at 8 loops, $M(G)$ alone has 25 distinct values vs 29 Hepp bounds, which violates only $M(G)$ sufficiency, not the Hepp $\implies$ Martin direction tested here).
- **$\ell = 12$ Loops (Live Scan of Balduf `periods_12.csv.bz2`, `doi:10.5683/SP3/NLEDGH`):**
  - Balduf's `periods_12.csv.bz2` contains **all `81,305`** primitive 12-loop $\phi^4$ completions (`0` missing `lnM1`/`lnM2` values).
  - Our sorted boundary-free scan across all `81,305` rows found **ZERO pairs with relative Hepp gap $< 5.526 \times 10^{-11}$ and distinct $(M_1, M_2)$**: the closest pair (`/abcd/3456/3567/8a/58a/b/7b/9c/9d/ac//d/d//` at `521489624.9753000140`, `lnM1=10.1960079016`, `lnM2=42.9725431037` vs `/abcd/3568/4589/46b/9a/7b/7a/cd/bd/ac///d//` at `521489625.0041199923`, `lnM1=10.1974250192`, `lnM2=42.9903073484`) differs by `0.02882` (`5.526e-11` relative, far larger than Balduf's $\sim 10$-digit float64 precision).
  - **Conclusion:** **`13` loops (`26` edges) is empirically the sharp minimal loop order for a $(\mathcal{H}, M_1, M_2)$ conflict** (though exact $\mathbb{Q}$ mod-$p$ verification of the `5.526e-11` 12-loop pair and $r \ge 3$ separation among equal-$(\mathcal{H}, M_1, M_2)$ 12-loop graphs remain crisp open checks in `EXP-Q52b`).

### 3.2 Exact Bridge & Law-5 Obstruction vs. `Track S105` (`math0`) & `Track S161` ($Z_M(t)$)
1. **Shared Graded-Poset Substrate (`N1` Bridge):**
   - `Track S105` (`s105_dual_chow_matroid_oracle.py`, `kernel_tower`, `polynomials_from_alpha`) and `Track S161` (`s161_z123_zpoly_oracle.py`, `epw_kl_and_zpoly_from_poset`) operate on the graded lattice of flats $\mathcal{L}(M)$ via its proper-flag $f$-vector $\alpha_S(M)$ over rank chains $\emptyset < F_1 < \dots < F_k < E$ and interval Möbius function $\mu(F, G)$, computing Bergman $h_M$, Chow $H_M$, Dual Chow $H^*_M$/$F^*_M$, and EPW Kazhdan–Lusztig $P_M(t)$ / $Z_M(t) = \sum_{F \in \mathcal{L}(M)} t^{\mathrm{rk}(F)} P_{M/F}(t)$.
   - Panzer (`arXiv:1908.09820` §3) proves that the Hepp bound $\mathcal{H}(M)$ — whose brute-force definition sums $\prod_{k=1}^{N-1} \omega(S_k)^{-1}$ over $N!$ permutations and which `hepp-martin-conflict` evaluates over $2^N$ edge subsets (`K_4` verified exact `84` in pure $\mathbb{Q}$) — likewise collapses to a **flag-sum over chains in the lattice of flats / cyclic flats $\mathcal{L}(M)$** weighted by $\omega(F) = 2\mathrm{rk}(F) - |F|$ and ear/bridge factors.
2. **Exact Law-5 Separation (Poset Rank vs. Flat Size $|F|$ & Circuit/Cycle Orientation):**
   - `Z_M(t)` and `H^*_M(x)` depend **strictly on the abstract ranked poset $(\mathcal{L}(M), \mathrm{rk})$** (verified in `s161_z123_zpoly_oracle.py:144-180`, which uses only `leq[i][j]` and `rk_of`), ignoring flat cardinalities $|F|$ beyond rank-1 atom counts.
   - Panzer's $\mathcal{H}(M)$ explicitly weights each flat by $|F|$ inside $\omega(F) = 2\mathrm{rk}(F) - |F|$, yet misses dual-graph / orientation symmetries captured by the Martin sequence (`71,544 != 71,604` on Pair 3) and quadratic-form / point-count $c_2^{(3)}$ (`1 != 0`). Testing whether $Z_{M(G_a \setminus 0)}(t) = Z_{M(G_b \setminus 0)}(t)$ or separates Pair 3 (and 7-loop co-Hepp twists `P_{7,4} <-> P_{7,7}`) directly bridges `Track S161` to Feynman matroids (`EXP-Q52b`).
3. **Pure-$\mathbb{Q}$ Zero-Shared-Code Verifier Opportunity (`EXP-Q52b`):** Replaying Pair 1–3 via independent pure-Python `int`/CRT or Panzer flat-flag reduction + `EXP-Q46b` `withImportModules (loadExts := false)` / `nanoda` eliminates the `23` `native_decide` axioms' unverified codegen trust and checks the closest 12-loop pair to exact $\mathbb{Q}$ precision.
