# Package Verified Bundle: Exact Finite-Graph Upper Bound (`1/3`) for 3-Graphs Without Three Edges on Four Vertices and Exact Recursive Optimum (`2*sqrt(3) - 3`) for Tight-5-Cycle-Free 3-Graphs

## Authoritative Inputs (Read In Full First!)
1. Primary proofs (§6, lines 73–88):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md`
2. Exact verifier reference (§6):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py` (inspect the OPUS46 / H04 / H06 verification section!)
3. Mandatory external writing skill (READ BEFORE WRITING `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle for `Foundation-0/math0` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hypergraph_turan_h04_h06_exact_bounds/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_hypergraph_bounds.py`
4. `independent_oracle.py`
5. `mutate_hypergraph_bounds.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact Arithmetic, Zero Floats!)
State EVERY hypergraph definition, forbidden configuration, denominator convention, and prior-art attribution explicitly in `MANUSCRIPT.md` (zero opaque internal tags like `OPUS46` or undefined `H04`/`H06` — name the forbidden 3-graphs explicitly, e.g., $K_4^{(3)-}$ / three edges on four vertices and $C_5^{(3)}$ / tight 5-cycle!):
1. **Part I — Exact Finite Bound $M \le \lfloor n^2(n-1)/18 \rfloor$ and Limiting Turán Density $\le 1/3$ for $K_4^{(3)-}$-Free 3-Graphs (3-Graphs Avoiding Three Edges on Four Vertices):**
   - Explicitly define $K_4^{(3)-}$ (3 edges on 4 vertices) and codegree $d_{xy} = |\{z : \{x,y,z\} \in E\}|$ for unordered pairs $\{x,y\} \in \binom{V}{2}$.
   - Prove cleanly and rigorously: for every edge $\{a,b,c\} \in E$ in a $K_4^{(3)-}$-free 3-graph on $n$ vertices, any vertex $z \notin \{a,b,c\}$ can form an edge with AT MOST ONE of the three pairs $\{a,b\}, \{b,c\}, \{c,a\}$ (otherwise two such edges together with $\{a,b,c\}$ give three edges on $\{a,b,c,z\}$!). Adding the edge $\{a,b,c\}$ itself (which contributes `1` to each of $d_{ab}, d_{bc}, d_{ca}$) yields the exact local bound:
     $$d_{ab} + d_{bc} + d_{ca} \le (n - 3) + 3 = n.$$
   - Summing over all $M = |E|$ edges yields $\sum_{\{x,y\}} d_{xy}^2 = \sum_{\{a,b,c\} \in E} (d_{ab} + d_{bc} + d_{ca}) \le n M$.
   - Meanwhile by exact Cauchy–Schwarz (expressed as a sum of squares of pairwise differences with zero floats!):
     $$\binom{n}{2} \sum_{\{x,y\}} d_{xy}^2 - \left(\sum_{\{x,y\}} d_{xy}\right)^2 = \sum_{\{x,y\} < \{u,v\}} (d_{xy} - d_{uv})^2 \ge 0.$$
     Since $\sum_{\{x,y\}} d_{xy} = 3M$, this gives $9M^2 \le \binom{n}{2} n M$, hence $M \le \left\lfloor \frac{n^2(n-1)}{18} \right\rfloor$ for every $n \ge 3$ (and strict limiting density bound $\pi(K_4^{(3)-}) \le 1/3$, strictly below the rational flag-algebra relaxation `1666666677/5000000000` by `1/1500000000` — note honestly in `MANUSCRIPT.md` that this $1/3$ bound is the classic elementary de Caen / Frankl–Füredi level bound, and stronger flag-algebra upper bounds exist in literature such as Razborov / Baber–Talbot $\approx 0.2869$!).
   - Also verify the exact finite $n$ check + explicit extremal construction / small-$n$ witnesses (`n=3,4,5,6` exact $K_4^{(3)-}$-free 3-graphs and exact verification of the quadratic inequality and Cauchy–Schwarz identity over integers) + exact verification of the flag-denominator normalization note from `ASTRA94` §6!
2. **Part II — Exact Recursive Optimum $2\sqrt{3} - 3$ for Tight-5-Cycle-Free 3-Graphs (`C_5^{(3)}`-Free) in the Iterated AAB Pattern:**
   - Explicitly define the tight 5-cycle $C_5^{(3)}$ on 5 vertices (`{1,2,3}, {2,3,4}, {3,4,5}, {4,5,1}, {5,1,2}`), and define the recursive $AAB$ construction: partition $V = A \sqcup B$ with relative weight $y = |B|/n \in (0,1)$, include all edges with 2 vertices in $A$ and 1 vertex in $B$, and recurse inside $B$ (and leave $A$ empty).
   - Prove rigorously that this recursive $AAB$ construction contains NO tight 5-cycle $C_5^{(3)}$ (any tight 5-cycle crossing between $A$ and $B$ would force every cyclic triple of vertices on the 5-cycle to have pattern `AAB`, i.e., `1` vertex in $B$ and `2` in $A$; summing the $B$-count over all 5 cyclic triples counts each vertex of the 5-cycle `3` times, giving $3|V(C_5) \cap B| = 5$, impossible since $3 \nmid 5$!).
   - Prove the exact density formula $L(y) = \frac{3(1-y)^2 y}{1 - y^3} = \frac{3y(1-y)}{1+y+y^2}$ for $y \in (0,1)$ and the exact algebraic square-completion identity in $\mathbb{Q}(\sqrt{3})[y]$ (with $r = \sqrt{3}$, $r^2 = 3$ represented purely as exact rational pairs `(p, q)` for $p + q\sqrt{3}$ with ZERO floats!):
     $$(2r - 3 - L(y))(1 + y + y^2) = 2r \left(y - \frac{r - 1}{2}\right)^2 \ge 0$$
     proving with zero calculus that $2\sqrt{3} - 3$ is the UNIQUE global maximum of $L(y)$ on $(0,1)$, attained uniquely at $y_* = \frac{\sqrt{3}-1}{2}$!
   - Construct explicit finite integer-vertex blow-up sequences (`n` vertices with exact integer recursive partition sizes approximating $y_* = (\sqrt{3}-1)/2$ via Pell/continued-fraction convergents of $\sqrt{3}$!), verify by exhaustive combinatorial check on small/medium finite instances that EVERY constructed hypergraph is 100% $C_5^{(3)}$-free, and verify exact rational lower bounds converging monotonically to $2\sqrt{3} - 3$ (`(2\sqrt{3}-3)^2` rational comparison with zero floats, e.g., $L(y) > 4641016/10000000$, and showing exact gap $< 1/10^{12}$ at exact convergent $p_k/q_k$)!
   - Note scope honestly: this proves the sharp optimum $2\sqrt{3}-3 \approx 0.4641016$ within the recursive $AAB$ construction (cf. Mubayi–Rödl 2002 / Razborov / Falgas-Ravry–Vaughan, where the conjectured Turán density is $2\sqrt{3}-3$!).

## Hardened Engineering & Verification Requirements (Pre-Bake ALL 5 Audit Rules!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - `independent_oracle.py` MUST NOT import from `verify_hypergraph_bounds.py` or share any helper implementation!
   - Primary (`verify_hypergraph_bounds.py`) verifies the algebraic identities, finite $K_4^{(3)-}$-free witnesses, recursive $C_5^{(3)}$-free blow-ups, exact $\mathbb{Q}(\sqrt{3})$ square completion, and convergent sequence.
   - Independent oracle (`independent_oracle.py`) independently builds $\mathbb{Q}(\sqrt{3})$ arithmetic, verifies $K_4^{(3)-}$-freeness and $C_5^{(3)}$-freeness via a completely independent brute-force 4-subset / 5-permutation combinatorial checker on explicit finite hypergraphs, independently computes exact recursive edge counts directly (not via the closed-form formula!) to verify convergence to $2\sqrt{3}-3$, and verifies the double-counting & Cauchy–Schwarz inequalities directly on the explicit edge sets!
2. **Paired Mutation & Crash-Control Suite (`mutate_hypergraph_bounds.py`):**
   - Run ALL source-logic mutations in **pure-math mode** (killed by LIVE mathematical checks, NOT SHA-256 or certificate comparison!).
   - Pair `>= 26` semantic source-logic mutations across BOTH `verify_hypergraph_bounds.py` and `independent_oracle.py` (real math logic mutations only — NO literal-arithmetic-only toy mutants!). `100%` kill rate, zero survivors!
   - Separate `>= 12` tampered `CERTIFICATES.json` cases refused by BOTH primary and oracle independently (with per-engine rejection reasons checked + clean round-trip acceptance control!).
   - Dedicated `>= 12` crash controls (`OSError`, `SyntaxError`, `NameError`, `TypeError`, `ZeroDivisionError`, `ImportError` across BOTH primary and oracle + certificate-stage crash separation), with `crash_as_kill` genuinely measured dynamically (NEVER a hardcoded constant!) and equal to `0`!
3. **Path, Symlink, TMPDIR, Manifest & Hardened AST Exactness Guards (ALL 4 Entrypoints!):**
   - Walk and `os.lstat` EVERY path component of the absolute, unresolved path BEFORE `.resolve()` in ALL 4 entrypoints (`verify_hypergraph_bounds.py`, `independent_oracle.py`, `mutate_hypergraph_bounds.py`, `verify_bundle.py`).
   - Validate `TMPDIR`/`TEMP`/`TMP` purely via unresolved + resolved containment checks WITHOUT writing a single byte inside `--root` even briefly!
   - Read `SHA256SUMS.txt` in binary mode (`rb`), rejecting CRLF (`\r\n`), duplicates, missing/extra files; enforce exact 8-entry coverage.
   - Allowlist-based AST exactness scanner over ALL 4 `.py` files: allow `math` ONLY via `from math import isqrt/gcd/lcm/comb/perm/factorial` (ban `import math`, aliases, star imports), ban `float`/`complex`/float literals/`eval`/`exec`/`compile`/`getattr`/`setattr`/`__import__`/`importlib`/`builtins`/`vars`/`globals`/`locals`/`__float__`/`numpy`/`scipy`/`sympy`/`decimal`/`statistics`, require exact `parse_float`/`parse_constant` on `json.loads`, AND include live negative controls for EVERY blocked pattern plus symlinked root, symlinked parent component, symlinked file, `TMPDIR`-inside-root, and CRLF manifest!
   - Set coverage assertion floors in `verify_bundle.py` equal to the ACTUAL exact counts!
4. **3-Mode Parity, RO Copy, `apros 0/0`, Zero Leaks:**
   - Run and verify:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --write`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/ht_m1.out 2> /dev/shm/ht_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/ht_m2.out 2> /dev/shm/ht_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/ht_m3.out 2> /dev/shm/ht_m3.err`
     - ALL 3 exit `0`, BYTE-IDENTICAL stdout SHA-256, EMPTY stderr, `sha256sum -c SHA256SUMS.txt` `8/8` OK! Remove `/dev/shm/ht_m*.{out,err}`.
   - Test read-only execution (`cp -a` to `/dev/shm/ht_ro_test`, `chmod 0444` files, `chmod 0555` dir, run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /dev/shm/ht_ro_test/verify_bundle.py --check`, verify exit `0` + identical stdout digest + empty stderr, then `chmod -R u+w && rm -rf /dev/shm/ht_ro_test`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> MUST pass `0` failures, `0` warnings!
   - Zero `/home/` paths, zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `EXP-Q`, `R4`, `CS-`, `KG-`, `P0`/`P1`/`P2`, unexplained `H04`/`H06`), zero em/en dashes (`—`/`–`) or spaced `--` in prose, `PYCACHE=0`!
   - Target `< 20s` per `--check` run!

## Receipt Requirement
Write a concise `<= 22`-line receipt (exact theorems verified, finite witness & convergent counts, mutant/tamper/crash/guard counts, 3-mode stdout SHA-256, `8/8` SHA-256, RO check PASS, `apros 0/0`, `PYCACHE=0`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HYPERGRAPH_TURAN_H04_H06_PKG_RECEIPT.md`
