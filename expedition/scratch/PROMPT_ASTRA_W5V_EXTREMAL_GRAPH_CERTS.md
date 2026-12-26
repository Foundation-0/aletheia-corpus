You are an autonomous frontier-mathematics & extremal-combinatorics research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5v-extremal-graph-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/extremal-graph-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Ramsey Lower/Upper Bounds, Razborov Flag-Algebra SOS Certificates, Turán–Mantel–Goodman Extremal Bounds & Hoffman–Singleton Moore Graph Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering exact extremal graph theory, Ramsey theory, flag-algebra sum-of-squares, and strongly regular Moore graphs:

1. **Exact Classical Ramsey Number Lower & Upper Bound Certificates (`R(3,3)=6`, `R(3,4)=9`, `R(3,5)=14`, `R(4,4)=18`):**
   - **Exact Lower-Bound Witnesses (2-colorings of $K_N$ with ZERO monochromatic cliques):**
     - $R(3,3) > 5$: `C_5` (5 vertices) — exhaustively certify `0` red $K_3$ AND `0` blue $K_3$ across all $\binom{5}{3} = 10$ triples!
     - $R(3,4) > 8$: cyclic circulant $C_8(1,4)$ (`8` vertices, 3-regular) — exhaustively certify `0` red $K_3$ (`\binom{8}{3}=56` triples) AND `0` blue $K_4$ (`\binom{8}{4}=70` 4-tuples)!
     - $R(3,5) > 13$: Paley-13 / cyclic `C_{13}(1, 5)` (`13` vertices, 4-regular, wait — verify exact quadratic residues/circulant shifts: `d ∈ {1, 5, 8, 12}` has no $K_3$ because sums mod 13 of `{1,5,8,12}` never hit `{1,5,8,12}`, and verify exhaustively `0` blue $K_5$ across all $\binom{13}{5} = 1,287$ 5-tuples!)
     - **$R(4,4) > 17$ (Paley Graph $P_{17}$!):** `17` vertices, edges = nonzero quadratic residues mod `17` (`{1,2,4,8,9,13,15,16}`): certify exact **self-complementarity** (explicit isomorphism $x \mapsto 3x \pmod{17}$ maps red edges bijectively to blue edges!) AND exhaustively certify `0` red $K_4$ and `0` blue $K_4$ across ALL $\binom{17}{4} = 2,380$ 4-subsets!
     - **Sharp Negative Controls:** flip ONE edge in $P_{17}$ or $C_8(1,4)$ or add an 18th vertex — certify an explicit monochromatic $K_4$ (or $K_3$) emerges immediately!
   - **Exact Upper-Bound Inductive & Parity Proofs:**
     - Certify the exact **Erdős–Szekeres pigeonhole recurrence** $R(s, t) \le R(s-1, t) + R(s, t-1)$ with strict `-1` **double-even handshake tightening** when BOTH $R(s-1, t)$ and $R(s, t-1)$ are even (certifying specifically why $R(3,4) \le 6 + 4 - 1 = 9$ via the odd-degree sum handshake impossibility on `9` vertices of degree `3`, proving $R(3,3)=6$, $R(3,4)=9$, $R(4,4) \le 18 \implies R(4,4)=18$!).

2. **Exact Razborov Flag-Algebra Sum-of-Squares (SOS) Certificates (Mantel, Goodman, & `K_4`-Free Turán):**
   - **Exact 3-Vertex Flag Algebra (`4` unlabeled graphs on `3` vertices: $E_3$ [0 edges], $P_2+K_1$ [1 edge], $P_3$ [2 edges], $K_3$ [3 edges], densities $d_0, d_1, d_2, d_3 \in \mathbb{Q}_{\ge 0}$, $\sum d_i = 1$, edge density $e = \frac{1}{3} d_1 + \frac{2}{3} d_2 + d_3$):**
     - **Mantel's Theorem (`t_3 = 0 \implies e \le 1/2`) via Exact Flag-SOS:** certify an explicit exact rational PSD Gram matrix $Q \succeq 0$ (verified via exact rational LDL$^\top$!) over the 1-labeled 2-vertex flags $\{F_0, F_1\}$ such that the exact algebraic flag-algebra identity holds across ALL 4 3-vertex types:
       $$\frac{1}{2} - e + \frac{1}{2} d_3 = \llbracket v^\top Q v \rrbracket + \text{nonneg. slack}$$
       (specifically verify exact rational coefficients on $d_0, d_1, d_2, d_3$ — e.g., $e(1-2e)$ or $\frac{1}{2} - e = \frac{1}{2}(d_0 + \frac{1}{3} d_1 - \frac{1}{3} d_2 - d_3)$ plus exact Cauchy–Schwarz flag square $\llbracket (F_1 - F_0)^2 \rrbracket = d_0 - \frac{1}{3} d_1 - \frac{1}{3} d_2 + d_3 \ge 0$, wait: compute $\frac{1}{2} - e$ directly: wait $\llbracket (F_1 - F_0)^2 \rrbracket = d_0 - \frac{1}{3} d_1 - \frac{1}{3} d_2 + d_3$ gives $\frac{1}{2} - e + d_3 = \frac{1}{2} \llbracket (F_1 - F_0)^2 \rrbracket + \frac{1}{3} d_1 + \frac{1}{6} \dots$ — double-check the exact flag-product coefficients on 3-vertex graphs and verify ZERO residual on all 4 coordinates!!).
     - **Goodman's Theorem (`d_3 \ge e(2e - 1)` for all graphs, sharp for $e \ge 1/2$!):** certify the exact rational **Flag-Algebra Sum-of-Squares** identity on `4`-vertex graphs (or exact finite-$n$ degree-sum Cauchy–Schwarz identity $n^3 t_3 \ge \sum_v d_v(d_v - \dots)$ AND exact 3-vertex/4-vertex flag-algebra SOS proving $d_3 - e(2e-1) = \text{exact SOS} + \text{nonneg.}$!) AND certify exact sharpness on complete bipartite $K_{m,m}$ ($e = 1/2, d_3 = 0$) and complete multipartite $T(n, r)$!
     - **Turán's Theorem ($K_4$-free $\implies e \le 2/3$ & general $K_{r+1}$-free $\implies e \le 1 - 1/r$):** certify an explicit exact **4-vertex Flag-Algebra PSD SOS certificate** (`11` unlabeled 4-vertex graphs!) proving $d(K_4) = 0 \implies e \le 2/3$, PLUS exact finite-$n$ Turán graph $T(n, r)$ witnesses (`n = 6..15, r = 2..5`) certifying exact $K_{r+1}$-freeness AND proving adding ANY single missing edge creates a $K_{r+1}$!

3. **Exact Hoffman–Singleton (`50`-Vertex `7`-Regular Moore Graph) & Strongly Regular Graph (SRG) Spectral-Integrality Certificates:**
   - **Exact Hoffman–Singleton Theorem (`d ∈ {2, 3, 7, 57}`):** certify the exact algebraic rationality/integrality obstruction for diameter-2 Moore graphs ($n = d^2 + 1$, $A^2 + A - (d-1)I = J$):
     - Certify the eigenvalue multiplicities $m_\pm = \frac{1}{2}\left(d^2 \pm \frac{d^2(d-1) - 2d}{\sqrt{4d - 3}}\right)$ force either $d = 2$ ($C_5$) OR $4d - 3 = s^2$ with $s \mid 15$, yielding the **exact finite list** $s \in \{1, 3, 5, 15\} \implies d \in \{1, 3, 7, 57\}$ (`K_2`, Petersen `10`, Hoffman–Singleton `50`, and the open `3,250`-vertex `d=57` case!) — exhaustively verified via exact integer divisibility over $s$!
   - **Explicit `50`-Vertex Hoffman–Singleton Graph Construction & Exhaustive Verification:**
     - Construct the exact `50`-vertex `7`-regular **Hoffman–Singleton graph** (Robertson pentagons-and-pentagrams construction: `5` pentagons $P_0..P_4$ + `5` pentagrams $Q_0..Q_4$ with $P_{i,j} \sim Q_{k, (ik + j) \bmod 5}$!) and certify ALL exact Moore / SRG invariants over $\mathbb{Z}$:
       1. Exact `50` vertices, every degree `= 7` (`175` edges), symmetric zero-diagonal `A`,
       2. **Exact SRG equation** $A^2 + A - 6 I = J_{50}$ verified entry-by-entry across all `2,500` entries (proving simultaneously: **0 triangles**, **0 4-cycles**, girth `= 5`, diameter `= 2`, EVERY non-adjacent pair has **exact `1` common neighbor**!),
       3. Exact spectrum `{7^1, 2^{28}, (-3)^{21}}` certified via exact integer minimal polynomial $(A - 7 I)(A - 2 I)(A + 3 I) = 0$ and exact traces $\operatorname{tr}(I)=50, \operatorname{tr}(A)=0, \operatorname{tr}(A^2)=350, \operatorname{tr}(A^3)=0$!
       4. Certify the same exact SRG equations for **Petersen (`10`, `d=3`, girth 5)**, **Clebsch (`16`, `d=5`, `SRG(16,5,0,2)`)**, and **Schläfli (`27`, `d=16`, `SRG(27,16,10,8)`)**!
   - **Sharp Negative Controls:** flip ONE edge in Hoffman–Singleton or Petersen — immediately breaks $A^2 + A - (d-1)I = J$ and creates a triangle or 4-cycle!

4. **Exact Friendship Theorem (Erdős–Rényi–Sós) Parity & Spectral Obstruction Certificate:**
   - Certify the exact **Friendship Equation** $A^2 - (d-1)I = J_n$ for a putative regular non-windmill friendship graph ($n = d^2 - d + 1$): prove exact rational eigenvalue multiplicity integrality forces $\sqrt{4d - 3}$ to divide $d - 1 \implies s^2 \mid (s^2 - 1)$? Wait: $4(d-1) = s^2 - 1$, so $s \mid 1 \implies s = 1 \implies d = 1$ (impossible for $d \ge 2$!) — giving a complete, exact integer proof that NO $d$-regular friendship graph exists for ANY $d \ge 3$ (only `K_3` for $d=2$, and windmills with a universal vertex for all odd $n \ge 3$)!

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in the repository.**
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (e.g., flipping 1 edge in Paley-17 or Hoffman–Singleton, breaking Flag-SOS PSD pivot, corrupting SRG trace or Moore divisibility), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5v-extremal-graph-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5V_EXTREMAL_GRAPH_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified Ramsey/Flag-SOS/Hoffman-Singleton/Friendship highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
