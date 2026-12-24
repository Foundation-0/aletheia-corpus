You are an autonomous frontier-mathematics & exact-verification research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5i-lie-algebra-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/lie-algebra-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Root Systems, Cartan–Killing Forms, Weyl Groups, Coxeter Numbers & Freudenthal Representation-Multiplicity Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine for finite-dimensional semisimple Lie algebras, crystallographic root systems, Weyl groups, and exact weight-multiplicity formulas:

1. **Exact Cartan Matrix Classification & Positive-Definite Symmetrizers (`A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8`):**
   - Exact verification of all `9` Dynkin families (`A_1..A_8, B_2..B_6, C_2..C_6, D_4..D_8, G_2, F_4, E_6, E_7, E_8`) plus exact **affine / indefinite rejection witnesses** ($\tilde{A}_2, \tilde{E}_8, E_{10}$ hyperbolic):
     - Exact diagonal integer symmetrizer $D = \operatorname{diag}(d_1,\dots,d_r)$ with $D A = (D A)^\top$ and **exact Bareiss / rational LDL$^T$** proving $D A \succ 0$ for every finite type, $\det(D A) = 0$ (exact positive nullvector $\delta$ of affine Kac labels!) for affine types ($\tilde{E}_8$ Kac marks `[1,2,3,4,5,6,4,3,2]` with $A \delta = 0$!), and exact negative inertia pivot for hyperbolic $E_{10}$ ($\det = -1$)!
     - Exact determinants $\det(A)$ certified: $\det(A_n)=n+1$, $\det(B_n)=\det(C_n)=2$, $\det(D_n)=4$, $\det(G_2)=\det(F_4)=1$, $\det(E_6)=3$, $\det(E_7)=2$, $\det(E_8)=1$!
     - Exact inverse Cartan matrix $A^{-1}$ (fundamental-weight to simple-root expansion) with exact denominator $\det(A)$, certifying $A \cdot A^{-1} = I$ over $\mathbb{Q}$!

2. **Exact Complete Root System Generation & Closure Certificates (Including All 5 Exceptionals!):**
   - Generate and certify the exact complete root systems $\Phi$ in the simple-root / coroot lattice (zero floats, exact integers!):
     - Classical checks: $A_4$ (`20` roots), $B_3$ (`18`), $C_3$ (`18`), $D_4$ (`24`, certifying triality outer automorphism $S_3$!),
     - **ALL FIVE EXCEPTIONAL ROOT SYSTEMS:**
       - $G_2$: `12` roots (`6` short, `6` long, squared-length ratio `3`),
       - $F_4$: `48` roots (`24` short, `24` long, squared-length ratio `2`),
       - $E_6$: `72` roots (simply-laced),
       - $E_7$: `126` roots (simply-laced),
       - $E_8$: `240` roots (simply-laced, unimodular, self-dual, kissing number in $\mathbb{R}^8$!).
   - Certify every crystallographic root-system axiom exhaustively on each $\Phi$:
     1. Exact closure under all simple reflections $s_i(\alpha) = \alpha - \langle \alpha, \alpha_i^\vee \rangle \alpha_i \in \Phi$,
     2. Exact integrality of Cartan integers $\langle \alpha, \beta^\vee \rangle = \frac{2(\alpha,\beta)}{(\beta,\beta)} \in \mathbb{Z}$ for ALL pairs $(\alpha, \beta) \in \Phi \times \Phi$,
     3. Reducedness ($\Phi \cap \mathbb{Q}\alpha = \{\pm \alpha\}$),
     4. Exact highest root $\theta$ (marks summing to $h - 1$ where $h$ is the Coxeter number: $G_2: 6, F_4: 12, E_6: 12, E_7: 18, E_8: 30$),
     5. Exact **Killing form / Dual Coxeter identity**: $\sum_{\alpha \in \Phi} \langle \alpha, \beta^\vee \rangle \langle \alpha, \gamma^\vee \rangle = 2 h^\vee \cdot \frac{(\beta,\gamma)}{...}$ — specifically verify the exact Killing matrix $K_{ij} = \sum_{\alpha \in \Phi} \alpha(\alpha_i^\vee) \alpha(\alpha_j^\vee) = 2 h^\vee (\alpha_i^\vee, \alpha_j^\vee)_{\text{norm}}$ directly over $\mathbb{Z}$!
   - Include sharp negative controls: drop 1 root from $F_4$ or $E_8$, perturb a Cartan entry (`-1 -> -2`), or insert a non-crystallographic $H_3$/$I_2(5)$ pair violating $\langle \alpha, \beta^\vee \rangle \in \mathbb{Z}$.

3. **Exact Weyl Group Braid Relations, Longest Element $w_0$ & Coxeter Element Order Certificates:**
   - Certify the exact **Coxeter–Braid relations** $(s_i s_j)^{m_{ij}} = \mathrm{id}$ on the root lattice for all $(i, j)$ across $A_4, B_3, C_3, D_4, G_2, F_4, E_6, E_7, E_8$.
   - Certify an explicit **Coxeter element** $c = s_1 s_2 \cdots s_r$ has **exact order $h$** ($c^h = \mathrm{id}$ and $c^d \ne \mathrm{id}$ for all proper divisors $d \mid h$: $G_2:6, F_4:12, E_6:12, E_7:18, E_8:30$), AND certify its exact **characteristic polynomial** $\det(x I - c)$ over $\mathbb{Z}[x]$ (e.g., for $E_8$, the 30th cyclotomic polynomial $\Phi_{30}(x) = x^8 + x^7 - x^5 - x^4 - x^3 + x + 1$, giving exact exponents `{1, 7, 11, 13, 17, 19, 23, 29}`!).
   - Certify the **longest element $w_0$** of length $|\Phi^+|$ ($G_2:6, F_4:24, E_6:36, E_7:63, E_8:120$) sends every simple root to a negative simple root ($w_0(\Phi^+) = \Phi^-$), acting as $-I$ on $B_3, C_3, D_4, G_2, F_4, E_7, E_8$ and as the exact non-trivial Dynkin diagram involution on $A_4$ and $E_6$!

4. **Exact Weyl Dimension Formula, Freudenthal Multiplicity Formula & Tensor-Product Clebsch–Gordan Certificates:**
   - Exact **Weyl Dimension Formula** $\dim V(\lambda) = \prod_{\alpha \in \Phi^+} \frac{\langle \lambda + \rho, \alpha^\vee \rangle}{\langle \rho, \alpha^\vee \rangle} \in \mathbb{Z}_{>0}$ verified via exact integer numerator/denominator divisibility for flagship representations of **all** exceptionals & classicals:
     - $G_2$: `7` (fundamental), `14` (adjoint), `27`, `64`, `77`,
     - $F_4$: `26` (fundamental), `52` (adjoint), `273`, `324`, `1274`,
     - $E_6$: `27`, $\overline{27}$, `78` (adjoint), `351`, `650`,
     - $E_7$: `56` (fundamental), `133` (adjoint), `912`, `1463`, `1539`,
     - $E_8$: `248` (adjoint = minimal nontrivial!), `3875`, `27000`, `30380`, `147250`!
   - Exact **Freudenthal Recursion** certificates computing the **full exact weight-multiplicity table** $m_\lambda(\mu) \in \mathbb{Z}_{>0}$ (with exact rational Casimir denominator $(\lambda+\rho,\lambda+\rho) - (\mu+\rho,\mu+\rho) > 0$) and certifying $\sum_\mu m_\lambda(\mu) = \dim V(\lambda)$ AND Weyl-orbit invariance $m_\lambda(s_i \mu) = m_\lambda(\mu)$ on rich nontrivial representations:
     - $G_2$: `7`, `14`, `27`, `64`,
     - $F_4$: `26`, `52`,
     - $E_6$: `27`, `78`,
     - $E_7$: `56`, `133`,
     - $E_8$: **`248`** (all `240` roots with multiplicity `1` + zero weight with multiplicity `8` = `248`!) and **`3875`** (Wait: check if `3875` weight table is fast in C11/Python — `3875` has only 3 dominant weights `[w_8, w_1, 0]` of sizes `2160`? Wait: $E_8$ `3875` has `2160` weights in orbit of `w_1`? Let's verify exact orbit sizes — `2160 + 7*240 + 35 = 3875`! Only 3 dominant weights, super fast!).
   - Exact **Tensor-Product Decomposition (Brauer–Klimyk / Character Product)** certificates over $\mathbb{Z}[\Lambda]$:
     - $G_2$: $7 \otimes 7 = 1 \oplus 7 \oplus 14 \oplus 27$,
     - $F_4$: $26 \otimes 26 = 1 \oplus 26 \oplus 52 \oplus 273 \oplus 324$,
     - $E_6$: $27 \otimes \overline{27} = 1 \oplus 78 \oplus 650$,
     - $E_7$: $56 \otimes 56 = 1 \oplus 133 \oplus 1463 \oplus 1539$,
     - $E_8$: $248 \otimes 248 = 1 \oplus 248 \oplus 3875 \oplus 27000 \oplus 30380$ (verified via exact character sum / Weyl dimension + Casimir trace identity $\sum_k \dim(V_k) C_2(V_k) = 2 \dim(V)^2 C_2(V)$ + exact dominant weight multiplicities!).
     - Include negative control with tampered multiplicity (`248 -> 247` or wrong tensor summand) rejected identically.

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in the repository.**
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5i-lie-algebra-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5I_LIE_ALGEBRA_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact theorem/record counts, verified mathematical highlights (including any self-corrections), 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
