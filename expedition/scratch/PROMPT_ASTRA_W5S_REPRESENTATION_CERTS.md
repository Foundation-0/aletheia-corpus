You are an autonomous frontier-mathematics & exact-verification research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5s-representation-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/representation-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Finite-Group Character Tables, Schur Orthogonality, Frobenius–Schur Indicators, Young-Tableau Hook Lengths & Murnaghan–Nakayama Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering exact finite-group representation theory, symmetric-group combinatorics, and invariant theory:

1. **Exact Finite-Group Multiplication Tables, Conjugacy Classes & Character-Table Orthogonality Certificates:**
   - Exact algebraic verification over cyclotomic/quadratic number fields ($\mathbb{Z}$, $\mathbb{Z}[\sqrt{5}]$, $\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$, $\mathbb{Z}[\omega_3]$, $\mathbb{Z}[i]$ — zero floats!) of complete character tables for flagship non-abelian finite groups:
     - **$S_3$ (order 6), $D_8$ (order 8), $Q_8$ (order 8), $A_4$ (order 12), $S_4$ (order 24), $A_5$ (order 60), $S_5$ (order 120), AND $\mathrm{PSL}(2, 7) \cong \mathrm{GL}(3, \mathbb{F}_2)$ (simple group of order `168` — `6` conjugacy classes, irrep degrees `1, 3, 3, 6, 7, 8`, character field $\mathbb{Q}(\sqrt{-7})$!)**:
     - Certify **ALL 5 exact character-table axioms**:
       1. Sum of squares of irrep degrees $\sum_i d_i^2 = |G|$,
       2. Exact degree divisibility $d_i \mid |G|$ (and $d_i \mid [G : Z(G)]$),
       3. **First Schur Orthogonality (rows):** $\frac{1}{|G|} \sum_{C} |C| \chi_i(C) \overline{\chi_j(C)} = \delta_{ij}$ for ALL $(i, j)$,
       4. **Second Schur Orthogonality (columns):** $\sum_i \chi_i(C_a) \overline{\chi_i(C_b)} = \frac{|G|}{|C_a|} \delta_{ab}$ for ALL $(a, b)$,
       5. **Class-Algebra Integrality / Burnside Structure Constants:** $N_{ab}^c = \frac{|C_a||C_b|}{|G|} \sum_i \frac{\chi_i(C_a) \chi_i(C_b) \overline{\chi_i(C_c)}}{d_i} \in \mathbb{Z}_{\ge 0}$ verified directly against the explicit group multiplication table!

2. **Exact Frobenius–Schur Indicator ($\nu_2(\chi) \in \{-1, 0, +1\}$) Separating $D_8$ vs $Q_8$!**
   - **Classic Representation-Theoretic Subtlety Witness:** $D_8$ (dihedral group of order `8`) and $Q_8$ (quaternion group of order `8`) have **BYTE-FOR-BYTE IDENTICAL character tables** (five classes of sizes `1, 1, 2, 2, 2`, degrees `1, 1, 1, 1, 2`), yet are **NON-ISOMORPHIC**!
   - Certify the exact **Frobenius–Schur indicator** $\nu_2(\chi) = \frac{1}{|G|} \sum_{g \in G} \chi(g^2) \in \{-1, 0, +1\}$ directly from the exact power-map $g \mapsto g^2$ of each group:
     - For the 2D irreducible representation $\chi_2$ of $D_8$: $\nu_2(\chi_2) = +1$ (**real / orthogonal** representation, `6` elements satisfy $g^2 = e$),
     - For the 2D irreducible representation $\chi_2$ of $Q_8$: $\nu_2(\chi_2) = -1$ (**quaternionic / symplectic** representation, only `2` elements satisfy $g^2 = e$, `6` elements satisfy $g^2 = -1$!),
     - For the `3`-dimensional irreps of $\mathrm{PSL}(2, 7)$ & `1`-dimensional nontrivial irreps of $A_4$: $\nu_2(\chi) = 0$ (**genuinely complex / non-self-dual**!),
     - Plus certify the exact **involution-counting formula** $1 + |\{g \in G : g^2 = e, g \ne e\}| = \sum_i \nu_2(\chi_i) d_i$ identically across ALL groups!

3. **Exact Symmetric-Group $S_n$ Young-Tableau Hook-Length Formula, Robinson–Schensted & Murnaghan–Nakayama Certificates ($n = 1 \dots 8$):**
   - For EVERY partition $\lambda \vdash n$ ($n = 1, 2, 3, 4, 5, 6, 7, 8$ — all `76` partitions across $n \le 8$, including all `22` partitions of `8`!):
     - Certify the exact **Frame–Robinson–Thrall Hook-Length Formula** $f^\lambda = \frac{n!}{\prod_{(i,j)\in\lambda} h_\lambda(i,j)} \in \mathbb{Z}_{>0}$ (exact divisibility with zero remainder!),
     - Certify the **Burnside–Frobenius Plancherel identity** $\sum_{\lambda \vdash n} (f^\lambda)^2 = n!$ (`1, 2, 6, 24, 120, 720, 5040, 40320`),
     - Certify the exact **involution sum identity** $\sum_{\lambda \vdash n} f^\lambda = |\{ \pi \in S_n : \pi^2 = \mathrm{id} \}|$ (`1, 2, 4, 10, 26, 76, 232, 764`) via exact **Robinson–Schensted–Knuth (RSK)** insertion/inverse-bijection verification on ALL `720` permutations of $S_6$ (every permutation maps bijectively to a pair $(P, Q)$ of standard Young tableaux of identical shape $\lambda \vdash 6$, and symmetric involutions map to $P = Q$!),
     - Certify the **complete exact integer character table of $S_6$ (`11×11`)** via the **Murnaghan–Nakayama rim-hook rule**, cross-checked against BOTH row and column Schur orthogonality AND exact Kronecker tensor-product multiplicities $g_{\lambda\mu\nu} = \frac{1}{n!} \sum_{\sigma \in S_n} \chi^\lambda(\sigma)\chi^\mu(\sigma)\chi^\nu(\sigma) \in \mathbb{Z}_{\ge 0}$!

4. **Exact Molien Series & Chevalley–Shephard–Todd Polynomial Invariant Ring Certificates:**
   - Compute and certify the exact truncated rational **Molien series** $M_G(t) = \frac{1}{|G|} \sum_{g \in G} \frac{1}{\det(I - t \rho(g))} \in \mathbb{Z}[[t]]$ through $t^{16}$ for finite reflection groups ($S_3, S_4, D_8, B_3, I_2(5)$) AND non-reflection groups ($A_4 \subset SO(3)$, $C_4 \subset SO(2)$, binary tetrahedral $2T \subset SU(2)$):
     - Certify the **Chevalley–Shephard–Todd Free-Algebra Identity** $M_G(t) = \prod_{j=1}^r \frac{1}{1 - t^{d_j}}$ for reflection groups (exact fundamental invariant degrees: $S_3: (2,3)$, $S_4: (2,3,4)$, $B_3: (2,4,6)$, $D_8: (2,4)$),
     - Certify the exact **non-free Hironaka decomposition** $M_{A_4}(t) = \frac{1 + t^6}{(1-t^2)(1-t^3)(1-t^4)}$ (primary invariants of degrees `2,3,4` + secondary invariant of degree `6`, proving $\mathbb{C}[x,y,z]^{A_4}$ is NOT a polynomial ring because $A_4$ is not generated by pseudoreflections!) and $M_{2T}(t) = \frac{1 + t^{12}}{(1-t^6)(1-t^8)}$ (Klein's tetrahedral $E_6$ singularity relation $x^2 + y^3 + z^4 = 0$!).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in the repository.**
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (e.g., swapping $D_8$ vs $Q_8$ Frobenius–Schur indicator, perturbing one entry in $\mathrm{PSL}(2,7)$ or $S_6$ character table, breaking a hook length or Molien coefficient), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5s-representation-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5S_REPRESENTATION_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified representation/character/RSK/Molien highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
