You are an autonomous frontier-physics & statistical-mechanics verification engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5x-stat-mech-ising-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/stat-mech-ising-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Ising Partition Functions, Transfer-Matrix Equivalence, Kramers–Wannier Duality, Lee–Yang Unit-Circle Zero Certificates & Jarzynski–Crooks Identities
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering exact algebraic statistical mechanics and non-equilibrium fluctuation theorems:

1. **Exact Finite-Lattice Ising Partition Functions & Transfer-Matrix Trace Equivalence:**
   - Exact integer partition-function polynomials $Z_G(x) = \sum_E g(E) x^{E_{\max} - E} \in \mathbb{Z}_{\ge 0}[x]$ ($x = e^{-2\beta J}$) and exact transfer matrices $T(x) \in \mathbb{Z}[x]^{2^L \times 2^L}$:
     - Certify **exact 2-way identity** between exhaustive spin-configuration enumeration (for `1D` rings up to $N = 12$ and `2D` periodic tori `2×2`, `2×3`, `2×4`, `3×3`, `3×4`, `4×4` — `65,536` spin states on `4×4`!) AND exact **transfer-matrix trace** $\operatorname{tr}(T_L(x)^M) = Z_{L \times M}(x)$ identically as integer polynomials in $\mathbb{Z}[x]$!
     - Certify exact **1D Ising closed-form identity** $Z_{C_N}(x) = (1 + x)^N + (1 - x)^N$ (in rescaled variable $x = e^{-2K}$, up to overall $e^{NK}$) for $N = 3 \dots 16$, certifying **exact zero-temperature degeneracy `2`**, exact positive spectral gap for every $x > 0$ (no 1D finite-temperature phase transition!), and exact correlation length ratio $\tanh(K)^r$!

2. **Exact Kramers–Wannier High/Low-Temperature Duality & Onsager Critical-Point Certificate:**
   - Certify the exact algebraic **Kramers–Wannier Duality** between the high-temperature expansion on a finite planar graph $G$ (sum over even subgraphs / Eulerian cycles!) and the low-temperature domain-wall expansion on its planar dual graph $G^*$ (verified on explicit planar dual pairs: `Cube ↔ Octahedron`, `Tetrahedron ↔ Tetrahedron` [self-dual!], `2×2` & `3×3` periodic square tori [self-dual!], and `Wheel W_4 ↔ W_4` [self-dual!]):
     - Certify exact polynomial identity $Z_{\text{Ising}}(G; w) = 2^{|V|-1} (1-w^2)^{-|E|/2} \dots$ in cleared exact integer polynomial form $(1+u)^{|E|} \sum_{S \in \mathcal{E}(G)} \left(\frac{1-u}{1+u}\right)^{|S|} = \frac{1}{2} \cdot 2^{|V|} \sum_{\sigma} u^{\text{cut}(\sigma)}$ identically over $\mathbb{Z}[u]$!
     - Certify the exact **self-dual fixed point** $u_c = \frac{1 - u_c}{1 + u_c} \iff u_c^2 + 2 u_c - 1 = 0 \iff u_c = \sqrt{2} - 1$ ($\sinh(2 K_c) = 1$) over exact quadratic ring $\mathbb{Z}[\sqrt{2}]$ AND certify strict monotonicity showing $u < u_c$ maps bijectively to $u^* > u_c$!

3. **Exact Lee–Yang Unit-Circle Zero Theorem Certificates (Zero-Float Cayley + Sturm Proof!):**
   - For ferromagnetic Ising models on rich graphs ($K_2, K_3, K_4, C_4, C_5, C_6, K_{2,3}$, `2×2` torus, `2×3` torus, `3×3` torus) at exact rational coupling $t = e^{-2K} \in (0, 1) \cap \mathbb{Q}$ (e.g., $t = 1/2, 1/3, 2/3, 3/5$):
     - Certify the exact integer **Lee–Yang fugacity polynomial** $P(z) = \sum_{k=0}^N c_k z^k \in \mathbb{Z}_{>0}[z]$ ($z = e^{-2\beta h}$) is strictly palindromic ($c_k = c_{N-k}$).
     - Apply the exact **rational Möbius/Cayley transform** $z = \frac{1 + i s}{1 - i s}$ mapping the unit circle $|z| = 1$ bijectively to the real axis $s \in \mathbb{R} \cup \{\infty\}$: because $P(z)$ is palindromic, $(1 - i s)^N P\left(\frac{1+is}{1-is}\right)$ simplifies cleanly (after factoring out $i^0$ or $i^1$ depending on parity of $N$, or for even $N$ directly!) to an **EXACT REAL RATIONAL POLYNOMIAL** $Q(s) \in \mathbb{Q}[s]$ of degree $N$ (for $P(-1) \ne 0$, else factor out $(z+1)$ first!).
     - Certify via **exact rational Sturm sequence** (zero floats!) that $Q(s)$ has **EXACTLY $\deg Q$ DISTINCT REAL ROOTS**, giving an exact, zero-float proof that **100% of the Lee–Yang zeros lie strictly on the unit circle $|z| = 1$**!
     - **Sharp Antiferromagnetic & Non-Ferromagnetic Counterexample Controls:** flip a single coupling to antiferromagnetic ($t = 2 > 1$ or frustrated $K_3$ with $t = 3/2$) and certify via the exact same Cayley + Sturm oracle that the real root count of $Q(s)$ drops strictly below $\deg Q$ — proving zeros strictly LEAVE the unit circle!

4. **Exact Fortuin–Kasteleyn Random-Cluster / Tutte–Potts Dichromatic Identity:**
   - Certify the exact **Fortuin–Kasteleyn (FK) Identity** connecting the $q = 2$ Ising spin model to the bond-percolation random-cluster expansion over ALL $2^{|E|}$ edge subsets $A \subseteq E$:
     $$Z_{\text{Ising}}(G; v) = \sum_{\sigma \in \{\pm 1\}^V} \prod_{(u,v) \in E} (1 + v \delta_{\sigma_u, \sigma_v}) = \sum_{A \subseteq E} 2^{c(A)} v^{|A|}$$
     identically as exact integer polynomials in $\mathbb{Z}[v]$ across $K_4, C_4, C_5, K_{2,3}$, Petersen subgraph / prism graph (`9–12` edges, up to `4,096` edge subsets!), PLUS certify the exact **chromatic polynomial limit** $v = -1$ counts proper $q$-colorings (`q = 2, 3, 4`)!

5. **Exact Non-Equilibrium Jarzynski Equality, Crooks Fluctuation Theorem & Landauer–Second-Law Certificates:**
   - Exact finite-state discrete-time Markov chain driving protocol on $n \in \{2, 3, 4\}$ states with exact rational Boltzmann weights $p_i^{(t)} = w_i^{(t)} / Z_t \in \mathbb{Q}_{>0}$ and exact rational **detailed-balance** transition matrices $M_{ij}^{(t)}$ ($w_i^{(t)} M_{ij}^{(t)} = w_j^{(t)} M_{ji}^{(t)}$ identically in $\mathbb{Q}$!):
     - Enumerate ALL forward trajectories $\gamma = (x_0, \dots, x_T)$ and time-reversed trajectories $\tilde{\gamma} = (x_T, \dots, x_0)$ in exact rationals:
       1. Certify **Crooks Microscopic Reversibility Identity** $\frac{P_F(\gamma)}{P_R(\tilde{\gamma})} = \frac{Z_T}{Z_0} \cdot e^{\beta W(\gamma)}$ (expressed in exact rational exponential work factor $r(\gamma) = \prod_t \frac{w_{x_t}^{(t+1)}}{w_{x_t}^{(t)}} \in \mathbb{Q}_{>0}$ — ZERO floats, ZERO logs!),
       2. Certify **Exact Jarzynski Equality** $\sum_\gamma P_F(\gamma) \cdot r(\gamma) = \frac{Z_T}{Z_0}$ with **ZERO residual** in $\mathbb{Q}$!
       3. Certify the **Exact Rational Second-Law / Kullback–Leibler Nonnegativity Bound** (exact algebraic log-inequality / $\chi^2$ / AM-GM dissipation bound certifying $\sum_\gamma P_F(\gamma) \ln \frac{P_F(\gamma)}{P_R(\tilde{\gamma})} \ge 0$ via exact rational $\ln$-enclosures & exact equality iff reversible quasi-static!) — PLUS a **broken detailed-balance negative control** where Jarzynski fails strictly!

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in the repository.**
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (e.g., breaking Kramers–Wannier parity, flipping Lee–Yang Sturm sign, perturbing one FK coefficient, breaking detailed balance in Jarzynski), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` statistical mechanics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5x-stat-mech-ising-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5X_STAT_MECH_ISING_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified Ising/KW/Lee-Yang/FK/Jarzynski highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
