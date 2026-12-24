You are an autonomous frontier-mathematics & exact-verification research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5h-info-theory-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/info-theory-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Information-Theoretic Inequalities, Polymatroid Cones, Non-Shannon Zhang–Yeung Witnesses & Channel-Capacity Duality Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine for exact algebraic, combinatorial, and LP-duality foundations of information theory:

1. **Exact Polymatroid Cone $\Gamma_n$, Shannon Inequalities & Shearer's Lemma:**
   - Exact representation of entropy vectors $h \in \mathbb{Q}^{2^n - 1}$ on $n \in \{2, 3, 4\}$ variables, verifying every elemental Shannon inequality: monotonicity $I(X_i; X_i \mid X_{[n]\setminus\{i\}}) = H(X_{[n]}) - H(X_{[n]\setminus\{i\}}) \ge 0$ and submodularity $I(X_i; X_j \mid X_K) \ge 0$.
   - Exact **Farkas / conic decomposition certificates** proving linear information inequalities (chain rule, subadditivity, Han's inequality, **Shearer's Lemma** for $k$-regular covers of $[n]$, Loomis–Whitney projection volume inequalities) as exact nonnegative rational sums $\sum_\alpha \lambda_\alpha e_\alpha$ of elemental Shannon inequalities ($\lambda_\alpha \in \mathbb{Q}_{\ge 0}$).
   - Sharp **boundary witnesses** (exact discrete probability distributions with rational/dyadic probabilities where $H$ is exact rational in base 2, e.g. uniform on finite groups, linear subspaces over $\mathbb{F}_2$, Hamming/MDS codes!) achieving equality, plus negative controls that violate submodularity by $10^{-7}$ or break monotonicity.

2. **Exact Non-Shannon **Zhang–Yeung (1998)** Inequality & the $\Gamma_4^* \subsetneq \Gamma_4$ Gap:**
   - The celebrated **Vámos polymatroid** $h_{\text{Vámos}} \in \Gamma_4 \subset \mathbb{Q}^{15}$:
     - Certify **every** one of the `28` elemental Shannon inequalities holds with exact rational slack (`>= 0`) on $h_{\text{Vámos}}$ (so $h_{\text{Vámos}} \in \Gamma_4$).
     - Certify the exact **Zhang–Yeung non-Shannon inequality**
       $$2 I(C; D) \le I(A; B) + I(A; C, D) + 3 I(C; D \mid A) + I(C; D \mid B)$$
       (equivalently expanded explicitly as an exact integer linear form $\sum_{S \subseteq \{A,B,C,D\}} c_S H(S) \ge 0$ — verify the exact coefficients algebraically via the standard Copy Lemma construction over 5 variables $\{A,B,C,D,E\}$ where $E$ is a copy of $C,D$ over $A,B$ or exact 6-step elemental Shannon decomposition on the 5-variable extended polymatroid!).
     - **Prove BOTH directions with exact certificates:**
       1. A **5-variable Copy-Lemma conic certificate** (nonnegative rational weights on the elemental Shannon inequalities of $\Gamma_5$ plus exact copy equalities $H(A,B,E)=H(A,B,C)$, etc.) that **algebraically derives** the Zhang–Yeung inequality from Shannon + Copy Lemma! (Double-check exact formulation — e.g. Zhang–Yeung 1998 copy of $A,B$ over $C,D$ or copy of $X_5$ — verify exact algebraic identity $\text{LHS} - \text{RHS} = \sum \lambda_\alpha e_\alpha$ with ZERO residual!)
       2. Certify that $h_{\text{Vámos}} \in \Gamma_4$ **strictly violates** Zhang–Yeung (exact negative integer/rational value!), thereby giving a zero-float proof that $\overline{\Gamma_4^*} \subsetneq \Gamma_4$ (the Vámos polymatroid is non-entropic!).
     - Also certify Ingleton's inequality $I(A;B) \le I(A;B|C) + I(A;B|D) + I(C;D)$: show it holds for all linear/representable matroid distributions (explicit $\mathbb{F}_2$-linear subspace witnesses), fails on a **4-variable entropic nonlinear** distribution? (Wait: check mathematically! Ingleton holds for linear subspaces over fields and fails for explicit finite group / non-linear distributions — e.g. `2`-variable/symmetric group $S_4$ or `5`-element subgroup distribution, OR check Matúš / Mao–Hassibi exact 4-variable entropic counterexample — verify exact rational entropy or exact combinatorial subgroup index inequalities before claiming!).

3. **Exact Prefix-Free Coding (Kraft–McMillan) & Optimal Huffman / Dyadic Redundancy Certificates:**
   - Exact rational **Kraft–McMillan** certificates $\sum_i D^{-l_i} \le 1$ (cleared to exact integers $D^{L_{\max}} \ge \sum_i D^{L_{\max} - l_i}$), strict prefix-tree witness verification (every codeword is a unique leaf of a $D$-ary tree), and exact **Kraft impossibility witnesses** ($\sum D^{-l_i} > 1$ proving no uniquely decodable code exists).
   - Exact **Huffman optimality** certificates via sibling-property verification (ordered non-increasing tree weights, sibling pairs, minimal weighted path length $\sum p_i l_i$) + sharp dyadic equality $L^* = H_2(p)$ when $p_i = 2^{-k_i}$ and exact rational redundancy gap certificates when non-dyadic.
   - Exact **Ahlswede–Daykin / Fano / Data-Processing** inequality witnesses on exact rational Markov chains $X \to Y \to Z$: verify exact rational **total variation** ($\text{TV}$), **$\chi^2$-divergence** ($D_{\chi^2}(P\|Q) = \sum (p_i - q_i)^2 / q_i \in \mathbb{Q}$), and **squared Hellinger / $f$-divergence** Data-Processing contraction $D_{\chi^2}(P_Y \| Q_Y) \le D_{\chi^2}(P_X \| Q_X)$ via exact Cauchy–Schwarz / Jensen algebraic identities (zero logs, zero floats!), plus exact **exact-integer binary-entropy / log-2 bracket** certificates where rational bounds on $\ln(1+x)$ via alternating Taylor / Padé brackets prove exact KL-divergence & Pinsker inequality $D_{\mathrm{KL}}(P\|Q) \ge \frac{1}{2 \ln 2} \|P-Q\|_1^2$!

4. **Exact Zero-Error Capacity (Shannon Sandwich / Lovász $\vartheta$ Rational Dual) & DMC Symmetry Certificates:**
   - Exact **Shannon zero-error capacity** certificates on confusability graphs:
     - Independence number $\alpha(G)$ and clique cover number $\bar{\chi}(G)$ exact certificates (explicit independent set + explicit coloring of $\overline{G}$) proving exact $\Theta(G) = \alpha(G) = \bar{\chi}(G)$ for perfect graphs (e.g. $C_4, C_6, K_{m,n}$).
     - Exact **pentagon $C_5$** breakthrough witness: $\alpha(C_5) = 2$, explicit independent set of size `5` in strong product $C_5 \boxtimes C_5$ proving $\Theta(C_5) \ge \sqrt{5}$, AND an exact rational **Lovász umbrella / SDP dual** PSD certificate (exact rational $5 \times 5$ matrix $M$ with $M_{ii} = 1$, $M_{ij} = 0$ on non-edges, and exact rational Schur/LDL$^T$ certificate that $\lambda_{\max}(M) \le \sqrt{5}$ via exact quadratic polynomial / rational upper bound $t^2 = 5$ or exact $M \preceq \frac{5}{2}I$? Wait: $(t I - M) \succeq 0$ over $\mathbb{Q}(\sqrt{5})$ or exact rational outer bound $t = 2236068/1000000$ — even better: exact algebraic proof in $\mathbb{Q}[\sqrt{5}]$ via exact quadratic field $a + b\sqrt{5}$ LDL$^T$ proving $\sqrt{5} I - M \succeq 0$ with rank $2$, certifying $\Theta(C_5) = \sqrt{5}$ EXACTLY!).
   - Exact **finite-alphabet DMC (BSC / BEC / Z-channel)** exact algebraic optimality certificates (Kuhn–Tucker / Arimoto–Blahut dual optimality in $\mathbb{Q}$ for symmetric channels & exact rational-bracket dual bounds for asymmetric Z-channel!).

5. **Exact `binary64` Pitfall Control:**
   - Demonstrate an explicit ill-conditioned polymatroid / Kraft / $C_5$ SDP dual boundary case where naive `binary64` rounding misclassifies feasibility or Zhang–Yeung sign, whereas the exact-$\mathbb{Q}$ / $\mathbb{Q}(\sqrt{5})$ + C11 checked `__int128` verifier decides it with zero error.

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the isolated non-verifying `binary64` pitfall demo).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`, `math.isqrt`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5h-info-theory-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5H_INFO_THEORY_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact theorem/record counts, verified mathematical highlights (including any self-corrections), 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
