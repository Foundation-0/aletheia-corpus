You are an autonomous frontier-mathematics & causal-inference verification engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5r-causal-dag-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/causal-dag-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Structural Causal Model (SCM), d-Separation, Pearl do-Calculus, Back-Door/Front-Door Identification, Twin-SCM Non-Identifiability & Balke–Pearl IV LP-Bound Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering the exact graphical, probabilistic, and LP-duality foundations of Pearl causality:

1. **Exact DAG Acyclicity, d-Separation, Markov Factorization & Collider-Bias Certificates:**
   - Exact topological ordering witnesses certifying DAG acyclicity + exact cycle witnesses rejecting cyclic graphs.
   - Exact **d-separation & d-connection certificates**:
     - For claimed d-separation $X \perp_G Y \mid Z$, verify via exact ancestral-graph moralization (Lauritzen–Spiegelhalter moral graph separation!) AND explicit Bayes-ball active-trail exhaustion that ZERO active paths exist between $X$ and $Y$ given $Z$.
     - For claimed d-connection, verify an explicit **active trail witness** $(v_0, e_1, v_1, \dots, e_k, v_k)$ certifying every non-collider is $\notin Z$ and every collider has a certified directed path to $Z$!
   - Certify all `3` fundamental causal triples (**chain** $X \to M \to Y$, **fork** $X \leftarrow U \to Y$, **collider** $X \to C \leftarrow Y$) with exact rational joint probability tables $P \in \mathbb{Q}_{\ge 0}^{2^n}$ ($\sum P = 1$):
     - Certify exact rational Markov conditional independence $P(x, y \mid z) = P(x \mid z) P(y \mid z)$ on chain/fork when conditioning on $M$/$U$, AND exact **Berkson / collider bias** where marginally independent causes become strictly dependent ($P(X=1, Y=1 \mid C=1) \ne P(X=1 \mid C=1) P(Y=1 \mid C=1)$) once the collider $C$ (or a descendant of $C$) is conditioned on!

2. **Exact Simpson's Paradox & Back-Door vs M-Bias Adjustment Certificates:**
   - **Exact Simpson's Paradox Witness:** exact rational discrete SCM over $(Z, X, Y)$ where:
     - Unadjusted observational risk difference $P(Y=1 \mid X=1) - P(Y=1 \mid X=0) < 0$ (treatment looks harmful!),
     - Stratified within BOTH $Z=0$ and $Z=1$, $P(Y=1 \mid X=1, Z=z) - P(Y=1 \mid X=0, Z=z) > 0$,
     - Exact interventional causal effect $P(Y=1 \mid \operatorname{do}(X=1)) - P(Y=1 \mid \operatorname{do}(X=0)) = \sum_z P(Z=z)[P(Y=1 \mid X=1, Z=z) - P(Y=1 \mid X=0, Z=z)] > 0$ certified against exact mutilated-SCM simulation!
   - **Exact M-Bias (Butterfly Graph) Counterexample:** graph $U_1 \to X, U_1 \to M, U_2 \to M, U_2 \to Y, X \to Y$ where $M$ is a pre-treatment collider:
     - Certify that the empty set $\emptyset$ IS a valid back-door adjustment set giving exact $P(Y \mid \operatorname{do}(X)) = P(Y \mid X)$ (zero error against the mutilated SCM!),
     - Whereas adjusting for pre-treatment covariate $M$ **opens the $U_1 \to M \leftarrow U_2$ path** and produces a strictly biased non-zero discrepancy $\sum_m P(M=m) P(Y=1 \mid X=1, M=m) \ne P(Y=1 \mid \operatorname{do}(X=1))$!

3. **Exact Pearl Front-Door Identification & Do-Calculus 3-Rule Derivation Certificates:**
   - **Classic Smoking–Tar–Cancer Front-Door Graph** ($U \to X, U \to Y, X \to M \to Y$, unobserved confounder $U$):
     - Certify $X \to M \to Y$ satisfies all 3 front-door graphical conditions (intercepts all directed paths $X \to Y$, no unblocked back-door $X \to M$, $X$ blocks all back-door $M \to Y$),
     - Certify the exact **3-step do-calculus rule sequence** (Rule 2: $P(m \mid \operatorname{do}(x)) = P(m \mid x)$, Rule 2+3: $P(y \mid \operatorname{do}(m)) = \sum_{x'} P(y \mid m, x') P(x')$) by verifying every mutilated-graph d-separation ($G_{\overline{X}}$, $G_{\underline{X}}$, $G_{\overline{M}}$),
     - Certify on an explicit exact rational SCM with hidden confounder $U$ that the **front-door formula** $\sum_m P(m \mid x) \sum_{x'} P(y \mid m, x') P(x')$ equals the **true mutilated-SCM interventional distribution** $P_{\text{SCM}}(y \mid \operatorname{do}(x))$ with **0 residual**, even while naive $P(y \mid x)$ is severely confounded!
   - **Napkin Graph (`W -> Z -> X -> Y`, bidirected `W <-> X` & `W <-> Y`) Exact Identification Witness:** verify exact rational identification formula against mutilated SCM!

4. **Exact Non-Identifiability Certificates via Twin-SCM Witnesses (Bow-Arc & Counterfactual Bounds):**
   - **Bow-Arc Graph ($X \to Y$ with unobserved bidirected $X \leftrightarrow Y$):** construct **TWO** explicit exact rational SCMs ($\mathcal{M}_1, \mathcal{M}_2$) over $(U, X, Y)$ with **byte-for-byte IDENTICAL observational joint distribution** $P_{\mathcal{M}_1}(X, Y) = P_{\mathcal{M}_2}(X, Y)$ across all `4` cells, yet **strictly DIFFERENT causal effects** $\operatorname{ACE}(\mathcal{M}_1) \ne \operatorname{ACE}(\mathcal{M}_2)$ — giving a zero-float constructive proof of **causal non-identifiability**!
   - **Exact Manski No-Assumptions Bounds:** certify sharp exact rational interval $[L_{\text{Manski}}, U_{\text{Manski}}]$ on $P(Y=1 \mid \operatorname{do}(X=x))$ with explicit extremal twin-SCMs achieving BOTH endpoints identically!

5. **Exact Balke–Pearl Instrumental Variable (IV) Linear-Programming Sharp Bounds (`Z -> X -> Y`, `X <-> Y`):**
   - Represent the `16` deterministic response-function types $(r_X \in \{0,1,2,3\}, r_Y \in \{0,1,2,3\})$ as a `16`-variable exact rational probability simplex $q \in \Delta_{15} \cap \mathbb{Q}_{\ge 0}^{16}$ constrained by the `8` observational conditional probabilities $P(x, y \mid z)$ ($A q = b$, $q \ge 0$):
     - Certify BOTH the **primal achievable extremal SCMs** ($q_{\min}, q_{\max}$ matching $P(x, y \mid z)$ identically!) AND the **exact LP dual certificates** ($\lambda_{\min}, \lambda_{\max} \in \mathbb{Q}^8$ satisfying $A^\top \lambda_{\min} \le c$ with $\lambda_{\min}^\top b = c^\top q_{\min}$ and $A^\top \lambda_{\max} \ge c$ with $\lambda_{\max}^\top b = c^\top q_{\max}$ — **zero primal–dual gap**!) proving exact sharpness of the Balke–Pearl IV bounds on $\operatorname{ACE} = P(Y=1 \mid \operatorname{do}(X=1)) - P(Y=1 \mid \operatorname{do}(X=0))$!
     - Include **exact IV inequality falsification witnesses** (Pearl's instrumental inequalities $P(Y=0, X=0 \mid Z=0) + P(Y=1, X=0 \mid Z=1) \le 1$, etc.): construct an observational distribution $P(x, y \mid z)$ violating the IV polytope and certify **exact Farkas infeasibility** ($\mu^\top A \ge 0$ and $\mu^\top b < 0$), proving NO causal model with exclusion restriction $Z \to X \to Y, X \leftrightarrow Y$ can generate those data!

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in the repository.**
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (e.g., invalid back-door set, broken d-separation collider rule, mismatched twin-SCM marginals, non-optimal IV dual), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` causal theory, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5r-causal-dag-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5R_CAUSAL_DAG_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified causal/do-calculus/IV-LP highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
