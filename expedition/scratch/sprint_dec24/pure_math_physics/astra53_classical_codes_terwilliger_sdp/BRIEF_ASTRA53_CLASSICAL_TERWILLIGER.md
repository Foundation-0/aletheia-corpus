# Exact-Rational Terwilliger-Algebra SDP & Delsarte LP Certificates for Classical Codes ($A_q(n,d)$ and Constant-Weight $A(n,d,w)$)

## Mission
Build a zero-trust-surface, pure-stdlib, exact-rational (`int`/`fractions.Fraction`, ZERO `float` in verification) certificate suite for **classical error-correcting code upper bounds** across:
1. **Binary Hamming codes $A(n, d)$** via **Schrijver's 2005 Terwilliger-algebra block-diagonalized SDP** (strictly beating Delsarte's LP bound!) AND exact Delsarte LP / sharp equality benchmarks;
2. **Constant-weight binary codes $A(n, d, w)$** (Johnson scheme $J(n, w)$) via **Schrijver's Johnson-scheme Terwilliger-algebra SDP** (strictly beating Delsarte's Johnson LP!) + sharp Steiner-system equality witnesses ($S(5,8,24)$, $S(4,7,23)$, $S(3,6,22)$, etc.);
3. **Non-binary codes $A_q(n, d)$ ($q \in \{3, 4\}$)** via **Gijswijt–Schrijver–Tanaka (2006) non-binary Terwilliger-algebra SDP** + exact Krawtchouk LP;
4. **Frontier Open-Gap Probe (Brouwer Tables):** Probe open gaps in Brouwer's classical code tables (binary $A(n,d)$, constant-weight $A(n,d,w)$, ternary $A_3(n,d)$, quaternary $A_4(n,d)$) using strengthened Terwilliger / split-Terwilliger / symmetry-reduced exact duals (or 4-point SDP / linear-inequality cuts on triple distribution $x_{i,j,t}$) to test whether any open upper bound can be strictly tightened with a 100% exact-rational machine-checkable proof (`N1` ONLY if genuinely beating all known published bounds after checking Brouwer / Schrijver / Gijswijt–Mittelmann–Schrijver / Litjens–Polak–Schrijver / Polak 2019–2026!).

Working directory:
`OUT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra53_classical_codes_terwilliger_sdp`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.
You may use NumPy/SciPy/CVXPY/SCS/CLARABEL/HIGHS (via `$HOME/.venvs/aletheia-gpu/bin/python3` if needed, CPU-only) STRICTLY in the **offline generator** (`generate_classical_terwilliger.py`) to solve numerical SDPs and rationally round dual variables, then certify EVERY certificate using a **pure Python stdlib zero-float verifier** (`verify_classical_terwilliger.py`)!
Do NOT push to GitHub or Hugging Face.

## Mathematical Architecture (Zero Trust Surface)
Every certificate must be verifiable from first principles by `verify_classical_terwilliger.py` using ONLY Python standard library (`int`, `fractions.Fraction`, `math`, `json`, `hashlib` — ZERO `float`, ZERO `numpy`, ZERO `scipy`, ZERO bare `assert`s):

### 1. Exact Binary Hamming Terwilliger Algebra ($\mathcal{T}_2(n)$)
- For a binary code $C \subseteq \{0,1\}^n$ of minimum distance $d$, define the normalized triple distribution $x_{i,j,t}$ for admissible integer triples $(i,j,t)$ with $0 \le t \le i,j \le n$ and $i+j-t \le n$ (counting pairs $(u,v) \in C^2$ relative to $w \in C$ with $d(w,u)=i, d(w,v)=j, d(u,v)=i+j-2t$, with $x_{0,0,0}=1$, $x_{i,j,t} \ge 0$, symmetry under $S_3$ permutations of the three pairwise distances $(i,j,i+j-2t)$ — i.e., $x_{i,j,t} = x_{i',j',t'}$ whenever $\{i,j,i+j-2t\}=\{i',j',i'+j'-2t'\}$ as multisets! — and $x_{i,j,t} = 0$ whenever any nonzero distance is $< d$).
- **Exact Block Diagonalization (Schrijver 2005, Theorem 1 & 2):**
  For each $k \in \{0, 1, \dots, \lfloor n/2 \rfloor\}$, define exact rational block matrices $M_k(x)$ and $M'_k(x)$ indexed by $i, j \in \{k, k+1, \dots, n-k\}$ with explicit exact Hahn/Eberlein-style binomial entries $\beta_{i,j,k}^t = \sum_{u=0}^n (-1)^{u-t} \binom{u}{t} \binom{n-2k}{u-k} \binom{n-k-u}{i-u} \binom{n-k-u}{j-u}$ (verify exact normalization & convention carefully — test on explicit finite codes like $H_7$, $G_{23}$, $G_{24}$, Nordstrom–Robinson $A(16,6)=256$ so every primal code produces PSD matrices $M_k(x) \succeq 0$ AND $M'_k(x) \succeq 0$ with exact rational entries!).
  - Recall: for any code $C$, the matrices $B_k(x) = (\sum_t \beta_{i,j,k}^t x_{i,j,t})$ and $B'_k(x) = (\sum_t \beta_{i,j,k}^t (x_{i,0,0}\delta_{i,j}\text{-term} - x_{i,j,t}))$ — derive and verify BOTH the exact Schrijver 2005 positive-semidefinite conditions ($M_k \succeq 0$ and $M'_k \succeq 0$, i.e., for $x$ and for $x_{\text{pair}} - x$!) AND check them explicitly on concrete codes so there is ZERO possibility of a sign or binomial-factor error!
- **Dual Certificate Verification:**
  For a dual certificate proving $A(n, d) \le U$ (or $\lfloor B \rfloor = U$ with $B < U+1$):
  1. Check EVERY dual PSD block $Y_k \succeq 0$, $Y'_k \succeq 0$ via **exact rational pivoted $LDL^\top$** (checking exact symmetry, every pivot $d_i \ge 0$, every zero pivot has an identically zero remaining Schur row/column — zero rank cheating!).
  2. Check exact dual affine inequality for EVERY admissible nonzero triple orbit $(i, j, t)$ (with all distances in $\{0\} \cup \{d, \dots, n\}$):
     the combined dual coefficient (from Krawtchouk / $S_3$ symmetry multipliers + $\text{tr}(Y_k \partial M_k/\partial x_\omega) + \text{tr}(Y'_k \partial M'_k/\partial x_\omega)$) is **$\ge 1$** (for pair variables $x_{i,0,0}$ contributing to $|C| = 1 + \sum_{i \ge d} x_{i,0,0}$) and **$\ge 0$** for all other triple orbits!
  3. Check the dual constant term $B = 1 + \dots < U + 1$ (or $= U$ for sharp bounds), proving $|C| \le B \Rightarrow |C| \le \lfloor B \rfloor = U$!

### 2. Exact Johnson-Scheme Constant-Weight Terwilliger Algebra ($A(n, d, w)$)
- For $C \subseteq \binom{[n]}{w}$ of minimum distance $d = 2\delta$:
  - Implement Schrijver's 2005 Section 5 exact block-diagonalization for the Johnson scheme Terwilliger algebra (or exact dual SDP on $M_{a,b}(x) \succeq 0$ and $M'_{a,b}(x) \succeq 0$ indexed by triple intersection profiles!) — verify primal PSD on concrete optimal constant-weight codes (e.g., $S(5,8,24)$ with $|C|=759$, $S(4,7,23)$ with $|C|=253$, $S(3,6,22)$ with $|C|=77$, $A(10,4,4)=30$, $A(12,6,4)=9$, etc.) before generating ANY dual certificate!

### 3. Exact Non-Binary Hamming Terwilliger Algebra ($A_q(n, d)$, $q \in \{3, 4\}$)
- Implement Gijswijt–Schrijver–Tanaka (2006) exact block-diagonalization for $q \ge 3$ (indexed by $(a, k)$ with $0 \le a \le k \le n - a$ and exact rational matrices $M_{a,k}(x) \succeq 0$, $M'_{a,k}(x) \succeq 0$) — verify primal PSD on concrete ternary/quaternary codes (e.g., ternary Golay $A_3(11, 5)=729$, $A_3(12, 6)=729$, hexacode $A_4(6, 4)=64$, $A_3(6, 3)=38$, etc.) before certifying dual bounds!

## Target Portfolio (Aim for `>= 20` Exact-Rational Certificates, Zero Float)
Include a strong, cleanly verified portfolio spanning ALL THREE families:
1. **Binary Hamming $A(n, d)$ — Sharp Benchmarks + Classic Schrijver SDP Beats-Delsarte-LP Certs:**
   - Sharp exact benchmarks with explicit witness codes: e.g. $A(7,3)=16$ (Hamming), $A(16,6)=256$ (Nordstrom–Robinson, sharp via LP/SDP!), $A(23,7)=4096$ (Golay $G_{23}$), $A(24,8)=4096$ (Golay $G_{24}$), $A(12,6)=24$ (Hadamard).
   - **Schrijver Terwilliger SDP strictly beating Delsarte LP** (exact rational certificates!):
     - $A(17, 6) \le 36$ (beats Delsarte LP $37$! Check if $36$ vs $37$ holds at $n=17, d=6$ — actually recall $A(17, 6) \le 366$ vs $A(17, 8) \le 36$! **VERIFY EVERY PARAMETER FROM SCRATCH — DO NOT RELY ON MEMORY!** Specifically compute BOTH the exact Delsarte LP bound AND the exact Terwilliger SDP bound for EVERY $(n, d)$ in your script and report the exact gap $\text{LP} \to \text{SDP}$!).
     - Strongest classical Schrijver SDP strictly-beating-LP cases for binary $A(n, d)$ across $d \in \{4, 6, 8, 10\}$ and $n \in [10, 24]$ (for instance $A(17, 8) \le 36$, $A(18, 8) \le 72$, $A(19, 8) \le 142$, $A(20, 8) \le 274$, $A(18, 6) \le 673$ / $A(19, 6)$ / $A(21, 10) \le 42$ / $A(22, 10) \le 69$ / $A(23, 10) \le 118$, etc. — compute exact LP vs exact SDP directly!).
2. **Constant-Weight Codes $A(n, d, w)$ — Sharp Steiner Benchmarks + Terwilliger SDP Strictly Beating Johnson Delsarte LP:**
   - Sharp Steiner witnesses: $A(22, 6, 6)=77$, $A(23, 6, 7)=253$, $A(24, 6, 8)=759$, $A(11, 4, 4)=35$ or $A(10, 4, 4)=30$ etc.
   - Terwilliger SDP beating Johnson LP on classic open/tight constant-weight parameters (e.g., $d=6$ or $d=8$ for $n \in [12, 22]$ — compute exact Johnson Delsarte LP vs exact Johnson Terwilliger SDP directly!).
3. **Non-Binary Codes $A_q(n, d)$ ($q=3, 4$) — Sharp Benchmarks + GST Terwilliger SDP Strictly Beating $q$-ary Delsarte LP:**
   - Sharp witnesses: ternary Golay $A_3(11, 5)=729$, $A_3(12, 6)=729$, quaternary hexacode $A_4(6, 4)=64$.
   - GST Terwilliger SDP strictly beating $q$-ary Delsarte LP (e.g., $A_3(7, 4)$, $A_3(8, 4)$, $A_3(9, 4)$, $A_3(10, 5)$, $A_3(11, 6)$, $A_4(7, 4)$, $A_4(8, 5)$, $A_4(9, 5)$, $A_4(10, 6)$ — compute exact LP vs exact GST SDP directly!).
4. **Frontier Open-Gap Probe (`N1` Attempt — Honest Law-4 Reporting):**
   - Explicitly test whether adding **4-point / split-Terwilliger / integrality-strengthened / exact linear cuts** on top of the Terwilliger SDP closes or tightens any currently open Brouwer gap (e.g., small $A_3(n,d)$, $A_4(n,d)$, $A(n,d,w)$, or $A(n,d)$ where the known SDP ceiling is within $\epsilon < 1$ of an integer!).
   - **Honest Law 4:** Tag every previously published bound **`N0`** (citing exact paper: Delsarte 1973, Schrijver 2005, Gijswijt–Schrijver–Tanaka 2006, Gijswijt–Mittelmann–Schrijver 2012, Litjens–Polak–Schrijver 2017, Polak 2019, Brouwer tables). Tag **`N1_provisional`** ONLY if an exact rational certificate strictly beats the best published upper bound AND passes full prior-art verification.

## Required Hardening & Zero-Trust Deliverables (Learn from All Prior Blinded Audits!)
Apply ALL lessons learned from previous blinded audits right from the start so our package is spotless:
1. **Strict Input Parser (`verify_classical_terwilliger.py`):**
   - Reject duplicate JSON keys (`object_pairs_hook`), reject `NaN`/`Infinity`, reject float literals in JSON (`parse_float` raises!), reject booleans where ints are expected (`isinstance(x, bool)`), use `re.fullmatch` (NEVER `re.match` with `$`!) on all rational strings & IDs, reject `-0`, reject unpaired UTF-16 surrogates, guard `sys.set_int_max_str_digits`, enforce complete exact coverage of every admissible orbit (never skip orbits), enforce exact matrix symmetry + complete zero-pivot Schur row/column check, enforce manifest/inventory & statement binding (cannot swap a certificate's ID/bound/statement silently!), ZERO bare `assert`s, ZERO `float`s anywhere in the verifier!
2. **Independent Zero-Shared-Code Recheck (`independent_recheck.py`):**
   - Build a second, completely independent verifier (zero imports from `verify_classical_terwilliger.py`) that verifies primal code witnesses AND recomputes dual SDP/LP proofs from scratch for ALL certificates (NO model-count skip cutoff!), closing all file handles (`with open(...)` everywhere -> `0` `ResourceWarning`s under `-W error`!).
3. **Comprehensive Mutation Harness (`mutate_classical_terwilliger.py`):**
   - `>= 200` targeted mutations (semantic: bump bound, negate/flip a PSD pivot, corrupt a coupled zero-pivot Schur row, perturb an orbit slack below 0/1, drop an orbit, tamper a witness codeword distance, inject `-0\n`, inject duplicate JSON key, inject bool-as-int, inject float literal, swap certificate IDs, tamper manifest digest) -> target **`100%` kill rate, `0` survivors**!
4. **`3x R4` Parity (`run_r4.py` -> `R4.json`):**
   - Verify `verify_classical_terwilliger.py`, `independent_recheck.py`, AND `mutate_classical_terwilliger.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> exit `0`, `0` stderr bytes, byte-identical stdout per script!
5. **Deliverables in `OUT`:**
   - `ASTRA53_CLASSICAL_TERWILLIGER_REPORT.md` (clear summary table of every certificate: ID, scheme, parameters, exact Delsarte LP bound, exact Terwilliger SDP rational bound, implied integer bound $\lfloor B \rfloor$, LP-to-SDP improvement, sharpness witness if sharp, number of PSD blocks/pivots, min rational slack, novelty tag `N0`/`N1_provisional`, prior-art citation, plus frontier open-gap probe results).
   - `PRIOR_ART_CLASSICAL_CODES.md`
   - `generate_classical_terwilliger.py`, `verify_classical_terwilliger.py`, `independent_recheck.py`, `mutate_classical_terwilliger.py`, `run_r4.py`
   - `certificates/` (exact rational JSON certificates)
   - `verification_report.json`, `independent_recheck_report.json`, `mutation_report.json`, `R4.json`, `SHA256SUMS` (verified via `sha256sum -c SHA256SUMS`).
