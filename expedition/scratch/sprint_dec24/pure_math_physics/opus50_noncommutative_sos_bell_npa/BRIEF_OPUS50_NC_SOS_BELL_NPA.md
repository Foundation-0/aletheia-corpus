ALETHEIA-SCOPE: pure-lean

# Research Brief: Exact-Rational Noncommutative Sum-of-Squares (NC-SOS / NPA Hierarchy) Certificates for Quantum Nonlocality, Contextuality, and Device-Independent Randomness

## 0. Scope & Mandate
Pure mathematics, noncommutative real algebraic geometry, operator algebras, and quantum foundations — CPU only (`CUDA_VISIBLE_DEVICES=""`).

Every single bound certified in this study must be a **zero-trust-surface, finite exact algebraic identity** in a quotient noncommutative $*$-algebra:
$$U \cdot \mathbf{1} - \mathcal{B} \;=\; \sum_{a,b} Q_{ab}\, \mathrm{red}(m_a^\dagger m_b)$$
where $Q = Q^\dagger \succeq 0$ is a positive semidefinite exact-rational Hermitian (or real symmetric) Gram matrix over $\mathbb{Q}$ (certified by exact rational $LDL^\top$ on the real symmetric $2m\times 2m$ Hermitian block embedding $\begin{pmatrix} Q_R & -Q_I \\ Q_I & Q_R \end{pmatrix} \succeq 0$ when $Q_I \neq 0$, or directly on $Q_R \succeq 0$ when real), and $\mathrm{red}(\cdot)$ is the exact canonical normal-form reduction modulo the algebra relations (projective or involutory measurements, outcome orthogonality, and spatial/contextual commutativity).

Because this is a finite algebraic identity with exact $Q \succeq 0$, **every** quantum state $|\psi\rangle$ and commuting projective observables in **any** Hilbert space of **any** (including infinite) dimension satisfies $\langle \psi | \mathcal{B} | \psi \rangle \le U$ unconditionally by Cauchy-Schwarz / operator positivity — with **zero** asymptotic lemmas and **zero** floating-point approximations.

Every upper bound $U$ must ALSO be paired with an explicit exact-rational finite-dimensional quantum lower-bound realization $(\rho, \{A_x\}, \{B_y\}, \dots)$ (using exact `Fraction` matrices — e.g., Pythagorean unit vectors / rational Bloch vectors or rational density operators — verified to satisfy Hermiticity, idempotency/involution, commutativity, $\rho \succeq 0$ via exact $LDL^\top$, $\mathrm{Tr}(\rho) = 1$, and exact expectation $L = \mathrm{Tr}(\rho \mathcal{B}) \le U$).

## 1. Environment & Hygiene Rules
- Working directory: current directory (`opus50_noncommutative_sos_bell_npa/`).
- **Untrusted SDP solver (generation ONLY):** `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""` (has `cvxpy`, `clarabel`, `scs`, `scipy`, `numpy`).
- **Trusted verifier & mutation suite (`verify_nc_sos_bell.py`, `mutate_nc_sos_bell.py`, `independent_recheck.py`):**
  - System `/usr/bin/python3` stdlib ONLY (`int`, `fractions.Fraction`, `json`, `hashlib`, `ast`, `sys`, `os`, `pathlib`, `re`, `collections`, `itertools`).
  - **ZERO** Python `float` literals or `float()` calls, **ZERO** `/` division operator (use `Fraction(a, b)` or `//`), **ZERO** `**` power operator on non-integers, **ZERO** bare `assert` statements.
  - Self-auditing AST check inside `verify_nc_sos_bell.py` enforcing all of the above on its own source.
  - Strict canonical JSON & rational parsing (reject duplicate keys, float literals, NaN/Inf, booleans as ints, non-lowest-terms rationals, negative zero, unknown/missing keys).
- **No scratch binaries left behind:** remove all `.npy`, `.npz`, `__pycache__` before sealing. Keep total `certificates/` size `< 4 MiB` so every certificate is portable and fast to verify in pure Python.
- **3x R4 Parity:** Run `verify_nc_sos_bell.py` and `mutate_nc_sos_bell.py` under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C` with `/usr/bin/python3 -I -B`, `-I -O -B`, and `-I -B -W error`. Require `rc == 0`, `0` bytes stderr, byte-identical stdout, recorded in `R4.json` and sealed in `SHA256SUMS`.

## 2. Prior-Art & Novelty Discipline (Mandatory First Step)
Before assigning ANY novelty tag, write `PRIOR_ART_NC_SOS_BELL.md` with exact literature checks (no guessing from memory; inspect exact arithmetic types — analytic closed form vs floating-point SeDuMi/MOSEK SDP vs published exact-rational SOS certificate):
- Default **`N0`** for every classical/known analytic or previously certified exact bound (CHSH, Mermin-3, Svetlichny-3, GYNI, Peres-Mermin, KCBS, Hardy, Elegance, Braunstein-Caves, tilted-CHSH analytic family).
- Tag **`N1_provisional`** ONLY if full-text/literature evidence confirms the published NPA bound at that hierarchy level is floating-point-only (e.g., SeDuMi/MOSEK numeric decimal) and we deliver the first standalone exact-rational zero-float NC-SOS algebraic certificate confirming it to high precision (or a new sharp rational parameter family if unrecorded in exact rational form).
- Tag **`N2_provisional`** ONLY if an exact-rational certificate strictly beats the best previously published exact/verified bound (and confirm carefully against Pál-Vértesi 2010, Navascués-Pironio-Acín 2008, Bamps-Pironio 2015, Tavakoli et al., Rosset et al., etc.). Conservative honesty beats overclaiming every time.

## 3. Target Certificate Portfolio (Aim for 16-22 Exact-Rational NC-SOS Certificates across 4 Families)

### Family A: Exact Sharp & Classical Bell / Contextuality Benchmarks
1. **`A01_CHSH`** (2-party, 2-setting, 2-outcome): tight rational NC-SOS bound within $10^{-10}$ of $2\sqrt{2}$ + exact rational 2-qubit Pythagorean realization matching to $10^{-8}$.
2. **`A02_tilted_CHSH_alpha_2_7`** ($\alpha = 2/7$, $\beta_{\text{tilted}} = \alpha A_0 + A_0 B_0 + A_0 B_1 + A_1 B_0 - A_1 B_1$): **EXACT SHARP RATIONAL** Tsirelson bound $\sqrt{8 + 2(2/7)^2} = \mathbf{20/7}$! Exact rational SOS (`gap = 0`) + exact rational 2-qubit realization achieving `20/7` exactly!
3. **`A03_tilted_CHSH_alpha_14_17`** ($\alpha = 14/17$): **EXACT SHARP RATIONAL** Tsirelson bound $\sqrt{8 + 2(14/17)^2} = \mathbf{52/17}$! Exact rational SOS (`gap = 0`) + exact rational 2-qubit realization achieving `52/17` exactly! (Documents the infinite Pythagorean rational self-testing family $\alpha = 2(u^2 - 2v^2)/(u^2 + 2v^2)$ or $a^2 + 4b^2 = 2c^2$!)
4. **`A04_Mermin3`** (3-party GHZ, $A_0 B_0 C_0 - A_0 B_1 C_1 - A_1 B_0 C_1 - A_1 B_1 C_0$): **EXACT SHARP RATIONAL** $\omega_Q = 4$ (`gap = 0`, vs $\omega_L = 2$) + exact rational 3-qubit GHZ realization!
5. **`A05_Svetlichny3`** (3-party genuine multipartite nonlocality): tight rational NC-SOS bound within $10^{-10}$ of $4\sqrt{2}$ + exact rational 3-qubit Pythagorean realization.
6. **`A06_GYNI_3party`** (`Guess Your Neighbor's Input`, Almeida et al. 2010): **EXACT SHARP RATIONAL** $\omega_Q = 1/4 = \omega_L$ (`gap = 0`) at NPA level `1+AB+AC+BC` proving zero quantum advantage algebraically + exact classical deterministic realization achieving `1/4`!
7. **`A07_Peres_Mermin`** (9-observable magic square contextuality): **EXACT SHARP RATIONAL** $\omega_Q = 6$ (`gap = 0`, vs $\omega_L = 4$) + exact rational 2-qubit Pauli realization!
8. **`A08_KCBS_pentagon`** (5-cycle exclusivity contextuality): tight rational NC-SOS bound within $10^{-10}$ of $\sqrt{5}$ + exact rational 3D qutrit realization.
9. **`A09_Elegance_Gisin`** (2-party 3x4 symmetric Bell inequality): tight rational NC-SOS bound within $10^{-10}$ of $4\sqrt{3}$ + exact rational 2-qubit realization.
10. **`A10_Hardy_paradox`** (2-party 2x2 Hardy probability under exact zero-constraint Lagrangian / penalty formulation or exact Hardy-Bell inequality): tight rational NC-SOS bound around $(5\sqrt{5}-11)/2 \approx 0.0901699437$ + exact rational 2-qubit realization.
11. **`A11_BC3_chained` & `A12_BC4_chained`** (Braunstein-Caves chained Bell inequalities $N=3, 4$): tight rational NC-SOS bounds around $3\sqrt{3}$ and $8\cos(\pi/8)$ + exact rational 2-qubit realizations.

### Family B: Frontier Deep NPA Non-Sharp Inequalities (High-Value Exact-Rational Certificates)
12. **`B01_I3322_L1AB` & `B02_I3322_L2` (and `B03_I3322_L2plus` if feasible within <4 MiB & fast pure-Python verification!)**:
    - Collins-Gisin $I_{3322}$ in standard projector form:
      $$I_{3322} = -A_1 - 2B_1 - B_2 + A_1 B_1 + A_1 B_2 + A_2 B_1 + A_2 B_2 - A_1 B_3 + A_2 B_3 - A_3 B_1 + A_3 B_2$$
      (verify sign/convention explicitly against Collins-Gisin 2004 and Pál-Vértesi 2010 so classical local bound $= 0$, 2-qubit $= 0.25$, infinite-dim limit $\approx 0.250875384514...$).
    - Produce exact-rational NC-SOS certificates at NPA level `1+AB` ($\le 0.2509397...$) AND NPA level `2` ($\le 0.25087556...$), AND test whether a symmetry-reduced or pruned `2+AAB+ABB` / `3` monomial basis tightens further to `< 0.25087545` while keeping pure-Python exact $LDL^\top$ verification fast (`< 15s` per cert)!
    - Pair with explicit exact-rational finite-dimensional quantum realizations (`d=2` achieving exact `1/4`, AND `d=3` rational-entry qutrit realization STRICTLY EXCEEDING `1/4` — proving $1/4 < L_{d=3} \le \omega_Q(I_{3322}) \le U_{\text{NPA-2}}$ with ZERO floats!!).
13. **`B04_CGLMP3_L1AB` & `B05_CGLMP3_L2`** (3-outcome Collins-Gisin-Linden-Massar-Popescu $I_3$, where classical bound $= 2$, maximally entangled qutrit $= (12+8\sqrt{3})/9 \approx 2.87293$, optimal non-maximally entangled qutrit $= 1 + \sqrt{11/3} \approx 2.9148542155$!):
    - Verify the exact orthogonal-projector $*$-algebra ($P_{a|x}^2 = P_{a|x}$, $P_{a|x} P_{a'|x} = 0$ for $a \neq a'$, $\sum_a P_{a|x} = \mathbf{1}$).
    - Certify exact-rational NC-SOS upper bounds at NPA `1+AB` and NPA `2`, sandwiched by an explicit exact-rational $d=3$ quantum realization exceeding `2.9148`!
14. **`B06_CGLMP4_L1AB` (and `B07_CGLMP4_L2` if fast/compact)**: 4-outcome $I_4$ (classical $= 2$, optimal ququart $\approx 2.972697$!), exact-rational NC-SOS upper bound + explicit exact-rational $d=4$ quantum realization exceeding `2.972`!
15. **`B08_I4422_L1AB` & `B09_I4422_L2`** (canonical Collins-Gisin 4-setting 2-outcome facet $I_{4422}$ — verify exact canonical coefficients from Collins-Gisin 2004 / Brunner-Gisin 2008 so classical bound is verified exhaustively over all $2^8 = 256$ deterministic strategies!). Exact-rational NC-SOS bounds + exact-rational quantum realization strictly beating the local bound!

### Family C: Device-Independent Quantum Randomness (Unconditional Exact-Rational Min-Entropy Bounds!)
16. **`C01_DI_randomness_CHSH_s5_2` ($S = 5/2$), `C02_DI_randomness_CHSH_s27_10` ($S = 27/10$), `C03_DI_randomness_CHSH_s14_5` ($S = 14/5$)**:
    - Introduce Eve's commuting projective measurement $E$ ($E^2 = E$, $[E, A_x] = [E, B_y] = 0$) and certify the exact-rational Lagrange-multiplier NC-SOS identity:
      $$U_{\text{guess}} \cdot \mathbf{1} - \bigl(P(A_0 = 0, E = 0) + P(A_0 = 1, E = 1)\bigr) - \lambda \bigl(\mathcal{B}_{\text{CHSH}} - s \cdot \mathbf{1}\bigr) \;=\; \mathbf{v}^\dagger Q \mathbf{v}$$
      with exact rational $\lambda \in \mathbb{Q}$ and $Q \succeq 0$!
    - Because $\langle \psi | \mathcal{B}_{\text{CHSH}} | \psi \rangle = s$ cancels the $\lambda$ term identically, this finite algebraic identity is an **unconditional, device-independent, zero-float cryptographic proof** that NO quantum eavesdropper in ANY Hilbert space can guess Alice's outcome with probability exceeding $U_{\text{guess}}$, certifying $H_{\min}(A_0 | E) \ge -\log_2(U_{\text{guess}})$! Compare against the exact analytical Pironio et al. (2010) / Masanes-Pironio-Acín (2011) curve $P_{\text{guess}}(s) = \frac{1}{2} + \frac{1}{2}\sqrt{2 - s^2/4}$ (note: at $s = 14/5 = 2.8$, $2 - s^2/4 = 2 - 49/25 = 1/25 = (1/5)^2$, so $P_{\text{guess}}(14/5) = \mathbf{3/5}$ **EXACTLY RATIONAL**!! Check: $2 - (14/5)^2/4 = 2 - 196/100 = 4/100 = (1/5)^2 \implies P_{\text{guess}} = 1/2 + 1/10 = \mathbf{3/5}$!! Try $s = 12/5$: $2 - 36/25 = 14/25$; try $s = 28/13$: $2 - 196/169 = 142/169$; try Pythagorean $(s/2)^2 + t^2 = 2$: e.g., $s/2 = 7/5, t = 1/5 \implies s = \mathbf{14/5}, P_{\text{guess}} = \mathbf{3/5}$ EXACTLY! And $s/2 = 41/29, t = 1/29 \implies s = \mathbf{82/29}, P_{\text{guess}} = \mathbf{15/29}$ EXACTLY! And $s/2 = 23/17, t = 7/17 \implies s = \mathbf{46/17}, P_{\text{guess}} = \mathbf{12/17}$ EXACTLY! Certify exact-rational SHARP zero-gap DI-randomness SOS proofs at $s = 46/17$ ($P_{\text{guess}} = 12/17$), $s = 14/5$ ($P_{\text{guess}} = 3/5$), and $s = 82/29$ ($P_{\text{guess}} = 15/29$)!!).

## 4. Required Deliverables & Verification Suite
1. `PRIOR_ART_NC_SOS_BELL.md`: Exact literature ledger with arithmetic types and conservative `N0`/`N1_provisional`/`N2_provisional` tagging.
2. `generate_nc_sos_bell.py`: Untrusted SDP generator + exact rational rounding / kernel-projected snapping (runs in `$HOME/.venvs/aletheia-gpu`, `CUDA_VISIBLE_DEVICES=""`).
3. `verify_nc_sos_bell.py`: Pure-stdlib zero-float self-auditing verifier checking:
   - Self-AST audit (zero floats, zero `/`, zero `assert`, strict allowlist imports).
   - Strict JSON & canonical rational parser.
   - Classical local bound exhaustive verification (over all deterministic assignments, for every Bell/contextuality inequality).
   - Exact noncommutative $*$-algebra reduction & exact polynomial identity residual `== 0` for every canonical word.
   - Exact Hermitian/symmetric Gram PSD via exact rational $LDL^\top$ (zero pivot forces zero row).
   - Exact finite-dimensional rational quantum realization check (Hermiticity, idempotency/involution, outcome completeness/orthogonality, inter-party/contextual commutativity, $\rho \succeq 0$, $\mathrm{Tr}(\rho) = 1$, exact expectation $L \le U$, and for DI-randomness, exact CHSH score $= s$ and exact guessing probability $= L_{\text{guess}} \le U_{\text{guess}}$).
   - Exact claim match + SHA-256 digest of reduced certificate data.
4. `mutate_nc_sos_bell.py`: Comprehensive adversarial mutation suite (`>= 200` mutants across `>= 40` distinct failure classes) achieving `100%` kill rate, `0` survivors, `0` crashes.
5. `independent_recheck.py`: Zero-shared-code independent verifier recomputing algebra reduction, reversed-order exact $LDL^\top$, polynomial residuals, and realization expectations from scratch.
6. `run_r4.sh` + `verification_report.json` + `mutation_report.json` + `independent_recheck_report.json` + `R4.json` + `SHA256SUMS`.
7. `OPUS50_NC_SOS_BELL_NPA_REPORT.md`: Complete, honest research report detailing every certificate (exact fraction, decimal, classical bound, quantum realization $L$, gap, monomial basis size, Gram rank, verification time, novelty tag, and honest caveats).
