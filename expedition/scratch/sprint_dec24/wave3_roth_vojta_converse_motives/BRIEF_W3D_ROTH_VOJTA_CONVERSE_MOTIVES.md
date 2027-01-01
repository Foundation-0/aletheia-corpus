# Wave 3D Brief — Exact Stepanov-Wronskian Effective Roth/Vojta & Elliptic-Motive Converse Continuation Engine (`RothVojtaConverseMotivesEngine.lean`)

**Role:** Pure-Mathematics Frontier Formalisation & Adversarial Verification Specialist (`profiles/mathematician.md` + `profiles/lean-prover.md`).
**Output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_roth_vojta_converse_motives` (create if absent).

## Scientific Mission (Completing the 8-Item Stepanov/Motives Spine)
We have already verified and shipped:
- `Foundation-0/math0#624` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_stepanov_over_weil_astra/StepanovOverWeilEngine.lean`): full Mason–Stothers polynomial `abc`, full Polynomial FLT ($n \ge 3$), exact rational Stepanov linear kernel existence ($N < M$), 9 axiom-free curve certificates (`E_5 mod p` & genus-2 quintics), and exact Stepanov-vs-Diagonal-Weil separation (`noCancellation` + `coerciveTrap`).
- `Foundation-0/math0#623` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/HerbertBSDBenchmarkE5.lean`): 213-theorem formalisation of $E_5 : y^2 = x^3 - 25x$ (CM by $\mathbb{Z}[i]$, exact regulator/height/Mellin bounds, T4 odd-rank $A(t) \ge 0$ obstruction).
- `[REDACTED_SECRET:private_org_ref]#75` (`StepanovShtukaSkolemMotivesBridge.lean`): 86-theorem Stepanov-Shtuka-Skolem bridge.
- `[REDACTED_SECRET:private_org_ref]#76` (`DilationDefectCoercivityUnification.lean`): 63-theorem dilation-defect coercivity unification.

Your mission is to build the missing **Wave 3D Capstone**: a standalone, 100% axiom-free / standard-axioms-only Lean `4.37.1` formalisation (`import Init` or `import Std` only — NO Mathlib dependency so it builds standalone with `lean -o` and verifies with `leanchecker --fresh` in seconds!), paired with dual zero-shared-code R4 exact-rational verifiers and a deep `SOP-27` monograph covering:

### Pillar A — Exact Stepanov-Wronskian Effective Roth / Subspace / Vojta Height-Defect Core (Function-Field & Exact Algebraic Spine)
1. **Exact Polynomial Wronskian & Linear Independence Criterion over $\mathbb{Q}$:**
   - Formalise exact `QPoly` (`List Rat` or `Array Rat`, normalized, zero-shared-code or cleanly self-contained) with formal derivative $D$, $k$-th derivative $D^k$, and the $2 \times 2$ and $3 \times 3$ Wronskian determinants $W(f, g) = f g' - f' g$ and $W(f, g, h)$.
   - Prove **exact Wronskian Vanishing / Non-Vanishing & Order-Drop Lemma**: if $W(f, g) \neq 0$, then $f, g$ are linearly independent over $\mathbb{Q}$ AND for any common valuation / vanishing order $v_P$, $\operatorname{ord}_P(W(f,g)) \ge \operatorname{ord}_P(f) + \operatorname{ord}_P(g) - 1$ (and exact degree bound $\deg W(f,g) \le \deg f + \deg g - 1$).
2. **Effective Function-Field Liouville–Thue–Siegel–Roth / Subspace Height-Defect Theorem (Stepanov Auxiliary-Section Route):**
   - Formalise the exact Stepanov auxiliary polynomial degree-counting / vanishing-index inequality: given an algebraic relation $P(x, y) = 0$ (e.g. quadratic/cubic algebraic function $y$ over $\mathbb{Q}(t)$) and rational approximant $p/q$, prove the **explicit effective height-defect bound** relating vanishing order $m = \operatorname{ord}(p - q y)$ to $\deg p, \deg q$ and the explicit Wronskian / ramification defect (showing *precisely* why Stepanov's auxiliary polynomial yields an **effective** constant over $\mathbb{Q}(t)$ while Roth's classical number-field compactness step loses effectivity, and pinpointing the exact height-defect bridge to Vojta's inequality and Mordell's finiteness bound for curves!).
3. **Exact Dilation-Defect Coercivity Bridge (`definition#76` × `math0#624`):**
   - Prove the exact algebraic bridge expressing the ramification/Vojta defect term $\delta = \deg(\mathrm{rad}) - \text{ramification}$ as an exact coercive non-negative defect functional matching the `P1 + P2 + P4` framework of `definition#76` and `math0#624`, plus concrete axiom-free certified witness curves / rational approximations checked inside Lean.

### Pillar B — Exact Algebraic Converse-Theorem & Twisted-Functional-Equation Continuation Core for Elliptic Motives $E/\mathbb{Q}$ (Bridged to $E_5$ in `math0#623`)
1. **Exact Finite-Field / CM $\mathbb{Z}[i]$ Hecke-Twist Structure for $E_5 : y^2 = x^3 - 25x$:**
   - Formalise the exact Gaussian integer ring $\mathbb{Z}[i]$ (`GaussInt`), norm $N(a+bi) = a^2 + b^2$, primary normalization modulo $(2+2i)$, and exact Frobenius trace formula $a_p(E_5) = -2 a$ for primes $p \equiv 1 \pmod 4$ with $p = a^2 + b^2$ (and $a_p(E_5) = 0$ for $p \equiv 3 \pmod 4$, supersingular primes!).
   - Certify exact $a_p(E_5)$ and quadratic twist signs $\chi_D(p) a_p(E_5)$ for explicit good primes $p \in \{3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ and quadratic twists $D$, proving exact Euler-factor functional-equation symmetry and root-number parity forcing $w(E_5 \otimes \chi_D) \in \{+1, -1\}$!
2. **Exact Finite-Dimensional Weil Converse Orthogonality & Continuation Barrier:**
   - Formalise the exact finite algebraic core of Weil's Converse Theorem: twisting a finite Dirichlet polynomial / Hecke eigenform coefficient sequence by a complete family of Dirichlet characters modulo $q$ recovers the exact residue-class projection (finite character orthogonality identity $\sum_{\chi} \chi(a)\bar{\chi}(b) = \varphi(q)\delta_{a,b}$ for explicit coprime moduli $q \in \{3, 4, 5, 7, 8, 12\}$ proved in Lean!).
   - Formalise the exact **Analytic-Continuation-Over-The-Line Coercivity Obstruction**: isolate cleanly (with zero overclaiming — Law 4!) the exact gap between (i) twisted functional-equation automorphy (finite algebraic + Mellin/Weil converse) and (ii) zero-free vertical strips $\operatorname{Re}(s) > 1/2$ ("continuing over the line" for $L(E, s)$), proving an explicit exact algebraic positivity / sign-change witness showing why a single untwisted Mellin sign-positivity test (`math0#623` T4) cannot force zero-freeness without the global twisted / Stepanov multiplicity input.

## Hard Technical & Verification Requirements (ZERO EXCEPTIONS)
1. **Lean `4.37.1` Standalone Compilation + Kernel Verification:**
   - Write `RothVojtaConverseMotivesEngine.lean` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_roth_vojta_converse_motives/`.
   - **CRITICAL HOST RULE:** NEVER run `leanchecker --help` or `leanchecker -h` (triggers a 17.7 GiB OOM bug in Lean `4.37.1`!).
   - ALWAYS compile and kernel-check wrapped via `host_resource_guard.py`:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean -o RothVojtaConverseMotivesEngine.olean RothVojtaConverseMotivesEngine.lean
     LEAN_PATH="." python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh RothVojtaConverseMotivesEngine
     ```
   - Require: `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom `axiom`s (`#print axioms` on all flagship theorems showing only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` or `[]`).
2. **Dual Zero-Shared-Code R4 Exact Verifiers:**
   - Write `verify_roth_vojta_converse.py` AND an independent `independent_oracle_roth_vojta.py` (ZERO shared helper code, ZERO bare `assert` statements, ZERO float literals — exact `int` & `fractions.Fraction` only!).
   - Must test both positive certificates (Wronskian non-vanishing, effective Roth/Vojta defect bounds, $E_5$ CM $\mathbb{Z}[i]$ traces up to $p \le 200$, quadratic-twist root numbers, exact Dirichlet character orthogonality) AND explicit adversarial kill tests (linearly dependent polynomials with $W \equiv 0$, supersingular $p \equiv 3 \pmod 4$, bad primes $p \in \{2, 5\}$, non-primary Gaussian splits, false positivity trap).
   - Verify 3-mode R4 byte-identical stdout parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH verifiers!
3. **Monograph + `SOP-27` Recursive Why-Peel (T1–T4) + `FINDINGS.md` + `SHA256SUMS.txt`:**
   - Write `ROTH_VOJTA_CONVERSE_MOTIVES_MONOGRAPH.md` with honest Law 4 novelty/scope tags (`N0`/`N1`/`N2`), zero overclaims (explicitly distinguish proved finite/function-field/CM algebraic theorems from open unconditional number-field Roth/Mordell/Vojta/GRH), and a full `SOP-27` T1–T4 peel.
   - Write compact `FINDINGS.md` (`<=30` lines: exact claim, verbatim theorem names/counts/formulas, falsifier/kill results, bare operator form, `file:line` pointers).
   - Seal `SHA256SUMS.txt` over all deliverables and verify `sha256sum -c SHA256SUMS.txt` passes `100%`.
4. **Clean Swarm Completion:**
   - Do NOT commit or push to GitHub (a dedicated packager handles PR publishing).
   - In your final turn, post a compact `<=8`-line (`<=1,500 B`) `[done]` message to `@coordinator` with `FINDINGS.md` path + SHA-256, Lean theorem count + `leanchecker --fresh RC=0`, R4 3-mode stdout hashes, and `SHA256SUMS.txt` SHA-256, AND call `swarm_wait` in the same response.
