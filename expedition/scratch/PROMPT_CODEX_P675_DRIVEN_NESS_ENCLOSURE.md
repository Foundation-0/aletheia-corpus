K-12 Orthogonal Exact-$\mathbb{Q}$ + Pure-`Init` Lean v4.36.0 Interposition Probe: **`P675` (`lixiviant-ai/palomar-sharp-concentration-tails` — Birth-Death Poisson-Scale Enclosure Cuts) × `LPI-15` Driven Non-Equilibrium Steady States (NESS) / `Foundation-0/bi0`**.

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p675_driven_ness_enclosure/`.

CONTEXT TO INSPECT FIRST (keep reads short <=80L):
1. Check `P675` entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (`rg -n -C 5 "P675"`).
2. Check any `LPI-15` / `bi0` notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`rg -n -C 5 "LPI-15"`).

SCIENTIFIC OBJECTIVE (EXACT $\mathbb{Z}/\mathbb{Q}$ ARITHMETIC ONLY — `int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s):
1. **Equilibrium Birth-Death Exact Rational Enclosure Cuts (`P675` Bare Operator):**
   - For a finite or truncated 1D birth-death chain on $\{0, 1, \dots, N\}$ with exact positive rational birth rates $\lambda_n \in \mathbb{Q}_{>0}$ and death rates $\mu_{n+1} \in \mathbb{Q}_{>0}$, detailed balance yields exact stationary weights $w_0 = 1$, $w_{n+1} = w_n \frac{\lambda_n}{\mu_{n+1}}$, $\pi_n = w_n / Z$.
   - Prove & verify exact rational **Chernoff / Poisson-scale tail enclosure cuts**: whenever the birth-death ratio satisfies $\frac{\lambda_n}{\mu_{n+1}} \le \frac{\alpha}{n+1}$ for all $n \ge m$ (sub-Poisson decay) or $\frac{\lambda_n}{\mu_{n+1}} \le r < 1$ (geometric envelope), verify exact closed-form rational upper & lower tail bounds on $\mathbb{P}_\pi(X \ge k)$ with ZERO floating-point rounding!
2. **Driven NESS Interposition (`LPI-15` — Adding Cycle Affinity $\mathcal{A} \neq 0$):**
   - Add a **driven non-equilibrium cycle edge** (e.g., reset/drive $N \to 0$ with rate $\gamma > 0$ and reverse $0 \to N$ with rate $\delta \ge 0$, breaking detailed balance whenever the Kolmogorov cycle product $\Delta_{\mathrm{cyc}} = \gamma \prod_{i=0}^{N-1} \lambda_i - \delta \prod_{i=1}^{N} \mu_i \neq 0$, with exact rational affinity ratio $e^{\mathcal{A}} = \frac{\gamma \prod \lambda_i}{\delta \prod \mu_i}$!).
   - Compute the **EXACT rational NESS stationary distribution $\pi^{\mathrm{NESS}}$** via exact Kirchhoff Matrix-Tree spanning-tree sums (AND independently verify $Q^\top \pi^{\mathrm{NESS}} = 0$ by exact `Fraction` linear algebra — zero shared code!).
   - **Test 1 (Sign & Monotonicity of Tail Shift under Drive $\gamma$):**
     - Exhibit an explicit exact-$\mathbb{Q}$ witness showing how **forward drive ($\gamma > 0, \delta = 0$, resetting high states $N \to 0$)** STRICTLY **compresses** the upper tail $\mathbb{P}_{\mathrm{NESS}}(X \ge k) < \mathbb{P}_{\mathrm{eq}}(X \ge k)$ (preserving & tightening `P675`'s upper enclosure cut!) while **reverse drive ($\delta > 0, \gamma = 0$, pumping $0 \to N$)** STRICTLY **breaks** `P675`'s equilibrium upper tail enclosure cut ($\mathbb{P}_{\mathrm{NESS}}(X \ge k) > \text{equilibrium upper cut}$)!
   - **Test 2 (Exact Rational NESS Flux-Modified Enclosure Bound):**
     - Derive & verify the **exact flux-balance identity** for any driven unicyclic birth-death chain: the net stationary current $J = \lambda_n \pi_n - \mu_{n+1} \pi_{n+1}$ is **exact constant across every bond $n = 0, \dots, N-1$**, giving the exact inhomogeneous recurrence
       $$\pi_{n+1} = \frac{\lambda_n}{\mu_{n+1}} \pi_n - \frac{J}{\mu_{n+1}}$$
       and therefore:
       - **$J > 0$ (forward current $0 \to \dots \to N \to 0$) $\implies \pi_{n+1}/\pi_n < \lambda_n / \mu_{n+1}$ EVERYWHERE** (strictly tighter than `P675` equilibrium Poisson-scale enclosure!),
       - **$J < 0$ (reverse current $0 \to N \to \dots \to 0$) $\implies \pi_{n+1}/\pi_n > \lambda_n / \mu_{n+1}$ EVERYWHERE** (exact algebraic obstruction breaking `P675`'s equilibrium enclosure!).
     - Test also a **non-unicyclic 2-cycle network** (e.g., 4-state ladder with two competing cycles) to test whether global monotonicity of $\pi_{n+1}/\pi_n$ vs $\lambda_n/\mu_{n+1}$ fails when local bond currents reverse sign (honest scope boundary / falsifier!).
3. **Pure-`Init` Lean v4.36.0 Formalization (`DrivenBirthDeathEnclosure.lean`):**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p675_driven_ness_enclosure/lean/` (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, pure `Init`, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`), prove **12–16 self-contained theorems** (`#print axioms []` for ALL theorems):
     - Exact constant-current flux balance $\lambda_n \pi_n - \mu_{n+1} \pi_{n+1} = J$,
     - Exact forward-current strict compression theorem ($J > 0 \implies \mu_{n+1} \pi_{n+1} < \lambda_n \pi_n$ and exact geometric/Poisson-scale tail dominance over equilibrium),
     - Exact reverse-current enclosure-break theorem ($J < 0 \implies \mu_{n+1} \pi_{n+1} > \lambda_n \pi_n$ + explicit rational counterexample breaking equilibrium upper cut),
     - Exact Kirchhoff 3-state & 4-state driven ring stationary identities + honest 2-cycle sign-reversal counterexample!
   - Build & verify under `flock /tmp/lean_build.lock`: `lake build` (RC=0) + `lake env "$HOME/.local/bin/leanchecker" --fresh DrivenBirthDeathEnclosure` (RC=0) + `#print axioms []` for ALL theorems.
4. **Python Verifier & Hygiene:**
   - Write `verify_p675_driven_ness.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s), emitting `P675_DRIVEN_NESS_CERT.json`.
   - Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming identical SHA-256 and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p675_driven_ness.py`, `lean/DrivenBirthDeathEnclosure.lean`, and `FINDINGS.md` (all MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p675_driven_ness_receipt.txt`.
