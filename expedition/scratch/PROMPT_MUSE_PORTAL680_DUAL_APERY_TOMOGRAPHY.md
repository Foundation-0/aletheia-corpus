You are an independent mathematical researcher running an exact-Z/Q tomography and cross-pillar operator check on newly ingested **Portal 680** (`2612.09118` — Dual Apéry deformation $P_p(n + \epsilon) \equiv [y^n] A(y) U(y)^\epsilon \pmod{p^3}$ and $(q \frac{d}{dq})^3$ Picard–Fuchs factorization).

FIRST: Read the exact `Portal 680` section at the tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (use `rg -n "Portal 680|2612.09118"` and read its lines cleanly) AND check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_p3109_neighbors/P3109_NEIGHBORS_SUMMARY.md` to extract the exact mathematical objects without guessing!

HYGIENE RULES:
- ZERO bare `assert`s in Python (use explicit checks / `RuntimeError`).
- ZERO floats anywhere — exact `int` / `fractions.Fraction` / modular arithmetic ONLY.
- ZERO absolute host paths (`[REDACTED_SECRET:unix_home_path]`) in output JSON/MD/receipt files.
- Clean hidden dotfiles (`.agents .aws .claude .cursor .eden .envrc .gemini .hg .husky .mcp.json .muse .sl __pycache__`) from CWD before exiting.

EXACT TOMOGRAPHY SCRIPT (`verify_portal680_dual_apery.py` in CWD `$HOME/Projects/expedition/scratch/portal680_dual_apery_tomography`):
1. Extract the exact Apéry/dual-deformation polynomial $P_p(n + \epsilon)$ (or dual binomial/hypergeometric series) and generating functions $A(y), U(y)$ documented in Portal 680. (If Portal 680's entry gives the exact formulas, test them verbatim; if it summarizes the paper's key Apéry / Legendre / Franel / Domb binomial family $A_n = \sum_k \binom{n}{k}^2 \binom{n+k}{k}^2$ or $P_n(x)$ with $n \mapsto n + \epsilon$, test BOTH the paper's exact family AND the classical Apéry/Legendre dual-number deformation $n \mapsto n + \epsilon$ mod $\epsilon^2$!)
2. **Exact-$\mathbb{Q}[\epsilon]/(\epsilon^2)$ & Mod-$p^3$ Verification:**
   - Verify the exact dual-number identity $[y^n] A(y) U(y)^\epsilon = [y^n] A(y) + \epsilon [y^n] A(y)\log U(y)$ and test the $\pmod{p^3}$ congruence across primes $5 \le p \le 43$ (testing BOTH $\epsilon^0$ and $\epsilon^1$ coefficients!).
   - Compare the $\epsilon^1$ harmonic derivative against our **Morita $\Gamma_p$ digamma operator** $H_{sk}^{(p)}$ from Track 1A: check whether the $O(\epsilon^1)$ coefficient of $\binom{n + \epsilon + k}{k}$ is literally $\binom{n+k}{k}(H_{n+k} - H_n)$, proving an EXACT formal-operator equivalence (same bare operator: discrete binomial staircase $\times$ harmonic digamma filtration, zero vocabulary smuggling!) AND document any sharp obstruction where they diverge (e.g., $n \mapsto n+\epsilon$ shifts continuous argument by $\epsilon$ whereas Bala shifts by $mp$ producing $p$-adic carry poles $a_k = \lfloor sk/p \rfloor$!).
3. **Picard–Fuchs $(q \frac{d}{dq})^3$ / Calabi–Yau Yukawa Coupling Check:**
   - Verify in exact rational power series ($q^0..q^{12}$) the mirror map / Picard–Fuchs differential operator factorization reported in Portal 680 (if formulas are present) or classical Apéry $\zeta(3)$ 3rd-order PF operator $\theta^3 - t(2\theta+1)(17\theta^2+17\theta+5) + t^2(\theta+1)^3$!
4. Run under ALL three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`), write `PORTAL680_CERT.json`, `PORTAL680_SUMMARY.md` (`<= 50` lines), clean hidden dotfiles, and write a compact receipt (`<= 20` lines, ZERO host paths) to `./portal680_dual_apery_receipt.txt` with `CHECKS_PASSED=.../...`, `CERT_SHA256=...`, `EXACT_OPERATOR_BRIDGE=...`, `SHARP_OBSTRUCTION=...`, `LEAN_PR_CANDIDATE=...`, `VERDICT=PASS`.
