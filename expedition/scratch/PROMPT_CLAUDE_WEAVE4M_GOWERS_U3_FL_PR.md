You are a frontier pure-mathematics Lean 4 formalizer working in Pure-`Init` Lean `v4.36.0` (`#print axioms []`, `0` `sorry`, `0` `native_decide`, `leanchecker --fresh RC=0`) to formalize the **Faddeev–LeVerrier resolvent sign law, exact bent-function Gowers $U^3$ vs Walsh $L^8$ separation, and characteristic-2 permanent–determinant parity wall** and ship a clean PR to `Foundation-0/math0` (`projects/gowers-u3-fl-parity/`, branch `feat/gowers-u3-fl-parity`).

### Scope & Target Module (`GowersU3FLParity.lean`, Pure `Init` ONLY, Lean `v4.36.0`, NO Mathlib)
Build a clean, self-contained Pure-`Init` Lean `v4.36.0` module (`[]` axioms for EVERY top-level theorem — zero `Classical`, zero `propext`, zero `Quot.sound`, zero `Lean.ofReduceBool`, zero `sorry`, zero `native_decide`) covering all three exact-operator pillars with **universal algebraic theorems** (not just finite checks!):

1. **Exact Faddeev–LeVerrier Resolvent Sign Law & Cayley–Hamilton (`d = 2, 3, 4` universal over $\mathbb{Z}$):**
   - For general $d\times d$ integer matrices ($d = 2, 3$, and symmetric/general $d=4$ as clean and fast in Pure `Init`):
     - Define elementary symmetric coefficients $e_1, \dots, e_d$ via exact Newton–Girard identities from traces $p_k = \operatorname{tr}(S^k)$ (cleared-denominator integer forms $k! \, e_k$ so there is zero division loss over $\mathbb{Z}$!).
     - Prove the exact **reversed-sign resolvent recurrence** $B_0 = I$, $B_k = e_k I - S B_{k-1}$ satisfies the universal polynomial identity:
       $$(I + \lambda S) \left(\sum_{k=0}^{d-1} \lambda^k B_k(S)\right) = \det(I + \lambda S) \cdot I$$
       (equivalently, exact coefficient-by-coefficient identities $B_0 = I$, $B_k + S B_{k-1} = e_k I$ for $1 \le k \le d-1$, and $S B_{d-1} = e_d I = (-1)^{d-1}\det(S) I$? Wait — check the exact sign of $e_d$ carefully! In $\det(I + \lambda S) = \sum_{k=0}^d e_k \lambda^k$, $e_d = \det(S)$, and with $B_k = e_k I - S B_{k-1}$, we get $(I + \lambda S)\sum_{k=0}^{d-1} \lambda^k B_k = B_0 + \sum_{k=1}^{d-1} \lambda^k (B_k + S B_{k-1}) + \lambda^d S B_{d-1} = I + \sum_{k=1}^{d-1} e_k \lambda^k I + \lambda^d S B_{d-1}$, so **$S B_{d-1} = e_d I = \det(S) I$**, which IS Cayley–Hamilton $\sum_{k=0}^d (-1)^k e_{d-k} S^k = 0$!).
     - Prove BOTH the exact sign law $B_k = e_k I - S B_{k-1}$ AND an explicit witness refuting the wrong-sign variant $B_k^{\text{wrong}} = S B_{k-1} - e_k I$ for $I + \lambda S$ (showing why the sign matters!).
     - Also prove the dual standard characteristic-polynomial convention $M_0 = I$, $M_k = S M_{k-1} - e_k I$ satisfies $(\lambda I - S)\sum_{k=0}^{d-1} \lambda^{d-1-k} M_k = \det(\lambda I - S) I$ and $M_d = S M_{d-1} - e_d I = 0$ (reconciling both conventions cleanly!).

2. **Exact Bent-Function Gowers $U^3$ vs Walsh $L^8$ Separation (Universal + Exact Integer Witnesses):**
   - Represent Boolean functions $f : \mathbb{F}_2^d \to \mathbb{Z}$ cleanly (e.g., `BitVec` / `Fin (2^d) -> Int` or `Nat` bitmasks) with exact integer-scaled Walsh transform $W_f(s) = \sum_{x \in \mathbb{F}_2^d} (-1)^{\langle s, x\rangle} f(x)$, exact integer-scaled $U^2$ sum $U_2^{\mathrm{int}}(f) = \sum_{x, h_1, h_2} f(x) f(x \oplus h_1) f(x \oplus h_2) f(x \oplus h_1 \oplus h_2)$, and exact integer-scaled $U^3$ sum $U_3^{\mathrm{int}}(f) = \sum_{x, h_1, h_2, h_3} \prod_{\omega \in \{0,1\}^3} f(x \oplus \omega_1 h_1 \oplus \omega_2 h_2 \oplus \omega_3 h_3)$.
   - Prove **universal** theorems:
     - **Exact Parseval & Gowers $U^2$ Identity:** For $d = 2$ (and general `n` if clean, or universal over ALL functions $f : \mathrm{Fin}\, 4 \to \mathbb{Z}$ / $\mathrm{Fin}\, 8 \to \mathbb{Z}$!), prove $2^{2d} \, U_2^{\mathrm{int}}(f) = \sum_s W_f(s)^4$ (i.e., $\|f\|_{U^2}^4 = \sum_s |\hat{f}(s)|^4$ holds identically for EVERY function $f$!).
     - **Exact $U^3$ Derivative-Average Identity:** Prove $U_3^{\mathrm{int}}(f) = \sum_{h \in \mathbb{F}_2^d} U_2^{\mathrm{int}}(\Delta_h f)$ (where $(\Delta_h f)(x) = f(x) f(x \oplus h)$), AND hence $2^{2d} U_3^{\mathrm{int}}(f) = \sum_{h} \sum_{s} W_{\Delta_h f}(s)^4$!
     - **Universal Quadratic-Phase Cubic-Derivative Annihilation (Arbitrary Dimension `n`!):** For ANY Boolean quadratic form $Q(x) = c \oplus \bigoplus_i a_i x_i \oplus \bigoplus_{i<j} q_{ij} x_i x_j$ over $\mathbb{F}_2^n$, prove universally (for ALL $x, h_1, h_2, h_3$) that the 3rd discrete derivative vanishes identically: $\Delta_{h_1} \Delta_{h_2} \Delta_{h_3} Q(x) = \text{false}$, and hence for $f(x) = (-1)^{Q(x)}$, every 3-cube product equals $+1$ and $\|f\|_{U^3}^8 = 1$!
     - **Exact Bent-Function Separation ($d = 2, 4$, and $d = 6$ closed-form / factored!):** For the canonical quadratic bent function $f_m(x) = (-1)^{\sum_{i=1}^m x_{2i-1} x_{2i}}$ on $\mathbb{F}_2^{2m}$ ($m = 1, 2, 3$):
       - Exact flat Walsh spectrum $|W_{f_m}(s)| = 2^m$ for all $s \in \mathbb{F}_2^{2m}$ (so $|\hat{f}_m(s)| = 2^{-m}$).
       - Exact $U^2$ norm $\|f_m\|_{U^2}^4 = 2^{-2m}$ ($1/4$, $1/16$, $1/64$).
       - Exact Walsh 8th-moment $\sum_s |\hat{f}_m(s)|^8 = 2^{-6m} = 2^{-3d}$ ($1/64$, $1/4096$, $1/262144$).
       - Exact $U^3$ norm $\|f_m\|_{U^3}^8 = 1$, proving strict separation $\|f_m\|_{U^3}^8 \ne \sum_s |\hat{f}_m(s)|^8$ by exact factor $2^{3d} \in \{64, 4096, 262144\}$ — rigorously refuting the false claim $\|f\|_{U^3}^8 = \sum_s |\hat{f}(s)|^8$!
     - **Linear Character Equality Trap:** Prove for every linear character $\chi_a(x) = (-1)^{\langle a, x\rangle}$, BOTH $\| \chi_a \|_{U^3}^8 = 1$ AND $\sum_s |\hat{\chi}_a(s)|^8 = 1$ (explaining why naive character spot-checks miss the $U^3 \ne L^8$ separation!).

3. **Exact Characteristic-2 Permanent–Determinant Parity Wall (`per(A) ≡ det(A) (mod 2)` & Char-0 Separation):**
   - Prove **universally over $\mathbb{Z}$** for $n = 2, 3, 4$ (and general `n` permutation-sum theorem if clean!):
     - Explicit exact integer difference factorization: $\operatorname{per}(A) - \det(A) = 2 \cdot O(A)$ where $O(A) = \sum_{\operatorname{sgn}(\sigma)=-1} \prod_i A_{i, \sigma(i)}$, immediately implying $\operatorname{per}(A) \bmod 2 = \det(A) \bmod 2$ for ALL integer matrices $A$!
     - Explicit characteristic-0 separation witnesses ($2\times 2$ Hadamard $H_2$: $\operatorname{per}(H_2) = 0, \det(H_2) = -2$; all-ones $J_2$: $\operatorname{per}(J_2) = 2, \det(J_2) = 0$; $3\times 3$ non-degenerate witness with $\operatorname{per}(A) \ne \det(A)$ in $\mathbb{Z}$ while $\operatorname{per}(A) \equiv \det(A) \pmod 2$).
     - Exact characteristic-2 Hadamard orthogonality collapse: $H_2 H_2^\top = 2 I_2$ (nonsingular in char 0, vanishes identically $\pmod 2$), generalized to $H_{2^k} H_{2^k}^\top = 2^k I_{2^k}$ for $k = 1, 2, 3$.

### Repository & Shipping Steps
1. Clone `Foundation-0/math0` into `/tmp/math0_gowers_u3_fl` (`git clone https://github.com/Foundation-0/math0.git /tmp/math0_gowers_u3_fl`) and create branch `feat/gowers-u3-fl-parity` off `origin/main`.
2. Create folder `projects/gowers-u3-fl-parity/` containing:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.lean` (Pure `Init`, library `GowersU3FLParity`)
   - `lean/lake-manifest.json` (`{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "lakeDir": ".lake"}`)
   - `lean/.gitignore` (`.lake/`)
   - `lean/GowersU3FLParity.lean`
   - `lean/VerifyAxioms.lean` (imports `GowersU3FLParity` and runs `#print axioms` on EVERY top-level theorem)
   - `verify_gowers_u3_fl_parity.py` (clean standalone exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier using `fractions.Fraction`/`int`, ZERO bare `assert`s, ZERO unseeded RNG, ZERO hardcoded paths, generating `GOWERS_U3_FL_PARITY_CERT.json` bit-identically under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, plus a clean semantic mutant test or thorough negative controls verifying all 3 pillars!)
   - `GOWERS_U3_FL_PARITY_CERT.json`
   - `README.md` (clean concise prose in Ahraz Arifuddin's voice — no stock hype, **ZERO internal IDs** like `WEAVE-4M`/`EXP-`/`SOP-`/`LPI-`/`Track`/`P6xx`, **ZERO AI/model/CLI names**, **ZERO `/home/` paths**).
3. **Mandatory Verification Gates (ALL MUST PASS!):**
   - Acquire Lean lock cleanly: `flock /tmp/lean_build.lock bash -lc 'cd /tmp/math0_gowers_u3_fl/projects/gowers-u3-fl-parity/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh GowersU3FLParity'` (DO NOT pass `-j 1` to `leanchecker` on `v4.36.0`!).
   - Verify EVERY top-level theorem in `VerifyAxioms.lean` prints `'...' does not depend on any axioms` (`[]` axioms, `0` `sorry`, `0` `native_decide`).
   - Run 3x `-I` Python parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and verify bit-identical SHA-256 of `GOWERS_U3_FL_PARITY_CERT.json` and `all_checks_passed: true`.
   - Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/math0_gowers_u3_fl/projects/gowers-u3-fl-parity/` and verify `status=PASS`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `pycache_count: 0`.
   - Commit cleanly, push branch (`git push -q -u origin feat/gowers-u3-fl-parity`), and open PR on `Foundation-0/math0` via `gh pr create` (clean prose, zero internal IDs/model names).
4. Write a compact receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/weave4m_gowers_u3_fl_pr_receipt.txt` with PR URL, branch, commit SHA, exact theorem count, `#print axioms []` count, `leanchecker --fresh` RC, 3x `-I` SHA-256, and `audit-check` status.
