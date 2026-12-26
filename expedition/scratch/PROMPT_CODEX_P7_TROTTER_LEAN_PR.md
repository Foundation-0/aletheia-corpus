You are a frontier pure-mathematics Lean 4 formalizer shipping a Pure-`Init` Lean `v4.36.0` (`#print axioms []`, `0` `sorry`, `0` `native_decide`, `leanchecker --fresh RC=0`) PR to **`Foundation-0/math0`** (`projects/trotter-frobenius-battani/`, branch `feat/trotter-frobenius-battani`).

### Primary Clean-Room Input (Read First!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_frobenius_battani/verify_p7_trotter_frobenius_battani.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_frobenius_battani/P7_TROTTER_FROBENIUS_BATTANI_CERT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_frobenius_battani/FINDINGS.md`
- **STRICT RULE:** Pure `Init` Lean `v4.36.0` ONLY (NO Mathlib! Ignore the Mathlib suggestion in `FINDINGS.md` — build clean self-contained Pure-`Init` `Int` / cleared-denominator `Nat`/`Int` structures with **`[]` axioms for EVERY top-level theorem**!). Copy ZERO third-party code!

### Target Module `TrotterFrobeniusBattani.lean` (Pure `Init`, `[]` Axioms, Universal Algebraic Theorems!)
Prove universal algebraic theorems over `Int` / `Nat` covering all three pillars:

1. **Pillar 1 — Non-Commutative Ring Centered Trotter–Suzuki Defect Cancellation & Asymmetric Obstruction (Universal over `Int` $2\times 2$ Matrices!):**
   - Define $2\times 2$ integer matrices (`Mat2`), multiplication, addition, subtraction, commutator `[A, B] = A*B - B*A`, and `matPow` in Pure `Init`.
   - Prove **universal exact telescoping identities** for $r = 2, 3, 4$:
     $$\prod_{k=1}^r U_k - \prod_{k=1}^r V_k = \sum_{k=1}^r V_{<k} E_k V_{>k} + \sum_{1 \le a < b \le r} V_{<a} E_a V_{(a,b)} E_b U_{>b}$$
     (with $E_k = U_k - V_k$, universally for ALL $2\times 2$ integer matrices!).
   - Prove the **universal centered-cancellation corollary** in the interaction picture ($V_k = I$): $\prod_{k=1}^r (I + E_k) - I = \sum_{k=1}^r E_k + \sum_{1 \le a < b \le r} E_a E_b (I + E_{b+1})\cdots$ showing that when $\sum_{k=1}^r E_k = 0$ (exact centered cancellation), the linear $O(h)$ term vanishes identically leaving purely quadratic-and-higher defect with $\binom{r}{2}$ pair terms!
   - Prove **universal Strang symmetric splitting cancellation through $O(h^2)$ & exact $O(h^3)$ commutator coefficient** (cleared denominators $\times 24$ over `Int` for ALL $2\times 2$ matrices $A, B$!):
     - Truncated Taylor polynomial of $S_2(h) = e^{\frac{h}{2}A} e^{h B} e^{\frac{h}{2}A}$ minus $e^{h(A+B)}$ has **EXACTLY ZERO $h^1$ and $h^2$ coefficients universally for ALL $A, B$**, and exact $h^3$ coefficient $-\frac{1}{24}([A,[A,B]] + 2[B,[A,B]])$ (proved identically as $24 \cdot c_3(S_2 - \exp) = -([A,[A,B]] + 2[B,[A,B]])$ over `Int` for ALL $2\times 2$ integer matrices $A, B$!).
     - By contrast, asymmetric splitting $S_1(h) = e^{h A} e^{h B}$ has exact $h^2$ coefficient $2 \cdot c_2(S_1 - \exp) = [A, B]$ (nonzero witness $A = [[0,1],[0,0]], B = [[0,0],[1,0]]$!).

2. **Pillar 2 — Characteristic-0 vs $\mathbb{F}_2$ Boolean-Jacobian Frobenius Walk Collapse ($3^{16} = 43{,}046{,}721$ vs $3$):**
   - Represent Laurent/ring walk polynomials cleanly as exact integer lists/functions over `Int` and `Bool` (`mod 2`).
   - Prove **universal characteristic-2 Freshman's Dream** for trinomial step operator $(a + b + c)^2 \equiv a^2 + b^2 + c^2 \pmod 2$ (and iterated $2^m$-power collapse for $m = 1, 2, 3, 4$!).
   - Prove **exact walk-sum law in characteristic 0**: total row sum of the $k$-step 3-neighbor walk equals $3^k$ universally for all $k \in \mathbb{N}$ (specifically $3^{16} = 43{,}046{,}721$)!
   - Prove **exact $\mathbb{F}_2$ Rule-150 collapse at $k = 1, 2, 4, 8, 16$** on $n = 33$ and $n = 35$: exact mod-2 row Hamming weight equals `3` (supported strictly at offsets $0, +k, -k \pmod n$), proving exact char-0 vs $\mathbb{F}_2$ separation ratio $3^{16} / 3 = 3^{15} = 14{,}348{,}907$ AND exact trinomial parity $\binom{16}{a,b,c} \bmod 2 = 1 \iff (a,b,c) \in \{(16,0,0), (0,16,0), (0,0,16)\}$!

3. **Pillar 3 — Classical Al-Battānī Chord / Chebyshev Half-Angle & Pell Invariant (Universal over `Int` / Cleared $\mathbb{Q}$!):**
   - Prove **universal chord identities** (for all $R, c, s \in \mathbb{Z}$ with $c^2 + s^2 = R^2$):
     - Supplementary chord Pythagoras: with $\operatorname{crd}^2(\theta) = 2R(R - c)$ and $\operatorname{crd}^2(\pi - \theta) = 2R(R + c)$, prove $\operatorname{crd}^2(\theta) + \operatorname{crd}^2(\pi - \theta) = 4 R^2$ universally!
     - Universal rationalized chord bisection: $(2 R^2 - h)^2 = R^2 (4 R^2 - d) \iff R^2 d = h (4 R^2 - h)$ (identically over `Int`!).
   - Define Chebyshev polynomials $T_m(c), U_m(c)$ over `Int` (universal recursive functions `T : Nat -> Int -> Int` and `U : Nat -> Int -> Int` — or homogenized `(p, q)` rational forms!):
     - Prove **UNIVERSALLY for ALL $m \in \mathbb{N}$ and ALL $c \in \mathbb{Z}$** (by clean induction on `m`!) the **exact Chebyshev–Pell invariant**:
       $$T_{m+1}(c)^2 + (1 - c^2) U_m(c)^2 = 1$$
       AND the homogenized cleared-denominator rational version for ALL $p, q \in \mathbb{Z}$ ($c = p/q$):
       $$\tilde{T}_{m+1}(p, q)^2 + (q^2 - p^2) \tilde{U}_m(p, q)^2 = q^{2(m+1)}!$$
     - Instantiate cleanly for exact Pythagorean rationals $t \in \{1/2, 1/3, 2/3, 1/5, 3/4\}$ and $m = 1 \dots 12$!

### Repository & Verification Steps
1. Clone `Foundation-0/math0` to `/tmp/math0_p7_trotter` (`git clone https://github.com/Foundation-0/math0.git /tmp/math0_p7_trotter`) and create branch `feat/trotter-frobenius-battani` off `origin/main`.
2. Create folder `projects/trotter-frobenius-battani/` with:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.lean`, `lean/lake-manifest.json`, `lean/.gitignore`, `lean/TrotterFrobeniusBattani.lean`, `lean/VerifyAxioms.lean` (`#print axioms` on EVERY top-level theorem!).
   - `verify_trotter_frobenius_battani.py` (clean copy of `verify_p7_trotter_frobenius_battani.py`, stripping any internal IDs like `EXP-P7-TROTTER-WRP-PARITY`, generating `TROTTER_FROBENIUS_BATTANI_CERT.json` bit-identically under `python3 -I -B`, `-I -O -B`, `-I -B -W error`).
   - `TROTTER_FROBENIUS_BATTANI_CERT.json` and `README.md` (clean prose in Ahraz Arifuddin's voice — **ZERO internal IDs** like `P7`/`P618`/`P621`/`W03`/`EXP-`/`SOP-`/`LPI-`, **ZERO AI/model/CLI names**, **ZERO `/home/` paths**).
3. **Mandatory Gates:**
   - Under `flock /tmp/lean_build.lock`: `cd /tmp/math0_p7_trotter/projects/trotter-frobenius-battani/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh TrotterFrobeniusBattani && lake env lean VerifyAxioms.lean` (NO `-j 1` on `leanchecker`!). Every top-level theorem MUST print `does not depend on any axioms` (`[]` axioms, `0` `sorry`, `0` `native_decide`).
   - 3x `-I` Python parity (`all_checks_passed=true`, identical SHA-256).
   - `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/math0_p7_trotter/projects/trotter-frobenius-battani/` -> `status=PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `pycache_count=0`.
   - Commit add-only, `git push -q -u origin feat/trotter-frobenius-battani`, open PR on `Foundation-0/math0` via `gh pr create` (clean prose, zero internal IDs/model names).
   - Write compact receipt (`<=16` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p7_trotter_math0_lean_pr_receipt.txt`.
