# Extreme-Frontier Solo Strike (`claude-fable-5-2`): Full Strong BSD Leading Coefficient $c_r$ for $r \ge 2$ over $\mathbb{Q}$

## Mission (Pure Mathematics / Number Theory / Formal Verification — ZERO ML/RL)
`openai/math` PR #10 (`da599f2c`, Family 386) proved **Weak BSD over $\mathbb{Q}$** (`ord_{s=1} L(E,s) = rank E(Q)`) via RADCOM (`RankCircuits`), unconditional **$\text{Ш}(A/k)$ finiteness** via Descent-to-Packing in a CAT(0) cone of flags, AND **Full BSD including the exact leading coefficient $c_r$** over global function fields (`FunctionFieldBSD`), while Family `002` + PR #10 already cover the leading coefficient for $r_{\mathrm{an}} \le 1$.

**THE SINGLE GREATEST REMAINING OPEN WALL:**
> **The Strong BSD Leading-Coefficient Formula over $\mathbb{Q}$ for algebraic rank $r \ge 2$:**
> $$\frac{L^{(r)}(E, 1)}{r!} = \frac{\Omega_E \cdot \mathrm{Reg}(E/\mathbb{Q}) \cdot |\text{Ш}(E/\mathbb{Q})| \cdot \prod_p c_p}{|E(\mathbb{Q})_{\mathrm{tors}}|^2}.$$

Our dual HARD layer-peeling (`Astra 6.3` + `Opus 5.5`) and Holospheric Recursion (`FB1` autopsy) identified a deep structural question:
- In PR #10 Engine 1 (`WeakBSD`), the analytic rank is read via $T_L = -\frac{2}{L^2}\sum (L - j\log p)\frac{A(p^j)\log p}{p^j} \to r_{\mathrm{an}}$, and `ord <= rank` uses the integer-coefficient polynomial $\det(I + \mathrm{diag}(u)D)^r$ and 2nd-moment concentration $\mathbb{E}\sum(\lambda_i - \tfrac14)^2 = O(1/n)$ plus square-completion $k^2$-scaling.
- Engine 1 loses $c_r$ because every controlled quantity is normalized, the Néron–Tate regulator is orthonormalized away, $\otimes\mathbb{R}$ erases the $\mathbb{Z}$-lattice covolume, and $\text{Ш}$ never enters.
- **YET** `det(I + diag(u)D)^r` has integral coefficients BEFORE normalization, `ShaAV` ALREADY lives in a CAT(0) flag cone with Sudakov packing, and **`FunctionFieldBSD` in the VERY SAME repository (`openai/math#10`) ALREADY recovers the exact leading coefficient $c_r$!**

## Concrete Local Portals to Inspect (READ-ONLY — NEVER DELETE OR MODIFY SIBLING DIRS!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/opus_manuscript_peel/MANUSCRIPT_386_HARD_PEEL.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/astra_hard_peel/HARD_PEEL_1K_REPORT.md` & `key.txt`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/REPORT_HOLOSPHERIC_RECURSION_DEC20.md`
4. Inspect the actual `openai/math` PR #10 local checkout (locate via `ls [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/` — read `FunctionFieldBSD`, `WeakBSD`, `ShaAV`, `Family 002`, and the 4 `.tex` manuscripts directly for exact theorem statements and the leading-term engine!).

## Four Mandatory Deliverables (Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi180_fable_bsd_cr/`)
Apply full **SOP-27 Recursive Why-Peeling (T1–T4)** + **Law 2 Steelman before Falsifying** + **Law 4 Honest Scope**:

1. **Forensic Side-by-Side Architecture Dissection (`DISSECTION_FFBSD_VS_WEAKBSD.md`):**
   - Extract the **EXACT** mechanism by which PR #10's `FunctionFieldBSD` proves the leading-coefficient formula $c_r$ (Artin–Tate / Weil–étale determinant / Tamagawa / height-pairing covolume / $\text{Ш}$ order), AND how Family `002` + PR #10 closes $r \le 1$ over $\mathbb{Q}$.
   - Pinpoint to the **exact lemma / algebraic object** what breaks when transporting `FunctionFieldBSD`'s leading-term engine from $\mathbb{F}_q(C)$ to $\mathbb{Q}$ for $r \ge 2$!

2. **Test the Unnormalized $\mathbb{Z}$-Lattice / Weil–Étale Bridge (`UNNORMALIZED_COVOLUME_BRIDGE.md`):**
   - Test **FB1** ruthlessly:
     - Can retaining the unnormalized Gram determinant $\det G_{\mathrm{NT}}$ (instead of orthonormalizing) + keeping the $\mathbb{Z}$-lattice covolume / height pairing before $\otimes\mathbb{R}$ + coupling Engine 1 (`WeakBSD`) with Engine 2 (`Sha` CAT(0) cone) recover $\mathrm{Reg}(E/\mathbb{Q}) \cdot |\text{Ш}(E/\mathbb{Q})|$?
     - Or is there a **sharp information-theoretic / spectral obstruction** proving that ANY explicit-formula $T_L$ quadratic functional + Sudakov packing bound is strictly blind to $\Omega_E \cdot \mathrm{Reg}(E) \cdot |\text{Ш}(E)|$ (e.g., because the leading coefficient $L^{(r)}(1)/r!$ sits in the $O(1)$ constant term of the integrated explicit formula while $T_L$ extracts only the $O(L^2)$ leading slope, OR because isogenous curves have identical $L(E, s)$ yet different $\Omega_E, \mathrm{Reg}, |\text{Ш}|, \prod c_p$ — wait: test **isogeny invariance** of the full product $\frac{\Omega \cdot \mathrm{Reg} \cdot |\text{Ш}| \cdot \prod c_p}{|\mathrm{tors}|^2}$ vs individual factors!!)?
   - **Aim for whichever is TRUE and STRONGEST:**
     - **Path 1 (Positive Bridge Theorem):** Formulate and prove the sharpest unconditional or minimal-axiom conditional theorem reducing Strong BSD ($r \ge 2$ over $\mathbb{Q}$) to the smallest possible missing arithmetic bridge (e.g., explicit Weil–étale / Arakelov Euler-characteristic determinant or higher Gross–Zagier / isogeny-invariant covolume identity), AND prove all non-trivial algebraic/isogeny/covolume/lattice-determinant components!
     - **Path 2 (Sharp Obstruction + Minimal Bridge Theorem):** If unnormalized RADCOM provably cannot read $L^{(r)}(1)/r!$ directly, prove the **exact obstruction theorem** (showing precisely why any $L^2$-slope / second-moment method is blind to the constant term $c_r$!) AND prove the **exact minimal bridge** (e.g., exact Weil–étale / Arakelov determinant reduction + isogeny-invariance + $r \le 1$ fusion with Family 002) that WOULD close Strong BSD for all $r \ge 2$!

3. **Exact-Arithmetic / High-Precision Concrete Tests (`verify_strong_bsd_cr.py` — 0 floats where exact $\mathbb{Z}/\mathbb{Q}$ applies, 0 bare `assert`s, 3-mode R4 parity!):**
   - Test concrete elliptic curves over $\mathbb{Q}$:
     - Rank 2 minimal conductor **`389a1`** ($y^2 + y = x^3 + x^2 - 2x$, $\Delta = 389$, $r=2$, $|\mathrm{tors}|=1$, $c_{389}=1$, $|\text{Ш}|=1$): verify exact Cassels–Tate / isogeny-invariance relations, exact point-lattice / height-matrix structure, explicit-formula prime sum behavior for $T_L$ vs constant-term extraction!
     - Rank 3 minimal conductor **`5077a1`** ($y^2 + y = x^3 - 7x + 6$, $r=3$).
     - **Isogeny-class invariance stress test** (e.g., curves with nontrivial $\text{Ш}$ like `571a1` / `681b1` or isogenous pairs like `11a1/11a2/11a3` and `37a1/37b1`): exact rational verification of Cassels' theorem that $\frac{\Omega \cdot \mathrm{Reg} \cdot |\text{Ш}| \cdot \prod c_p}{|\mathrm{tors}|^2}$ is isogeny-invariant while individual factors jump!
     - **Exact Tunnell congruent-number check** (`R_8 = 2 R_32` for square-free $n \le 2000$ via exact integer lattice-point counts, testing the PR #10 Weak BSD refutation gate!).
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), zero bare asserts, byte-identical stdout SHA-256!

4. **Pure-`Init` Lean 4.36.0 Formalization + Clean PR Staging (DO NOT PUSH):**
   - Formalize the core proved algebraic theorems (unnormalized Gram-covolume / regulator-index transformation under finite-index sublattices & isogenies, exact isogeny-invariance of the BSD covolume ratio, the explicit-formula slope vs constant-term separation / obstruction lemma, and/or the Weil–étale determinant factorization!) in **Pure-`Init` Lean 4.36.0** (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lake build --wfail`, `$HOME/.local/bin/leanchecker -v` AND `--fresh` RC=0, zero `sorry`/`admit`/`native_decide`/custom axioms).
   - Stage a clean git commit (DO NOT push!) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_strong_bsd_covolume_bridge/` on branch `feat/strong-bsd-covolume-bridge-and-obstruction` from `https://github.com/Foundation-0/math0.git`, under `studies/strong-bsd-covolume-bridge/` (clean author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, zero `[REDACTED_SECRET:unix_home_path]`, zero internal IDs, zero model/CLI/vendor names, zero `.lake`/`.olean`).
   - Write concise `<=32`-line `RECEIPT.md` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi180_fable_bsd_cr/RECEIPT.md` with verdict, key formulas/theorems, Lean counts & `leanchecker` RC, R4 SHA-256, and staging commit SHA.
