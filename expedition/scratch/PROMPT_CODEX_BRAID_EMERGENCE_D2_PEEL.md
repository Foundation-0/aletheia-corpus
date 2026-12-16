# Depth-2 SOP-27 Why-Peel, LPI-95 Neighbor Excavation & PR Upgrade: `braid_riesz_x_tao` + `braid_riesz_x_tao__emergence`

You are executing an independent post-discovery **Depth-2 SOP-27 Why-Peel (`L0 -> L5` to mathematical/computational bedrock)** and **LPI-95 5-Lens Neighbor Excavation (`U-1..U-5`)** on the TWO brand-new `N1` emergences unlocked by our Moran–Cordella × Tao ISP braiding run:
- Primary report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/SOP27_WHY_PEEL_BRAID_RIESZ_X_TAO.md`
- Verifier & cert: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/verify_braid_riesz_x_tao.py` and `BRAID_RIESZ_X_TAO_CERT.json`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao_receipt.txt`
- Shipped PR: `Foundation-0/math0#137` (branch `study/riesz-tao-braid-transcendence`), and unlock ledger PR `Foundation-0/point-charges#46` (branch `docs/future-back-unlocks`).

Read `apros` prose guidelines before writing any public GitHub prose:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md`

## Scientific Mandate (Exact-$\mathbb{Z}/\mathbb{Q}$ Verification, Law 3 Honesty, Zero Smuggling)

Peel BOTH `N1` emergences independently to structural bedrock (`L0 -> L5`, stopping cleanly at mathematical bedrock with zero hand-waving or metaphysics), AND test the concrete neighboring mathematical questions below with standalone exact-$\mathbb{Z}/\mathbb{Q}$ code (`fractions.Fraction`, `math.gcd`, exact interval/Krawczyk arithmetic, `0` bare `assert`s):

### Emergence A — Gelfond–Schneider Transcendence of ALL Equal-Weight Regular-Simplex Fold Thresholds $\sigma_m$ ($2 \le m < (D+1)/2$)
1. **Why-Peel (`L0 -> L5`):**
   - Why do equal-weight regular-simplex interior fold thresholds $\sigma_m$ stay universally transcendental for every $D \ge 4$ and $2 \le m < (D+1)/2$, whereas relative-weight folds stay algebraic (e.g., $64c^3+272c^2-223c-96=0$)?
   - Expose the exact structural separator: exponent-ratio multiplicative independence ($\ln(A_1/B_1)/\ln(A_2/B_2) \notin \mathbb{Q}$ via $p$-adic / prime-factorization obstruction + Gelfond–Schneider) vs linear-coefficient elimination in polynomial resultant ideals.
2. **LPI-95 Neighbor Probes (`U-1..U-5`):**
   - **Probe A1 (Other Regular Polytopes — Cross-Polytope $\beta_D$ & Hypercube $Q_D$):** Compute the exact face-ray radial critical-point equations for equal-weight charges on the vertices of the regular cross-polytope $\beta_D$ ($2D$ vertices) and hypercube $Q_D$ ($2^D$ vertices) in $D = 3..24$. Does the same multiplicative-independence / Gelfond–Schneider transcendence law govern interior face-ray fold thresholds of $\beta_D$ and $Q_D$, OR does a rational/algebraic fold threshold occur? Test exact-$\mathbb{Z}/\mathbb{Q}$!
   - **Probe A2 (Two-Class Rational Weights $(w_1, w_2)$ on the Regular $D$-Simplex):** If the $m$-face vertices have rational weight $w_1$ and the complementary $(D+1-m)$ vertices have weight $w_2$, classify when the fold exponent $\sigma_m(w_1/w_2)$ can be rational (solve exact rational condition on $w_1/w_2$ as a function of rational $s = \alpha + 2$!). Does varying the weight ratio make rational fold exponents dense, or are there still forbidden rational exponents?
   - **Probe A3 (Pure-`Init` Lean 4 Algebraic Core Blueprint):** Separate the finite-data exact-$\mathbb{Z}$ / rational multiplicative-independence core (prime divisibility / resultant / gcd-free obstruction, 100% formalizable in Pure-`Init` Lean 4 with `[]` axioms) from the transcendental Gelfond–Schneider step.

### Emergence B — KMS $M = 2$ Lift $\to$ Sextic Local Normal Form Yielding 3 Nearby Strict Minima for ALL $\alpha > 0$ on 6 Movable / 8 Fixed Convex Planar Sites
1. **Why-Peel (`L0 -> L5`):**
   - Why did lifting from $N = 4$ convex quadrilaterals (where our Moran–Cordella theorem found $M_2^{\mathrm{convex}}(4) \ge 3$ only for $\alpha \gtrsim 11.354$ and no witness at $\alpha \le 10$) to $6$ movable / $8$ fixed convex sites via KMS $M = 2$ ($\rho = 1/h - 2h$, $W = 2\rho/h$) collapse the exponent threshold ALL THE WAY DOWN to $\alpha \to 0^+$?
   - Expose the exact algebraic mechanism: degree-of-freedom counting on Taylor jets of planar Riesz potentials at a symmetric interior critical point (harmonic cancellation at $\alpha = 2$ vs sextic symmetry breaking for all $\alpha > 0$).
2. **LPI-95 Neighbor Probes (`U-1..U-5`):**
   - **Probe B1 (THE CRITICAL $N = 5$ CONVEX PENTAGON BOUNDARY!):** Between $N = 4$ (wall around $\alpha \approx 11.354$) and $N = 6$ movable (all $\alpha > 0$), what is the truth for **`N = 5` strictly convex pentagons** ($M_2^{\mathrm{convex}}(5) \ge 3$)?
     - Can a strictly convex pentagon with positive charges realize **3 strict local minima** at **Coulomb $\alpha = 1$**, **harmonic $\alpha = 2$**, or **all $\alpha > 0$**?
     - Search systematically AND certify any survivor with **exact-$\mathbb{Q}$ Krawczyk interval enclosure + exact convexity & positive-charge checks**! If a real lower bound / obstruction appears at $N = 5$, locate it honestly!
   - **Probe B2 (Exact Logarithmic Potential Limit $\alpha \to 0^+$):** Verify directly on $V_0(z) = -\sum_{j=1}^N q_j \ln|z - z_j|$ (exact rational arithmetic on $\nabla V_0$, $H V_0$, Krawczyk) whether the 6-movable / 8-fixed convex sites (and any $N = 5$ witness!) yield **3 strict local minima of the logarithmic potential** (note: strictly convex sites + positive charges $\implies$ $V_0$ is superharmonic, wait — check sign! $-\sum q_j \ln|z-z_j|$ is *subharmonic* or *superharmonic*? Check $\Delta(-\ln|z|) = -2\pi\delta_0$, so away from charges $\Delta V_0 \equiv 0$, i.e. **HARMONIC** — by the maximum principle, a harmonic function has **ZERO strict local minima**! Verify how the Hessian eigenvalues scale as $\alpha \to 0^+$: $\mathrm{tr}(H V_\alpha) = \alpha^2 \sum q_j |z-z_j|^{-\alpha-2} = O(\alpha^2) \to 0^+$! That's a HUGE structural insight — confirm the exact $\alpha \to 0^+$ scaling law of the 3 minimum eigenvalues and the basin depth!).
   - **Probe B3 (Higher KMS Lift $M = 3 \to$ 4 Strict Minima for All $\alpha > 0$):** Test whether the next KMS lift ($M = 3$, octic normal form) produces **4 nearby strict minima for ALL $\alpha > 0$** on strictly convex planar $N$-gons, and find the minimal $N$ (with exact-$\mathbb{Q}$ Krawczyk certificates at $\alpha \in \{1/2, 1, 2, 4\}$!).

### Process Meta-Reflection (Required by SOP-27 / B3 Cascade)
Include a concise first-person process analysis: how the Moran–Cordella × Tao ISP braid unexpectedly produced BOTH transcendence and convex-site Riesz multiplicity collapses, why same-pass peel bundling hid these two second-order emergences until audited, and what structural invariant transfers back to future braids.

## Deliverables & Verification Checklist

1. **Standalone Exact Verifier:**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/verify_braid_emergence_d2.py`
   - Zero bare `assert`s; all core checks in exact-$\mathbb{Z}/\mathbb{Q}$ (`fractions.Fraction`, `math.gcd`, exact Krawczyk interval arithmetic).
   - Emits `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/BRAID_EMERGENCE_D2_CERT.json` with SHA-256 checksum.
   - Must pass ALL THREE `3× -I` runs (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) AND `$HOME/.local/bin/aletheia audit-check`.
2. **Depth-2 Treatise:**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_riesz_x_tao/SOP27_WHY_PEEL_BRAID_RIESZ_X_TAO_EMERGENCE_D2.md`
   - Must be written AFTER the verifier cert (so `mtime` strictly exceeds both `braid_riesz_x_tao_receipt.txt` and `SOP27_WHY_PEEL_BRAID_RIESZ_X_TAO.md`).
   - Run `$HOME/.local/bin/aletheia audit-check` on it.
3. **Clear Auto-Peel Hook (`K-15`):**
   - Run BOTH:
     - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled braid_riesz_x_tao`
     - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled braid_riesz_x_tao__emergence`
4. **Fast-Forward PR Upgrades (Zero Stranded Work, `apros` Voice):**
   - Clone into `$HOME/.cache/aletheia-work/math0_braid_d2_upgrade` (HTTPS) and check out `study/riesz-tao-braid-transcendence` (`Foundation-0/math0#137`).
     - Add the Depth-2 verifier, cert, and treatise (clean public names, **ZERO** internal IDs like `LPI-*`/`SOP-*`/`K-*`/`EXP-*`/`Track S*`, **ZERO** host paths `[REDACTED_SECRET:unix_home_path]`, **ZERO** AI vendor names, **ZERO** `Co-Authored-By` trailers).
     - Update `SHA256SUMS` and `README.md` in `studies/riesz-tao-braid-transcendence/`, verify `sha256sum -c SHA256SUMS` and `3× -I`, run `aletheia audit-check` on the whole study directory, push fast-forward to `study/riesz-tao-braid-transcendence`, and post a concise `apros` update comment on `Foundation-0/math0#137` and Breakthrough Tracker `#54` (using `--body-file - <<'EOF'`).
   - Clone into `$HOME/.cache/aletheia-work/pc_unlocks_d2_upgrade` (HTTPS) and check out `docs/future-back-unlocks` (`Foundation-0/point-charges#46`).
     - Append the new verified Depth-2 unlocks (including the $N=5$ pentagon result, the $\alpha \to 0^+$ harmonic scaling law, the $M=3$ lift result, and the polytope transcendence classification) cleanly to `FUTURE_BACK_UNLOCKS.md` in `apros` voice (`0` internal IDs/host paths/vendor names), run `aletheia audit-check`, push fast-forward to `docs/future-back-unlocks`.
   - Remove BOTH temporary clones under `$HOME/.cache/aletheia-work/` before exiting (`rm -rf`).
5. **Receipt File:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_emergence_d2_peel_receipt.txt` (`<=35` lines) summarizing: exact findings on Probes A1–A3 and B1–B3, `VERIFY_3X_I=PASS`, `CERT_SHA256`, `AUDIT_CHECK=PASS`, commit SHAs pushed to `math0#137` and `point-charges#46`, `K-15` cleared clusters, and `CLEANUP_OK`.
