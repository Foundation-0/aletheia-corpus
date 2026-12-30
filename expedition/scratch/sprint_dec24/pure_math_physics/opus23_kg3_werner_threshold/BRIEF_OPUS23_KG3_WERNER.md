ALETHEIA-SCOPE: pure-lean

# Frontier Functional Analysis & Quantum Nonlocality Strike — Exact Rational World-Record Bounds on K_G(3) (2-Qubit Werner Threshold v_c = 1/K_G(3))

## Mission & Execution Discipline
Push the rigorous exact-rational frontier on the **order-3 real Grothendieck constant $K_G(3)$** — equivalently, the exact critical visibility $v_c = 1/K_G(3)$ for local-hidden-variable (LHV) descriptions of the two-qubit Werner state under all projective measurements and (per `arXiv:2612.41286`, Dec 2026) all POVMs!

**Pure CPU and pure Python stdlib (`int`/`fractions.Fraction`/`math.isqrt`) for final certification** (you may use `numpy`/`scipy`/C++ `g++ -O3` ONLY during numerical exploration/search, NEVER in final certification!). ZERO Lean toolchain calls (do not touch `lake` or `leanchecker`).

**Incremental execution cadence:** Work steadily in bounded phases, writing a short `PROGRESS.md` checkpoint after each milestone (Phase 0 live literature check, Phase 1 numerical search & candidate construction, Phase 2 exact rationalization, Phase 3 standalone zero-float verifier + `3x R4` + `>= 80` mutations, Phase 4 final report) so progress is always preserved on disk.

## Phase 0 — Mandatory Live Prior-Art Verification (Zero Title-Memory!)
Before choosing parameters or claiming novelty, fetch and read the EXACT unbeaten December 2026 primary sources directly (via `curl`/Python `urllib` to inspect abstracts/HTML/PDF text):
1. **Current Upper Bound Record:** Porto, Designolle, Quintino, `https://arxiv.org/abs/2612.28059` (and HTML `https://arxiv.org/html/2612.28059v1` if available; reported $K_G(3) < 1.44705$, $\eta \approx 0.69106$). Record the EXACT published fraction/decimal, polytope vertex count, symmetry group, and exact reduction theorem used!
2. **POVM Equivalence:** `https://arxiv.org/abs/2612.41286` (confirm exact statement connecting $v_c^{\text{POVM}}$ to $1/K_G(3)$).
3. **Current Lower Bound Records:**
   - Márton, Bene, Diviánszky, Vértesi, `https://arxiv.org/abs/2611.22893` (reported $K_G(3) \ge 1.438746$).
   - Pokutta's December 2026 note: `https://lemmata.iol.berlin/grothendieck-lower-bounds/` (read the exact $K_G(3)$ lower bound and method!).
   - Also check `https://hexagonmath.org/` or recent Dec 2026 `arXiv:2612.*` / `2611.*` papers if linked from those pages so there are zero missed December 2026 records.
4. Save exact primary-source citations and numbers in `PRIOR_ART_KG3.md`.

## Phase 1 — Attack BOTH Sides of $K_G(3)$ (Ship Every Verified World-Record Improvement!)
Our goal is an **unconditional, 100% rigorous, exact-rational computer-assisted proof** that strictly tightens the certified interval $[L_3, U_3] \ni K_G(3)$ beyond EVERY verified December 30, 2026 record!

### Attack A (High-Yield Primary Target) — Strict New Upper Bound $K_G(3) < U_{\text{new}} < 1.44705$ (Equivalently $v_c > 0.69106$)
Recall how rigorous upper bounds on $K_G(3)$ are certified (Hirsch–Quintino–Vértesi–Navascués–Brunner `1609.06114`, Designolle–Imai–Brunner `2302.04721`, Porto–Designolle–Quintino `2612.28059`):
- Construct a centrally symmetric convex polytope $P \subset B^3$ (vertices on or inside $S^2$, invariant under a large finite subgroup $G \le O(3)$ such as the icosahedral group $I_h$ of order 120, or chiral $I$ of order 60, or $O_h$ of order 48).
- Certify its exact inscribed-sphere radius $r_{\text{in}}(P)$ strictly from below in exact rational arithmetic (every facet normal $n_f$ satisfies $\min_f \frac{\min_{v \in f} n_f \cdot v}{\|n_f\|_2} \ge r_{\text{lo}}$ via exact squared-norm inequalities — zero floats!).
- Construct an exact rational convex combination of local deterministic strategies / continuous-response local hidden state (LHS) or bipartite local strategies (e.g., via $I_h$-symmetrized Frank–Wolfe / column generation / simplex LP over symmetry orbits of sign assignments on the vertices of $P$, or continuous-Bob response $\operatorname{sgn}(b \cdot \lambda)$ integrated analytically over spherical polygons / caps on $S^2$, matching `2612.28059`'s sharpest exact reduction!).
- **Crucial insight:** Because $|I_h| = 120$, a 182-, 242-, 362-, 482-, or 642-vertex $I_h$-symmetric polytope on $S^2$ collapses to a **tiny** number of vertex/pair orbits, making exact rational symmetrized Frank–Wolfe + exact rational residual absorption (accounting for any tiny rational projection slack via exact $\ell_1$ or operator-norm triangle bound!) extraordinarily fast on CPU while pushing $r_{\text{in}}(P)$ dramatically closer to $1$!
- Certify the exact rational visibility $\eta_{\text{cert}} = r_{\text{lo}} \cdot \eta_{\text{poly}} - \varepsilon_{\text{slack}} > 1/1.44705$ (or with $r_{\text{lo}}^2$ if two-sided, matching the exact reduction theorem proved in full in your report!), yielding a strict rational upper bound $K_G(3) \le 1/\eta_{\text{cert}} < 1.44705$ (aiming to push as far below `1.44705` as exact certification permits!).

### Attack B (Co-Target) — Strict New Lower Bound $K_G(3) > L_{\text{new}} > \max(1.438746, L_{\text{Pokutta}})$
Investigate whether we can ALSO strictly improve the lower bound on $K_G(3)$:
- Option B1: Lifted-cut + rational PSD residual + exact finite game on $S^2$ with a higher-degree odd zonal kernel $f(t) = t - c_3 t^3 + c_5 t^5$ (or optimized piecewise / Legendre odd polynomial on $S^2$ where the $S^2$ meridian integral is elementary rational!), proving an exact upper bound on $\max_{a,b \in \{-1,1\}^m} a^\top M b$ for arbitrary independent signs $a \ne b$!
- Option B2: Exact branch-and-bound / lifted-cut dual on an optimized antipodal Bloch-sphere configuration (larger or better-conditioned than $81 \times 321$, using $I_h$/$O_h$ symmetry or exact rational SDP + dual feasibility certificate so no exhaustive tree blowup is needed!).
- Be 100% honest: if Attack B cannot beat the latest Dec 2026 lower record rigorously within the budget, record the exact falsification / sharpness wall honestly and concentrate full depth on making Attack A's upper bound (or whichever side beats the world record) completely unassailable!

## Phase 2 & 3 — Ironclad Exact-Rational Certification & Adversarial Verification
Every claimed world-record bound MUST have:
1. **Self-contained mathematical proof** in `OPUS23_KG3_WERNER_REPORT.md` proving every reduction lemma from first principles (exact symmetry averaging, exact inscribed-radius facet completeness via convex hull / Euler's formula $V - E + F = 2$ and exact facet-normal inequalities, exact local-response reproduction for all unit vectors $u, v \in S^2$, exact independent-sign $a \ne b$ handling if lower bound, exact rounding direction!).
2. **Standalone pure-Python stdlib verifier `verify_kg3.py`:**
   - Pure stdlib (`int`, `fractions.Fraction`, `math.isqrt`, `gzip`, `json` ONLY — ZERO floats anywhere in certification, ZERO external packages, ZERO bare `assert` statements!).
   - Verifies EVERY rational inequality, EVERY vertex norm ($\|v\|_2 \le 1$ or exact facet containment), EVERY facet completeness check (every point on $S^2$ lies in at least one spherical triangle / cone of the certified triangulation, checked algebraically via oriented cross products and exact solid-angle or edge-pairing completeness!), EVERY convex-combination coefficient $\ge 0$ summing to $1$, EVERY correlation/moment match, and exact rational comparison against the published Dec-2026 benchmark!
   - Runs `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical stdout + SHA-256!
   - Includes `>= 80` independent adversarial mutations (corrupting facet normals, vertex norms, simplex probabilities, missing a facet / breaking edge pairing, inflating inradius by $10^{-12}$, breaking symmetry orbits, flipping signs, perturbing rational numerators/denominators by $\pm 1$) with **100% kill rate (0 survivors)**!
3. **Exact audit of true divisions** (`audit_arithmetic.py` or built-in check confirming zero floats ever created during verification).
4. **Honest `N0`/`N1`/`N2` novelty & scope accounting** in `OPUS23_KG3_WERNER_REPORT.md` (and `SHA256SUMS` covering all artifacts).

## Deliverables (in current working directory)
1. `PROGRESS.md` (updated at each phase)
2. `PRIOR_ART_KG3.md` (exact fetched Dec-2026 citations & bounds)
3. Certificate archive(s) (`.json.gz`) + `verify_kg3.py` + `SHA256SUMS`
4. `OPUS23_KG3_WERNER_REPORT.md` with exact rational fractions, strict decimal enclosures, exact gain over Dec-2026 records, complete reduction proof, `3x R4` SHA-256, and mutation kill tally.
