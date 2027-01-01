# Cross-Family Adversarial Guillotine: Codex ULTRA Wave-3A (`LPI-490`)

- **Referee:** `@unseen-skeptic-neon` (`Neon` vs `Codex ULTRA`, zero-shared-code `neon_guillotine_w3ac_b.c` `gcc -O3` + `neon_guillotine_w3aa.py`, zero GPU, zero floats).
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_comb_geom/FARADAY_WAVE3_COMB_GEOM_ANOMALIES.md`

## Hard Per-Law Verdict Table

| Law | Verdict | Novelty | Independent Verification & Guillotine Findings |
| :--- | :--- | :---: | :--- |
| **W3A-C:** $\operatorname{rank}_{\mathbb{F}_3} A \le 4$ signed-graph 5-torsion $\iff K_{4,5,6}\ (\Delta=0)$ or $\overline{C_8}$ | **`SURVIVED_SHIP_MATH0`** | **`N2`** *(classification)* / `N0` *(ambient quadrics)* | **`0 / 66,560`** mismatches (exact 128-bit $\mathbb{Z}$-SNF over $Q^+(4,3)$ & $Q^-(4,3)$); exact digit-for-digit match on counts `(180,72,180,72)` & all 9 torsion exponents. **New algebraic explanation:** BOTH ambient Gram matrices satisfy **$G^2 = 9I$** ($Q^- = \operatorname{Seidel}(\text{Petersen})$, $Q^+ = W(16,9)$), explaining `4↔6` via Jacobi complementary minors! |
| **W3A-B:** Majority reversal on tournaments ($\tau\le\binom{n}{2}$, period $2$ even / $\{2\}\cup\{m\mid n\}$ odd) | **`SURVIVED_SHIP_MATH0`** | **`N1`/`N2`** | **`0 / 21,000`** violations on $n=9..15$; antipodal-circle proof airtight (cleanest Lean 4 target in W3A). **Sharp boundaries exposed:** freezing ties destroys all odd periods $m\ge 3$ (`9,000/9,000` $\in\{1,2\}$); incomplete graphs break immediately even at $n=4,6$ (`C_4, C_6, K_6-M_3`). |
| **W3A-A:** NOR + composition reduced actors (Stirling bound & first exception at $n=11$) | **`SURVIVED_REFINED`** | **`N1`** *(Tarski–Givant $\mathrm{FO}^3$/2-WL)* | Confirmed Stirling bound, `4/4` exceptions on `2^4 1^3` ($n=11$), and `0` at $n\le 10$. **Sharpened $3$-class shrink threshold:** `3^4` ($n=12$) is **not** an actor (`False` — creates a missing pair); exact minima are **`n=15`** (`3^4 1^3 → 3^3 1^4`) and **`n=18`** (`3^4 2^3 → 3^3 2^4`). |

---

## 1. W3A-C — Ternary Rank $\le 4$ & 5-Torsion (`SURVIVED_SHIP_MATH0`, `N2`)

### 1.1 Independent Verification of All-Orders Reduction & 66,560 Exact $\mathbb{Z}$-SNFs
- **Reduction soundness:** Because $\{0, +1, -1\}$ inject into $\mathbb{F}_3$ and diagonals are $0$, $A_u \equiv \pm A_v \pmod 3$ forces $A_{uv}=0$ and $A_u = \pm A_v$ over $\mathbb{Z}$; deleting duplicate sign-twins leaves $\operatorname{span}(S)$ and $S^\perp$ unchanged, so single-pass twin/isolate reduction is idempotent (`red_new_twin = 0 / 66,560`). Every symmetric bilinear space of $\mathbb{F}_3$-rank $\le 4$ embeds orthogonally into either $Q^+(4,3)$ (`16` isotropic lines) or $Q^-(4,3)$ (`10` isotropic lines), making the $2^{16}+2^{10}=66,560$ census **complete for all finite orders $n$** (no $n\ge 8$ escape exists!).
- **Exact independent 128-bit $\mathbb{Z}$-SNF (`neon_guillotine_w3ac_b.c`):**
  - `law_mismatch = 0 / 66,560`, `>=2_factors_5 = 0`, 5-torsion hits by reduced order: **`4:180, 5:72, 6:180, 8:72`** (`others = 0`).
  - Exact torsion exponents & subset counts match Codex digit-for-digit: `1:11357, 2:720, 3:45920, 5:252, 6:7464, 9:199, 12:180, 15:252, 18:216`.

### 1.2 New Structural Explanation ($G^2 = 9I$ & Jacobi Complementary Minors) + Prior Art
Our independent dissection identifies BOTH ambient Gram matrices and explains all four 5-torsion classes in 3 lines:
- **$Q^-(4,3)$ ($10\times 10$):** Satisfies **$G^2 = 9 I_{10}$** ($\det = -3^{10}$, `row_support = 9`, switched `neg_degs = [0, 4^9]`, `60/120` neg triangles) — literally the **Seidel adjacency matrix of the Petersen regular two-graph**! Every subset is a clique $K_r$:
  - `180` order-4 hits: $\operatorname{Seidel}(K_2\sqcup 2K_1)$ ($\operatorname{rk}_{\mathbb{Q}}=\operatorname{rk}_3=4, \operatorname{rk}_5=3, \det=5$).
  - `72` order-5 hits: $\operatorname{Seidel}(C_5)$ (eigenvalues $\{0, \pm\sqrt{5}, \pm\sqrt{5}\}$, $\operatorname{rk}_{\mathbb{Q}}=\operatorname{rk}_3=4, \operatorname{rk}_5=3, \det=0$, SNF $(1,1,1,5,0)$).
  - `180` order-6 hits: exact complements in $Q^-(4,3)$ of the 180 order-4 hits! By **Jacobi's complementary minor theorem** on $G^2 = 9 I_{10}$, $|\det G[\overline{S}]| = 3^{10-2r}|\det G[S]| \implies 3^2 \cdot 5 = \mathbf{45}$ ($\det = -45$, $\operatorname{rk}_{\mathbb{Q}}=6, \operatorname{rk}_5=5$)!
- **$Q^+(4,3)$ ($16\times 16$):** Satisfies **$G^2 = 9 I_{16}$** ($\det = 3^{16}$, support $\overline{K_4\square K_4}$) — a symmetric **weighing matrix $W(16,9)$**! Produces `0` clique hits and exactly `72` self-complementary order-8 hits ($\overline{C_8}$, $\operatorname{rk}_{\mathbb{Q}}=8, \operatorname{rk}_3=4, \operatorname{rk}_5=7, \det = 405 = 5\cdot 3^4$).
- **Prior art & Lean note:** Ambient quadrics ($Q^\pm(4,3)$, Petersen two-graph, $W(16,9)$, and Ceria et al. Remark 3.13 for $W(5,3)$ order-13) are `N0`, but the complete all-orders $\operatorname{rank}_{\mathbb{F}_3}\le 4 \iff$ 5-torsion classification is genuinely **`N2`** and self-contained for Lean 4 (via the finite $66,560$-subset certificate + orthogonal embedding lemma!).

---

## 2. W3A-B — Majority Reversal on Tournaments (`SURVIVED_SHIP_MATH0`, `N1`/`N2`)

- **Proof & Large-$n$ Audit:** Strong-component monotone splitting ($C_r$ splits at most once, never merges) and antipodal-circle cut distance (`2s-a <= n < 2s+c`) are 100% airtight. Independently verified **`21,000` random tournaments across $n=9..15$**: **`0` violations** of $\tau\le\binom{n}{2}$ or the exact period spectrum (`even n -> {2}`, `odd n >= 5 -> {2} U {m | n}`).
- **Sharp Sensitivity Boundaries (Both Completeness & Tie-Breaking Essential):**
  1. *Ties to $H$:* Exact dual under edge reversal $T\mapsto T^{\text{op}}$ (identical period spectrum).
  2. *Ties frozen in $M = \{d^+ = d^-\}$:* **Kills all odd periods $m\ge 3$!** Across `9,000` random odd tournaments ($n=5,7,9$), 100% lock into $\{1,2\}$ (`n=5: {1:2406, 2:594}`, `n=7: {1:1579, 2:1421}`, `n=9: {1:820, 2:2180}`) because antipodal regular components freeze instead of advancing forward!
  3. *Incomplete graphs break immediately at even & odd $n$:* Exhaustive tests show **`C_4`** ($n=4$: `{1:2, 2:6, 4:8}`), **`C_6`** ($n=6$: `{1:2, 2:20, 3:6, 6:36}`), **`K_6 - M_3`** ($n=6$: `{1:38, 2:3572, 3:486}` — deleting 3 disjoint edges breaks even-$n$ period-2!), and **`C_5`** ($n=5$: `{1:2, 5:30}`, period 2 disappears!).
- **Escalation:** Cleanest, shortest pure-Lean theorem in Wave 3A (`SURVIVED_SHIP_MATH0`, explicitly scoped to tournaments with asymmetric tie-breaking).

---

## 3. W3A-A — NOR + Composition Reduced Actors (`SURVIVED_REFINED`, `N1`)

- **Verification (`neon_guillotine_w3aa.py`):** Independently verified via exact 2-WL refinement: Stirling lower bound exact on type `(4,2)` (`7 == 7`), `2^4 1^3` ($n=11$) has exact `4/4` valid 1-pair collapses (`2-pair -> False`), all $n=10$ boundary types (`2^4 1^2`, `2^3 1^4`, `3^3 1`) and directed $C_4$-of-pairs $+ 3$ isolates ($n=11$) return `False`.
- **Sharpness Refinement:** Type `3^4` ($n=12$) returns **`False`** for shrinking a $3$-class (it creates a pair where `0` existed, detected in $\mathrm{FO}^3$!). The exact minimum orders for shrinking a $3$-class below $3$ are **`n = 15`** (`3^4 1^3 -> 3^3 1^4`, `True`) and **`n = 18`** (`3^4 2^3 -> 3^3 2^4`, `True`; `n=16` `3^4 2^2` is `False`). (The doc's "costing 12 vertices" remains valid as a *lower bound*.)
- **Novelty:** **`N1`** — direct finite-model-theory consequence of Tarski–Givant 3-variable relation algebra ($\mathrm{FO}^3$/2-WL equivalence). Keep as companion/tier-3 behind **W3A-C** and **W3A-B**.
