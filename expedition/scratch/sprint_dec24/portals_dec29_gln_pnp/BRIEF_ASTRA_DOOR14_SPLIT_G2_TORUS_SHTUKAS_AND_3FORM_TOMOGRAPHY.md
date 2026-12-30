# Door 14 — Split-$G_2$ Rank-2 Diagonal Torus Shtukas & Exact $\mathrm{SO}(7)/G_2$ 3-Form Tomography (SOP-25 Inversion of Door 9)

**Mission:** Turn Door 9's two sharpest falsifications (compact $G_2$ has `0` diagonal cocharacters in the Euclidean Fano basis; $\mathrm{SO}(7)$ sign-flips preserve the metric $B_\varphi = I_7$ while changing the 3-form $\varphi$) into a standalone, kernel-checked pure-`Init` Lean 4.33.1 & 4.36.0 theorem suite + R4 3/3 exact-$\mathbb{Q}$ oracle!

## Grounding Inputs (Read-Only, Bounded Slices)
- Door 9 report & Lean file:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/LogDetG2ConeUnification.lean`
- Door 7 zero-axiom Gram obstruction:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door7_cross_repo_convergence/checks/GramControl.lean`
- Door 10B `ShtukaCondition` Lean classification:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md`

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door14_split_g2_shtuka_tomography/`

## Three Coupled Frontier Objectives (Pure-`Init` Lean 4.33.1 & 4.36.0, Zero Sorry, Zero Custom Axioms)

### Part A — Exact Split-$G_2$ 3-Form $\varphi_s$, Split Metric $\mathrm{SO}(3,4)$, and Full Rank-2 Diagonal Torus $X_*(T_{G_2^{\mathrm{split}}}) \cong \mathbb{Z}^2$
1. Construct the explicit rational split-octonion 3-form $\varphi_s \in \bigwedge^3 (\mathbb{Q}^7)^\vee$ (in the hyperbolic Witt basis $e_1, e_2, e_3, e_0, f_1, f_2, f_3$ where $B_{\varphi_s}$ has split signature $(3,4)$ / $(4,3)$ up to verified sign convention).
2. Prove in pure-`Init` Lean 4.33.1 (`SplitG2TorusShtukaTomography.lean`, `-DwarningAsError=true`, `autoImplicit false`, `0 sorry`, standard axioms only, `leanchecker --fresh RC=0` on BOTH 4.33.1 and 4.36.0):
   - Exact split bilinear metric recovery $B_{\varphi_s}$ (nondegenerate symmetric bilinear form of split signature $(3,4)$ or $(4,3)$, verifying exact determinant and signature over $\mathbb{Q}$).
   - **Exact Stabilizer Inclusion:** Every rational $P \in \mathrm{GL}_7(\mathbb{Q})$ preserving $\varphi_s$ satisfies $(\det P)^9 = 1 \implies \det P = 1$ over $\mathbb{Q}$ AND preserves the split metric $B_{\varphi_s}$, proving $G_2^{\mathrm{split}}(\mathbb{Q}) = \operatorname{Stab}(\varphi_s) \subseteq \mathrm{SO}(B_{\varphi_s})$.
   - **Exact Classification of ALL Diagonal Preservers of $\varphi_s$:** Prove that a diagonal matrix $D = \operatorname{diag}(d_1, \dots, d_7)$ over $\mathbb{Q}^\times$ preserves $\varphi_s$ **IF AND ONLY IF** it lies in the exact **rank-2 diagonal torus**
     $$T(a, b) = \operatorname{diag}\!\left(a,\; b,\; (ab)^{-1},\; 1,\; a^{-1},\; b^{-1},\; ab\right)$$
     (up to exact index ordering matching your chosen Witt basis — verify EVERY sign & index strictly!).
   - Prove the **strict diagonal cocharacter lattice** $X_*(T_{G_2^{\mathrm{split}}}) \cong \mathbb{Z}^2$ is **strictly rank-2** (directly curing Door 9's compact rank-0 diagonal obstruction!), compute the exact $G_2$ root weights acting on the 7-dimensional representation (0 plus the 6 short roots of $G_2$) and the 14-dimensional Lie algebra $\mathfrak{g}_2^{\mathrm{split}}$ (2 Cartan + 6 short + 6 long roots), and verify the exact $G_2$ Cartan matrix $\begin{pmatrix} 2 & -1 \\ -3 & 2 \end{pmatrix}$ and Weyl group $D_6$ (order 12)!

### Part B — First Pure-`Init` Lean 4 Exceptional-$G_2$ Leg-Modification Shtuka System
1. Using the certified rank-2 cocharacter lattice $X_*(T_{G_2^{\mathrm{split}}}) \cong \mathbb{Z}^2$ and the 7-dimensional standard representation weights $\{w_1, \dots, w_7\} \subset X^*(T_{G_2^{\mathrm{split}}})$, lift Door 10B's `ShtukaCondition` from $\mathrm{GL}_n$ to **$G_2^{\mathrm{split}}$-Shtukas** (piecewise-constant maps $T: \mathbb{R}_{>0} \to \text{split-}G_2\text{-compatible jet filtrations}$ with leg modification types $\lambda_i \in X_*(T_{G_2^{\mathrm{split}}})$).
2. Prove in pure-`Init` Lean:
   - Exact **$G_2$ leg-balance / admissibility theorem**: every compactly supported $G_2^{\mathrm{split}}$-Shtuka has $\sum_i \lambda_i = 0$ in $X_*(T_{G_2^{\mathrm{split}}}) \cong \mathbb{Z}^2$ (forcing all 7 induced coordinate-weight sums to vanish simultaneously, with 5 nontrivial linear constraints beyond $\mathrm{SL}_7$!).
   - **Explicit $G_2$ vs $\mathrm{SL}_7$ Separation Theorem:** Construct an explicit $\mathrm{SL}_7$-valid leg modification that violates $G_2^{\mathrm{split}}$-compatibility (fails to preserve the 3-form $\varphi_s$ / weight-sum constraints), AND an explicit nontrivial 3-leg $G_2^{\mathrm{split}}$-Shtuka (corresponding to the short-root triangle $\alpha_1 + \alpha_2 + (-\alpha_1 - \alpha_2) = 0$) satisfying ALL `ShtukaCondition` + 3-form invariance axioms!
   - **Exact Comparison to Door 10B:** Verify whether $\mathcal{T}$-independence and order-only classification hold identically for $G_2^{\mathrm{split}}$-Shtukas, OR identify any new moduli/obstruction arising from the $G_2$ Weyl group $D_6$!

### Part C — Exact $\mathrm{SO}(7)/G_2$ 3-Form Tomography Theorem (Generalizing Door 7's `GramControl.lean`)
1. Returning to Door 9's compact Fano 3-form $\varphi$ (where $B_\varphi = I_7$):
   - Compute and prove the EXACT orbit size of signed permutations in $\mathrm{SO}(7)$ acting on $\varphi$: out of all $2^6 \cdot 7! = 322{,}560$ signed permutations in $\mathrm{SO}(7)$, how many preserve $\varphi$ strictly (`1,344`? Verify exact subgroup order — recall $\operatorname{GL}_3(\mathbb{F}_2)$ has order `168` and signed-diagonal Fano stabilizers have order `8`, so `168 × 8 = 1,344` — and therefore the exact orbit size of distinct signed Fano 3-forms sharing the **exact same Euclidean metric $B_{\varphi'} = I_7$** is $322{,}560 / 1{,}344 = 240$! WAIT: verify the EXACT count over $\mathrm{SO}(7)_{\text{signed}}$ and $O(7)_{\text{signed}}$ computationally and prove it in Lean!).
   - Prove the **Minimal 3-Form Tomography Theorem** in pure-`Init` Lean:
     - Pairwise Gram/metric observables ($B_{\varphi'} = I_7$ and $\det = +1$) are **completely blind** to the entire orbit of distinct signed Fano 3-forms (`240` or exact proven count — directly upgrading Door 7's 2-state `GramControl.lean` obstruction to a finite exceptional-group blind spot of size `240`!).
     - Construct the **minimal cubic tomography query set** (fewest triple evaluations $\varphi'(e_i, e_j, e_k)$ needed to uniquely identify $\varphi'$ across the entire metric-identical orbit, and check whether the exact count matches a minimal distinguishing code / Fano-incidence signature!).
   - Check honestly (Law 5 — zero smuggling!) whether there is an exact typed obstruction map linking Door 7's `GramControl.lean` (2-body Gram blindness) and $\mathrm{SO}(7)/G_2$ (2-body metric blindness vs 3-body cubic observability).

## Verification & Deliverables
1. `SplitG2TorusShtukaTomography.lean` (pure `Init`, Lean 4.33.1 & 4.36.0, `-DwarningAsError=true`, `autoImplicit false`, `0 sorry`, `0` custom axioms, `leanchecker --fresh RC=0` on BOTH toolchains!).
2. `verify_door14_split_g2_tomography.py` (exact `fractions.Fraction` / `int`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`).
3. `DOOR14_SPLIT_G2_SHTUKA_TOMOGRAPHY_REPORT.md` with crisp top verdict table, exact formulas, exact orbit counts & minimal cubic query set, full theorem & axiom audit, `SHA256SUMS`, and verdict `# VERDICT: DOOR14_SPLIT_G2_SHTUKA_TOMOGRAPHY_CERTIFIED` (or `# VERDICT: DOOR14_PARTIAL_FALSIFICATION` if any conjecture refutes).
