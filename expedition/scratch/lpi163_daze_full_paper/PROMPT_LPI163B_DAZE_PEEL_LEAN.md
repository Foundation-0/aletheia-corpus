You are **`LPI-163B`** (DAZE `12-18` Adversarial Litmus Test, `SOP-27` Why-Peel, and Lean 4 Conserved-Current Formalization).
Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/`. Complete in <= 360 seconds.

## References (Read ONLY targeted files fast!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SUMMARY_DAZE_FULL_EXCAVATION.md` and the key gap/algebra sections of `REPORT_DAZE_FULL_EXCAVATION.md`.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/SUMMARY_SOP27_AUDIT_LPI161.md` (Henriksson's Lean-verified degree-25 Selberg counterexample `F_N(s)` with off-line zero at `Re ρ ≈ 9/16 > 1/2` and local unit-circle polynomial `P_t(X) = 1 - tX + tX^{24} - X^{25}`).
3. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/` to see our prior DAZE PR#180 layout (so our new Lean module cleanly extends it without duplication!).

## Part 1 — Mandatory `SOP-25 x SOP-27` Peel & Henriksson-Selberg Adversarial Litmus Test (`SOP27_WHY_PEEL_LPI163_DAZE.md`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SOP27_WHY_PEEL_LPI163_DAZE.md` applying the 4-Test False-Bedrock Sieve (`T1–T4`) + Future-Back Inversion to the DAZE peer's full package (`daze-core-2026-12-19/` + `DAZE_Parallel_Contact_AR_20261125.pdf`):
1. **The Henriksson-Selberg Adversarial Litmus Test (THE KEY SCIENTIFIC INSIGHT):**
   - Feed Henriksson's Lean-verified degree-25 Selberg function $F_N(s)$ (`SelbergZerosFull.lean`, `2612.03876v1`) — which has local roots on $|X|=1$, functional equation, Euler product, Ramanujan bound, AND an actual zero at $\Re \rho \approx 9/16 > 1/2$ — into DAZE's local-to-global architecture:
     * **Local Julia-cell / half-density layer:** Does $|p^{1/2-s}| = 1 \iff \Re s = 1/2$ and conserved-current confinement hold locally even for $F_N$? YES for any unitary scattering matrix $W$!
     * **Global state-production layer (Milestones 13–14, `Δ_phys = E · b*`, Schur inlet `(B - Q) x_s = E_0 b* e_0`):** Because $F_N(\rho) = 0$ with $\Re \rho > 1/2$, ANY proof of global closed-state production that uses ONLY Selberg-class properties (`S1–S5` + Archimedean $\xi$-reflection) **MUST FAIL ON $F_N$** (certified `T4` obstruction!).
     * Therefore, closing DAZE's Milestones 13–14 for $\zeta(s)$ **MUST inject an arithmetic rigidity property that $\zeta(s)$ has and $F_N(s)$ lacks**: e.g., degree-1 complete multiplicativity + integer coefficients (blocking non-integral $t_p \in (-1,1)$), `HasFullNorm` prime-power digit-norm rigidity (`abc-lean`), or unramified Hecke twist rigidity (Li–Zhang `2612.25674v1`)!
2. **Exact Pinpoint of the Peer's Message (`"closer to natural order without determinant line complications; closes in Archimedean completion; upstream of Hilbert"`):**
   - Diagnose honestly (Law 2 steelman + Law 4 scope): why removing determinant-line complications does NOT automatically remove the zero-division obstruction in $(B - Q)x_s = E_0 b^* e_0$ at $b^*(\rho) = 0$ — the exact concrete mathematical question to return to the peer!

## Part 2 — Lean 4 Formalization (`DazeConservedCurrent.lean`) + `3x R4` Exact Verifier (`verify_daze_local_confinement.py`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeConservedCurrent.lean` and compile + `leanchecker --fresh`-verify it using the ALREADY-BUILT Mathlib `LEAN_PATH` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (Lean `v4.36.0` — DO NOT run `lake build` on Mathlib!):
```bash
dest=$(mktemp -d)
export LEAN_PATH="$dest:$(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && lake env printenv LEAN_PATH)"
lean +leanprover/lean4:v4.36.0 -o "$dest/DazeConservedCurrent.olean" DazeConservedCurrent.lean
leanchecker +leanprover/lean4:v4.36.0 --fresh -v DazeConservedCurrent
```
Prove cleanly (`0 sorry`, `0 admit`, `0` custom `axiom`s):
1. `half_density_norm_eq_one_iff`: For any real $p > 1$ and $s \in \mathbb{C}$, $\|p^{1/2 - s}\| = 1 \iff s.\mathrm{re} = 1/2$ (and $\|p^{1/2 - s}\| < 1 \iff s.\mathrm{re} > 1/2$, $\|p^{1/2 - s}\| > 1 \iff s.\mathrm{re} < 1/2$).
2. `julia_cell_mobius_defect`: For real $r \in (-1, 1)$ and $z \in \mathbb{C}$ with $1 - r z \ne 0$, the Möbius cell $\Theta = (z - r)/(1 - r z)$ satisfies the exact defect identity:
   `1 - ‖(z - r) / (1 - r * z)‖ ^ 2 = (1 - r ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - r * z‖ ^ 2`
   (and specialize to $r = p^{-1/2}, z = p^{1/2 - s}$ recovering $(1 - p^{-1})(1 - p^{1 - 2\sigma}) / \|1 - p^{-s}\|^2$!).
3. `conserved_current_confinement`: For any finite index set $S$ of primes ($p \ge 2$), any unitary/isometric operator $W : (S \to \mathbb{C}) \to (S \to \mathbb{C})$ (preserving $\sum_{p \in S} \|\eta_p\|^2$), and any **nonzero** closed state $\eta \ne 0$ satisfying $W (Z(s) \eta) = \eta$ where $(Z(s) \eta)_p = p^{1/2 - s} \eta_p$, we MUST have `s.re = 1/2`! (Proof: $\sum \|\eta_p\|^2 = \sum \|W(Z(s)\eta)_p\|^2 = \sum p^{1-2\sigma} \|\eta_p\|^2 \implies \sum (1 - p^{1-2\sigma}) \|\eta_p\|^2 = 0$; since all factors $1 - p^{1-2\sigma}$ have the SAME strict sign when $\sigma \ne 1/2$ and $\eta \ne 0$, contradiction!)
4. `schur_inlet_zero_division_obstruction`: Formalize the clean algebraic obstruction showing that if $b^* = 0$ and $(B - Q)x = E_0 b^* e_0$, then $(B - Q)x = 0$, so producing a **nonzero** state $x \ne 0$ requires $\ker(B - Q) \ne \{0\}$ (an independent spectral/section condition not implied by the linear equation alone!).

Also write a zero-bare-assert exact-rational verifier `verify_daze_local_confinement.py` checking the Möbius defect, seam factor $G_p$, Cayley-unitary $W = (I - iQ_0)(I + iQ_0)^{-1}$ norm conservation, and finite-prime confinement across concrete rational test matrices, and run full `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Required Deliverables
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SOP27_WHY_PEEL_LPI163_DAZE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeConservedCurrent.lean` (`lean` + `leanchecker --fresh` PASS!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/verify_daze_local_confinement.py` (`3x R4` `0/0/0`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/SUMMARY_DAZE_PEEL_LEAN.md` (**STRICTLY <= 25 lines**: theorem signatures, `leanchecker --fresh` & `3x R4` receipts, SHA-256s, 2-line Henriksson-Selberg litmus verdict, and the exact mathematical question for the peer!).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/peel_receipt.txt` (5 lines).
