# W2-D Finisher: 100% Unconditional Selberg Non-Integrality in Lean 4 + SOP-27 Peel (`LPI-162`)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional`
Parent directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier`

## Exact Objectives
1. **Inspect, Complete & Fresh-Verify `SelbergNonIntegrality.lean`** (already started at `./SelbergNonIntegrality.lean`, ~12 KB):
   - **CRITICAL LAW-4 REQUIREMENT:** This file MUST be **100% UNCONDITIONAL** — ZERO imports from `lsernau/abc-lean` (`Theorems.Abc` MUST NOT be imported!).
   - Keep imports as minimal as possible (pure Lean 4 core / `Init` or tiny Mathlib subset if needed) so that **`leanchecker --fresh -v SelbergNonIntegrality`** completes quickly and cleanly with exit `0`!
   - Inspect what `./SelbergNonIntegrality.lean` already contains, and check the exact source polynomial in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/selberg_audit/SelbergZerosFull.lean` (look up `P_t(X) = 1 - t*X + t*X^24 - X^25` or whatever exact family Henriksson uses for the off-line zero / local factor!).
   - Ensure `SelbergNonIntegrality.lean` proves rigorously, unconditionally, with `0 sorry`, `0 admit`, `0` custom `axiom`, and `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`:
     - Exact algebraic facts about Henriksson's degree-25 local polynomial $P_t(X) = 1 - tX + tX^{24} - X^{25} = (1 - X)(1 + (1-t)X + (1-t)X^2 + \dots + (1-t)X^{23} + X^{24})$ (verify exact coefficients against `SelbergZerosFull.lean`!).
     - **Exact Integer-Coefficient Rigidity Wall:** Over $\mathbb{Z}$, what happens when $t \in \mathbb{Z}$?
       - For $t = 2$ (and in fact EVERY integer $t \ge 2$ and EVERY integer $t \le -2$!), prove unconditionally that $P_t(X)$ has a **real root strictly outside the unit circle** (or strictly inside $(0, 1)$, hence by palindromicity $X^{25} P_t(1/X) = -P_t(X)$ ALSO a real root $> 1$!). Check exact signs of $Q_t(X) = P_t(X)/(1-X)$:
         - Wait: check $Q_t(1) = 2 + 22(1 - t) = 24 - 22t$!
         - For EVERY $t \in \mathbb{R}$ with $t > 24/22 = 12/11$ (in particular EVERY integer $t \ge 2$!): $Q_t(0) = 1 > 0$ and $Q_t(1) = 24 - 22t < 0$! So by Intermediate Value Theorem (or exact sign change on $[0, 1]$), $Q_t$ has a real root $r \in (0, 1)$ (and $1/r > 1$), hence $P_t$ **CANNOT** have all roots on the unit circle $|z| = 1$!
         - What about $t \le -2$? Check $Q_t(-1) = 1 - (1-t) + (1-t) - \dots + 1 = 2$? Wait: $Q_t(X) = 1 + (1-t)\sum_{k=1}^{23} X^k + X^{24}$. At $X = -1$, $\sum_{k=1}^{23} (-1)^k = -1$, so $Q_t(-1) = 2 - (1-t) = 1 + t$!
         - WHOA!! Look at that exact algebra:
           - $Q_t(0) = 1 > 0$,
           - $Q_t(1) = 24 - 22t < 0 \iff t > 12/11$ (so **NO** real $t > 12/11$, in particular NO integer $t \ge 2$, has all roots on $|z| = 1$!),
           - $Q_t(-1) = 1 + t < 0 \iff t < -1$ (so **NO** real $t < -1$, in particular NO integer $t \le -2$, has all roots on $|z| = 1$!).
         - **THEREFORE, UNCONDITIONALLY:**
           1. The unit-circle locus of $P_t$ is contained inside the exact closed rational interval **$t \in [-1, 12/11]$** (note $12/11 = 1.0909\dots$, right above Henriksson's sharp numerical threshold $\approx 1.086$!).
           2. The **ONLY integer parameters** $t \in \mathbb{Z}$ for which $P_t(X) \in \mathbb{Z}[X]$ can have all roots on the unit circle are **$t \in \{-1, 0, 1\}$**!
           3. For $t \in \{-1, 0, 1\}$, compute $P_t(X)$ explicitly:
              - $t = 0$: $P_0(X) = 1 - X^{25}$ (purely cyclotomic: all roots are 25th roots of unity!).
              - $t = 1$: $P_1(X) = 1 - X + X^{24} - X^{25} = (1 - X)(1 + X^{24})$ (purely cyclotomic: all roots are 1st or 48th roots of unity!).
              - $t = -1$: $P_{-1}(X) = 1 + X - X^{24} - X^{25} = (1 + X)(1 - X^{24})$ (purely cyclotomic: all roots are 24th roots of unity!).
           4. **Consequence (Unconditional Arithmetic Rigidity Wall for Henriksson's Family):** For EVERY real $t \in (1, 12/11]$ (including Henriksson's entire continuous off-line deformation window $t \in (1, t_*)$!), $t \notin \mathbb{Z}$, so $P_t(X) \notin \mathbb{Z}[X]$! In fact, even stronger: if $P_t(X) \in \mathbb{Z}[X]$ has all roots on the unit circle, then $t \in \{-1, 0, 1\}$ and every root of $P_t$ is a root of unity (Kronecker's theorem realized explicitly in closed form, with ZERO continuous non-cyclotomic integral deformations!).
     - Check what existing `SelbergNonIntegrality.lean` already proves — if it proves this or an even sharper theorem (check `SelbergZerosFull.lean` too!), keep/enhance it so ALL of these crisp unconditional theorems compile cleanly with Lean `v4.36.0` (or `v4.33.1`) and pass **`leanchecker --fresh`** (or record exact `leanchecker` result if Mathlib transitive `--fresh` exceeds 120s — NOTE: for the polynomial identities, root-of-unity factorizations, and `Q_t(0) = 1`, `Q_t(1) = 24 - 22t`, `Q_t(-1) = 1 + t`, and the IVT root existence over `ℝ`, check if `leanchecker --fresh` passes within 120s!).

2. **Standalone Exact Python Verifier (`verify_selberg_nonintegrality.py`)**:
   - Zero-shared-code exact `fractions.Fraction` / `int` verifier (zero floats for the algebraic claims; zero bare `assert`s — use explicit `raise RuntimeError`).
   - Verify exact polynomial factorization $P_t(X) = (1-X)Q_t(X)$, exact values $Q_t(0)=1$, $Q_t(1)=24-22t$, $Q_t(-1)=1+t$, exact cyclotomic factorizations at $t \in \{-1, 0, 1\}$, exact sign changes for every integer $t \in [-20, -2] \cup [2, 20]$, and exact Sturm/rational check at $t = 12/11$ and $t = 13/12$ vs Henriksson's actual parameter in `SelbergZerosFull.lean` (read the exact parameter used in `SelbergZerosFull.lean`!).
   - Run 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), all exit `0`.

3. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/SOP27_WHY_PEEL_LPI162.md`**:
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/SUMMARY_PORTALS_ARXIV_LPI162.md` and `hunt/SUMMARY_HEADLINE_HUNT.md` and `strikes/wieferich/SUMMARY_WIEFERICH.md` and `strikes/hall_pillai/SUMMARY_HALL_PILLAI.md`.
   - Perform a rigorous **SOP-27 Recursive "Why?" Peel + 4-Test False-Bedrock Sieve (`T1–T4`)** covering:
     1. **Reversing the `arXiv:2612.25674v1` (Li–Zhang) `NO_TRANSFER` False Bedrock (`T2/T3` catch!):** Why Li–Zhang's unramified-twist converse theorem over number fields ($\mathrm{rank}(O_F^\times) \ge 1$) is the **exact rigidity mirror** to Henriksson's `SelbergZerosFull.lean` (`2612.03876v1`, single untwisted functional equation admitting continuous non-integral off-line deformations $P_t$ for $t \in (1, t_*)$).
     2. **Three-Way Arithmetic Rigidity Triangle (`SelbergNonIntegrality` × `Li–Zhang 2612.25674v1` × `HasFullNorm` / `DAZE`):** Why every analytic functional-equation framework that omits discrete arithmetic integrality (`P_t \in \mathbb{Z}[X]` / full unramified twist family / isometric prime-power digit filtration `HasFullNorm`) leaves open a continuous off-line deformation corridor — whereas forcing $P_t \in \mathbb{Z}[X]$ collapses the entire continuous window $t \in [-1, 12/11]$ to three isolated cyclotomic points $\{-1, 0, 1\}$!
     3. **Why `abc-lean` Cracks Diophantine Height Conjectures (Silverman, Hall, Pillai, Brocard, Fermat–Catalan, Beal) vs Where Its Structural Wall Sits:** Exact operator peel separating finite-radical defect bounds from analytic zero-location rigidity.
     4. **Honest Negative Control (`arXiv:2612.25651v1` Creutz–Wilkinson):** Certify why its Brauer–Manin `= 1/2` involution identity genuinely stays `NO_TRANSFER` (`T4` certified).

4. **Compact Summary (`SUMMARY_SELBERG_UNCONDITIONAL.md`, `<=30` lines)**:
   - Exact Lean signatures, `#print axioms`, `lean` + `leanchecker` exit codes (explicitly note `--fresh` vs module), exact `SelbergZerosFull.lean` parameter cross-check, Python `3× R4` receipt, `SOP27_WHY_PEEL_LPI162.md` confirmation, and SHA-256 hashes of `SelbergNonIntegrality.lean`, `verify_selberg_nonintegrality.py`, and `SOP27_WHY_PEEL_LPI162.md`.

## Guardrails
- Do NOT run `lake build` on Mathlib. Reuse prebuilt `LEAN_PATH` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (Lean `v4.36.0`) WITHOUT importing `Theorems.*`!
- Do NOT use `sorry`, `admit`, `axiom`, or `native_decide`.
