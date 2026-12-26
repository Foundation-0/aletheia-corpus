`V0` 1-Pass Scientific Finish + Pure-`Init` Lean `v4.36.0` Formalization + PR to **`Foundation-0/incentre-lattices`**: **Exact-$\mathbb{Q}$ Sturm-Chain Hierarchy for Isodiametric $2^m$-Gons ($n = 4, 6, 8, 16$) & Bingane–Audet Degree-12 Polynomial (`P677`)**.

Starting point (ALREADY on disk):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/verify_p677_reinhardt_sturm.py` (exact `int`/`Fraction` Sturm engine; 27/28 checks already passed!).
- Exact bug + `SOP-25` catch to fix:
  1. Line 332 accidentally passed `g8p` (`P_reg,8`) instead of `r8p` (`P_reg,16 = R_8`) as the denominator of `eta_16`! Fix that!
  2. Line 264 hardcoded a decimal approximation for the general optimal 8-gon (`3.12114713405983...`) and compared **general** 8-gon against **equilateral** 16-gon (`P677`, `3.1352878880...`)!
  3. **Fix cleanly (EXACT $\mathbb{Z}[x]$ polynomials ONLY — ZERO hardcoded decimal roots!):**
     - Derive & verify from first principles (exact diameter-graph chord-angle equations) BOTH:
       (a) The **exact integer minimal polynomial of the optimal EQUILATERAL unit-diameter 8-gon** ($P_{8,\mathrm{eq}}^*$, Audet–Hansen–Messine / Bingane equilateral octagon — check its exact degree & root by exact Sturm sequence!), AND
       (b) The **exact integer minimal polynomial of the Audet–Hansen–Messine (2007) GLOBAL optimal unit-diameter 8-gon** ($P_{8,\mathrm{gen}}^* \approx 3.12114713406$ — check its exact degree-6 or cosine/angle algebraic polynomial by exact elimination / Sturm sequence, and certify $P_{\mathrm{reg},8} < P_{8,\mathrm{eq}}^* < P_{8,\mathrm{gen}}^* < R_8$ in exact $\mathbb{Q}$!). (If the general optimal 8-gon has a simple exact algebraic characterization via two-chord diameter-graph equations, derive it cleanly; if its exact minimal polynomial is derived in exact $\mathbb{Q}$, verify every single coefficient against the exact geometric chord constraints!)
     - Keep and verify all `P677` degree-12 Bingane–Audet equilateral 16-gon exact Sturm certificates (`4096 c^12 - 2048 c^11 - 12288 c^10 + 6656 c^9 + 12800 c^8 - 7680 c^7 - 4992 c^6 + 3680 c^5 + 192 c^4 - 592 c^3 + 192 c^2 - 14 c - 1 = 0`, unique root $c^* \in (9808/10000, 9809/10000)$, 9 real roots in $(-1,1)$ & 10 total real roots, 35+ exact decimal digits `3.13528788808861636639373682812225770`, squarefree, non-palindromic).
     - Compute exact rational enclosures for the **equilateral-to-equilateral** Reinhardt gap-closure ratios $\eta_4^{\mathrm{eq}} = 1$, $\eta_8^{\mathrm{eq}}$, $\eta_{16}^{\mathrm{eq}}$ AND the **general** gap ratios $\eta_6^{\mathrm{gen}} = 0$, $\eta_8^{\mathrm{gen}}$ (plus exact ratio $\eta_8^{\mathrm{eq}} / \eta_{16}^{\mathrm{eq}}$!), documenting honestly what the scaling actually is (`all_checks_passed: true`, ZERO floats, ZERO bare `assert`s).

Pure-`Init` Lean `v4.36.0` Formalization (`ReinhardtSturmHierarchy.lean`):
- Pure-`Init` ONLY (`0` Mathlib, `0` `Std`, `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`/`partial`!).
- Prove generic exact integer polynomial evaluation, sign-change / Sturm-chain & sign-change root-bracketing lemmas, AND machine-check concrete exact rational certificates for:
  - $n=4$: $P_{\mathrm{reg},4}^2 = 8 < R_4^2$ (via $x^2 - 64x + 512$ exact sign change & strict monotonicity on $[8, 10]$);
  - $n=6$: $P_{\mathrm{reg},6}^2 = 9 < (P_6^*)^2 = R_6^2$ (via $x^2 - 144x + 1296$ exact sign change & strict monotonicity on $[9, 10]$);
  - $n=8$: $P_{\mathrm{reg},8}^2 < (P_{8,\mathrm{eq}}^*)^2 < (P_{8,\mathrm{gen}}^*)^2 < R_8^2$ (exact polynomial sign changes & bracket separation!);
  - $n=16$: exact Bingane–Audet degree-12 polynomial sign change & strict Sturm/derivative separation on $[9808/10000, 9809/10000]$ plus exact squared-perimeter separation $P_{\mathrm{reg},16}^2 < 512(1 - c^*) < R_{16}^2$!
- Build & verify with `flock /tmp/lean_build.lock lake build` (`RC=0`), `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh ReinhardtSturmHierarchy` (`RC=0`), and verify `#print axioms` prints **empty `[]` / no axioms** for EVERY public theorem!

Ship directly as a **`V0` 1-Pass PR** to **`Foundation-0/incentre-lattices`**:
1. Clone/work cleanly in `/tmp/incentre_reinhardt_sturm_pr` off `origin/main` (`https://github.com/Foundation-0/incentre-lattices.git`), inspect existing project folder layout (`ls` only, `<=20L`) so we match repo conventions cleanly.
2. Create branch `feat/reinhardt-sturm-hierarchy` and place files under `projects/reinhardt-sturm-hierarchy/`:
   - `README.md` (clean `apros` prose, author **Ahraz Arifuddin**, direct mathematical exposition, exact attribution to Reinhardt 1922, Audet–Hansen–Messine 2007, Bingane–Audet 2022, and Zhonghan Wang's `reinhardt16` Lean formalization; ZERO internal IDs like `P677`/`LPI-*`/`SOP-*`/`EXP-*`/`V0`, ZERO host paths, ZERO AI/model mentions!)
   - `verify_reinhardt_sturm.py` (exact `int`/`Fraction`, `0` floats, `0` bare `assert`s)
   - `REINHARDT_STURM_CERT.json` (generated by `verify_reinhardt_sturm.py`)
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.toml`, `lean/ReinhardtSturmHierarchy.lean`
3. Run ALL deterministic `V0` checks inside the repo clone:
   - `3× -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming bit-identical SHA-256 and `all_checks_passed: true`.
   - `flock /tmp/lean_build.lock lake build` (`RC=0`) + `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh ReinhardtSturmHierarchy` (`RC=0`) + verify `#print axioms` = empty on ALL public theorems (do NOT commit `.lake/`!).
   - `$HOME/.local/bin/aletheia audit-check --safety-scan` on EVERY staged file (ALL MUST PASS!).
4. Commit cleanly (`-s`, no AI mentions, no internal IDs), push `feat/reinhardt-sturm-hierarchy` to `origin` (`Foundation-0/incentre-lattices`), and open the PR via `gh pr create`!
5. Save compact receipt (`<=12L` with PR URL, commit SHA, exact $n=4,6,8,16$ polynomials & $\eta_n^{\mathrm{eq}}/\eta_n^{\mathrm{gen}}$ intervals, Lean theorem count & `[]` axiom + `leanchecker --fresh RC=0`, `3× -I` SHA-256, and `audit-check` counts) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_incentre_reinhardt_sturm_pr_receipt.txt` AND copy `FINDINGS.md` (`<=30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/FINDINGS.md`.
