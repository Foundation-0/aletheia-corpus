# Frontier Pure-Math Audit & Theorem Extraction: Ulam Shtukas over Spec Z, Krichever KdV Dictionary, and Exact Finite Obstructions

## Authoritative T⁰ Inputs (Read Thoroughly!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/t0_raw/ulam_shtukas_over_spec_z.txt` (60 pages: shtukas over $\mathrm{Spec}\,\mathbb{Z}$)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/t0_raw/ulam_arithmetic_shtukas.txt` (32 pages: arithmetic shtukas)
3. Prior synthesis context (check for overlap — DO NOT duplicate what is already done in `OPUS77`!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/opus77_kdv_shtuka_cubics/OPUS77_KDV_SHTUKA_CUBICS_SYNTHESIS.md`

## Mission (Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/astra117_ulam_shtuka_kdv/`)
Perform a deep, adversarial, proof-level audit of BOTH Ulam manuscripts (`ulam_shtukas_over_spec_z.txt` and `ulam_arithmetic_shtukas.txt`), plus a deep Krichever–KdV $\leftrightarrow$ Drinfeld Shtuka $\leftrightarrow$ $\mathrm{Spec}\,\mathbb{Z}$ structural why-peel, AND discover/prove at least ONE sharp, non-trivial, 100% self-contained finite algebraic/arithmetic theorem or exact obstruction verified by exact `int`/`Fraction` code!

### Required Deliverables
1. **`ASTRA117_ULAM_SHTUKA_KDV_REPORT.md`** in workspace `$W`:
   - **Part 1 — Proof-Level Audit of Both Ulam Manuscripts:** Reconstruct the exact formal definitions, main theorems, and proof architecture of `ulam_shtukas_over_spec_z.txt` and `ulam_arithmetic_shtukas.txt`. Pinpoint EVERY gap, circularity, unproved external assumption, or structural flaw (citing exact section/theorem/page/line numbers!). Explicitly compare both papers against Alpöge's `ShtukaCondition`/`ShtukaOf` and Scholze's analytic geometry / Gestalten (and verify whether the authors genuinely construct an unconditional shtuka over $\mathrm{Spec}\,\mathbb{Z}$ or hit a hidden obstruction!).
   - **Part 2 — Krichever–KdV $\leftrightarrow$ Drinfeld Shtuka $\leftrightarrow$ $\mathrm{Spec}\,\mathbb{Z}$ Bare-Operator Why-Peel:** Strip domain vocabulary down to exact operators ($[P, L] = 0$ in $\mathbb{C}[[t]][\partial_t]$ vs. $\tau$-module modifications on curves vs. $\delta$-rings / Witt vectors / $\mathbb{F}_1$ / non-archimedean + archimedean legs). Diagnose the EXACT algebraic obstruction preventing naive lift of Krichever/Drinfeld differential-or-Frobenius pairs to $\mathbb{Z}$!
   - **Part 3 — Sharpest Exact Finite Theorem(s) / Obstruction(s) Discovered & Proved:** Derive and prove 1–3 completely rigorous, non-trivial, self-contained finite algebraic/arithmetic theorems or counterexample obstructions directly motivated by this audit (avoiding any overlap with `OPUS77`'s 27-line/Albert/$D_4$ theorem!) — e.g.:
     - Exact Burchnall–Chaundy / Krichever commuting differential-operator spectral curve & Lax-pair integrality/denominator obstruction over $\mathbb{Z}$ vs. $\mathbb{F}_p$ (where $p$-curvature / Cartier / Witt lifts diverge from characteristic-0 KdV!).
     - Exact relative-position multiset $\mathrm{pos}(P, Q)$ / leg-modification compatibility or triangle-inequality / Horn-inequality / Hall-polynomial obstruction for jet-filtration shtukas.
     - Exact Frobenius-lift / $\delta$-ring / Witt-ghost obstruction on finite rings $\mathbb{Z}/p^k\mathbb{Z}$ or non-commuting local-global leg transport!
     Be 100% honest about classical attribution (Burchnall–Chaundy, Krichever, Drinfeld, Joyal, Borger, Fargues–Fontaine, Scholze).
2. **`verify_ulam_shtuka_kdv.py`** in workspace `$W`:
   - Standalone stdlib-only exact `int`/`from fractions import Fraction` verifier (ZERO floats, ZERO `ast.Pow`/`pow`, ZERO bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`) independently checking EVERY single calculation, witness, counterexample, and theorem proved in Part 1–3!
   - Verify 3-mode byte-identical stdout parity (`-I -B`, `-I -O -B`, `-I -B -W error`), empty stderr, `PYCACHE=0`.
3. **Executive Receipt (`<= 22` lines)** at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_kdv_shtuka_oame/ASTRA117_ULAM_SHTUKA_KDV_RECEIPT.md`
   Include crisp verdict (`SOUND | GAPS_FOUND | FATAL_OBSTRUCTION`), exact gaps/page citations in both Ulam papers, exact summary of your proved theorem(s), verifier check count, and 3-mode stdout SHA-256.
