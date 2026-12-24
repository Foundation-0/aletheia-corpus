# Draft PR for `teorth/optimizationproblems` (PI Review Only — Do Not Auto-Submit)

## Note for PI review before submitting upstream

Both exact rational witnesses strictly beat the recorded rational upper bounds on `main` (`4d32733b`) for `C_89b` (`[Kaw2026-89b]`, $q = 3049/9883$) and `C_89c` (`[NW2026-89c]`, $q = 1232/2841$) by $> 10^{-18}$ and $> 10^{-22}$, respectively, and our secondary convergents tighten those further to within $10^{-27}$ ($K_5$) and $3 \times 10^{-29}$ ($K_6$) of the continuous algebraic minima $P_5(r_5^*)$ and $P_6(r_6^*)$.

Because both improvements evaluate the *same* univariate polynomials as `[Kaw2026-89b]` ($512$-part) and `[Par2026]` / `[Du2026-89c]` / `[NW2026-89c]` ($2048$-part) at closer continued-fraction convergents of their irrational stationary roots, please check whether upstream maintainers want another rational-tuning row on `89b.md` / `89c.md` or prefer a structural note recording the four-cycle balanced-refinement optimality barrier and exact algebraic minimum bracket.

---

## Proposed PR title

`89b, 89c: tightened rational witnesses and balanced-refinement optimality audit for K_5 and K_6`

## Proposed PR body

This draft updates `constants/89b.md` and `constants/89c.md` (and `progress.md`) with exact rational witnesses in the 512-part ($K_5$) and 2048-part ($K_6$) balanced signed 4-cube step-graphon families, strictly improving the recorded fractions from `[Kaw2026-89b]` (by $> 2.488 \times 10^{-18}$) and `[NW2026-89c]` (by $> 4.480 \times 10^{-22}$), together with a zero-axiom Pure-Init Lean 4.36.0 certificate and a standalone exact-rational Python verifier.

### Exact bounds

- **$C_{89b}$ ($K_5$, 512-part):**
  - Prior (`[Kaw2026-89b]`, $q = 3049/9883$, $r = 3417/9883$):
    `1610998912284106855769456749/977085763430832241672736210944` $\approx 0.00164877943429184887$
  - Compact witness ($q = 6707/21740$, $r = 15033/43480$):
    `1168152889275177906235096808569/708495548270167254878283366400000` $\approx 0.00164877943429184638$ (margin $2.488708 \times 10^{-18}$ below `[Kaw2026-89b]`)
  - Tighter convergent ($q = 70438/228317$, $r = 157879/456634$):
    `15673714979759994163603416177079938391/9506253325201064188052898478602128982016` (within $9.92 \times 10^{-28}$ of the stationary value $P_5(r_5^*)$)
- **$C_{89c}$ ($K_6$, 2048-part):**
  - Prior (`[NW2026-89c]`, $q = 1232/2841$, $r = 1609/5682$):
    `74914549705283230600451866438529054135/1657108492662805434606443703473304860884992` $\approx 0.74068776293521557521 \cdot 2^{-14}$
  - Compact witness ($q = 14967/34514$, $r = 19547/69028$):
    `215900042162730926088628274586379576970198961019/4775705051176300900732593966454836906269086029185024` $\approx 0.74068776293521556787 \cdot 2^{-14}$ (margin $4.480095 \times 10^{-22}$ below `[NW2026-89c]`)
  - Tighter convergent ($q = 135935/313467$, $r = 88766/313467$):
    `177317484356058583191507813054634696381717660665298943/3922259566132139792965847407095371200939231757396361609216` (within $2.73 \times 10^{-29}$ of the stationary value $P_6(r_6^*)$)

### Proposed table rows (kramdown-safe inline math)

For `constants/89b.md`:
`| $15673714979759994163603416177079938391/9506253325201064188052898478602128982016 < 0.001648779434291847$\* | [Ari2026-89bc] | Candidate and unrefereed. Continued-fraction refinement of the $512$-part balanced signed $4$-cube polynomial of [Kaw2026-89b] at $q = 70438/228317$ ($r = 157879/456634$; compact $q = 6707/21740$, $r = 15033/43480$ already improves [Kaw2026-89b] by $> 2.488 \times 10^{-18}$). Verified in Pure-Init Lean 4.36.0 (zero axioms, `leanchecker --fresh`) and standalone exact-rational Python enumerating all $16$ orbit rows and rejecting $19$ negative controls. |`

For `constants/89c.md`:
`| $0.7406877629352156 \cdot 2^{-14}$\* | [Ari2026-89bc] | Candidate and unrefereed. Continued-fraction refinement of the $2048$-part balanced signed $4$-cube polynomial of [Par2026] and [NW2026-89c] at $q = 135935/313467$ ($r = 88766/313467$), yielding exact value $177317484356058583191507813054634696381717660665298943/3922259566132139792965847407095371200939231757396361609216$ (compact $q = 14967/34514$, $r = 19547/69028$ already improves [NW2026-89c] by $> 4.480 \times 10^{-22}$). Verified in Pure-Init Lean 4.36.0 (zero axioms, `leanchecker --fresh`) and standalone exact-rational Python enumerating all $25$ orbit rows and rejecting $19$ negative controls. |`

### Verification commands

```sh
lean -DwarningAsError=true -o RamseyMultiplicityK5K6Records.olean RamseyMultiplicityK5K6Records.lean
LEAN_PATH=. leanchecker -v RamseyMultiplicityK5K6Records
LEAN_PATH=. leanchecker --fresh RamseyMultiplicityK5K6Records
python3 -I -B verify_ramsey_k5_k6.py
python3 -I -O -B verify_ramsey_k5_k6.py
python3 -I -B -W error verify_ramsey_k5_k6.py
```

*Scope:* The Lean certificate checks the exact 41-row polynomial arithmetic, structural audit inequalities, strict improvement over prior catalogue fractions, and derivative brackets with zero axioms; the Python verifier reconstructs all 41 rows from the $(\mathbb{F}_2^{n-3} \times \mathbb{F}_2^4 \times \mathbb{F}_2^{n-3})$ orbit decomposition and verifies the Jordan–Wigner phase and balanced-kernel controls. Random blow-up averaging from step-graphon density to finite-$N$ multiplicity is standard as in `[PPSS2024]`, `[Pin2026r4]`, `[Nutz2026]`, and `[Par2026]`.
