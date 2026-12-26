# Upstream PR `#2929` / `#2924` Compact Delta for Math Unlock Worker (`LPI-355`, CPU-only, read-only `gh`)

Source: `gh pr view 2929/2924 --repo 1337isnot1337/solved-conjectures --json title,body,files` (2026-12-26). Zero external writes.

## PR `#2929` — Test small exchanges by successive linear programs for Erdős 36

- **Head:** `96964779233da8d4304de5b910a1bb21a2cd504f`. Continuation of `#1278` after reviewed `#2928` merged. Independent math review pending; no Lean claim, no catalogue change, no closure request.
- **Files (+461 / -1):** `research/erdos-36-minimum-overlap/successive-moves.md` (+266), `check_successive_moves.py` (+192), `README.md` (+3/-1).
- **Bare operator:** Remove contacts that can fall through either a negative slope or a same-color pair of moving cells, then solve the weaker linear system again. No width, contact-count or peak-ratio restriction.
  - *Stall branch:* a positive combination of remaining slopes charges every cell forced to stay fixed; those cells meet every remaining same-color pair, ruling out **all sufficiently small changes** including arbitrary refinements. On the whole board more than `m` cells would have to stay fixed (`m` = peak count).
  - *Clearance branch:* if the even exchange space multiplied by color signs lies in the odd exchange space, clearing the list decreases every original integer shift; under condition (2) the same holds for the full real peak via an amplitude-dependent finite subdivision. Formula (6) reserves nonnegative coefficients separately at each distance offset.
- **Example:** on the earlier 34-cell word restricted to eight specified cells, no change constant on native cells works at any amplitude and no fixed direction on a subdivision works for all small amplitudes; a path on thirds with orders 1 and 3 succeeds. Illustrative on the specified support only, no unrestricted two-stage claim.
- **Arbitrary-rank extension:** quadratic criterion (7) decides small improvement at original integer knots even with deficient distance spans; obstruction is a probability on maximizing shifts whose weighted linear form is nonnegative on the reflected-pair polytope and weighted quadratic form nonpositive on the zero face. Same criterion decides the full real peak under (8), automatic for isolated contacts; general tied-interval case open.
- **Local replay reported upstream:** `python3 -I -O -B check_successive_moves.py` passed the example + `2,058` offset checks; `#2928` verifier, Ruff, Pandoc MathML and preflight Markdown check passed; hosted auth-dependent checks separate.
- **Our unlock targets:** `repos/quotient-lp-bounds/verify.py` (Farkas dual / successive LP elimination), `scratch/sprint_dec24/fiber_unidentifiability/FiberUnidentifiability.lean`, `studies/unified-schur-certifier-v1/schur_cayley_certifier.py` (`quad_elim` `1D Schur/Farkas` identity), `Foundation-0/bayt-al-hikma` (exact-ℚ offset-reserve (6)/(7)/(8) certificates), `Foundation-0/math0` (exact-ℚ LP obstruction writeup). Kill any transfer that drops the reflected-pair separation or conflates the 34-cell support-restricted example with an unrestricted theorem.

## PR `#2924` — Prove Cilleruelo's infinite quasi-sum-Sidon question in Lean

- **Head:** `e8097769936d70e3af3c95ea4b1f8b1012f6f997`. Full Lean proof of Cilleruelo's infinite quasi-sum-Sidon question: strictly increasing positive integers `a_i <= C(i+1)^2` with prefix sumsets `|A_N + A_N| / N^2 -> 1/2`. No prior Lean work; no external theorem.
- **Size:** ~47,000 lines in 186 Lean files, mostly `lean/Conjectures/CillerueloQuasiSidon/`; key entry `CillerueloQuasiSidon.goal_proved : Goal` (`PrefixCount.lean`), reading order `Levels.lean`, `StageCycleData.lean`, scope `FORMALIZATION.md`.
- **Architecture:** counting reduction, role-separating codes, planes and simultaneous approximation, stage transitions, position and radix schedule, consolidation, one generation step, cycle theorem, explicit cycle parameters.
- **Two formalization repairs** (absent from written proof, repaired in Lean): (i) a pair of size conditions that could not hold together; (ii) a missing free parameter bounding the next plane.
- **Checks:** `lake build Conjectures.CillerueloQuasiSidon` (4,163 jobs); `goal_proved` and `cycleData` depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`, `native_decide`, custom axiom, `opaque` or `unsafe`; `scripts/verify_lean_target.py --root Conjectures.CillerueloQuasiSidon --require CillerueloQuasiSidon.goal_proved` passed (`-DwarningAsError=true`, every owned declaration, stock-kernel replay). Adversarial agent review found no defect; written proof has had no independent human review.
- **Our unlock targets:** `Foundation-0/math0` (pure-`Init` prefix-sumset/counting reductions and role-separating code lemmas), `Foundation-0/bayt-al-hikma` (historical Sidon / quasi-Sidon exact-ℚ counting roster), `Foundation-0/quotient-lp-bounds` (radix-schedule and plane-transition finite bookkeeping). Preserve exact `[propext, Classical.choice, Quot.sound]` scope; no code copy, zero `N2` promotions.

## Cross-braid context from `WEAVER_1337_DEC25_BRAID.md`

- `BapatGurvitsStability` (`#2800`): `D >= n!/n^n exp(V/50)`, `V = sum ||A_i - I/n||_F^2`; `quad_elim` + rational log-gap barrier -> `quotient-lp-bounds` and `FiberUnidentifiability` variance on `ker(S)`.
- `Green12Spectral` (`#2878`) + `SwitchingMainEigenvalues` (`0991ea9a`): `fourier_bilin`, `5 - (11/8)^5 = 2789/32768 > 0`, `DAD` inertia preservation -> Sturm / Boolean Gauss sum stack.
- `RandomCayleyIndependence` (`#2872`): `E tr((sum xi_c A_c)^{2k}) <= (2kv)^k |V|` via trace exchange -> randomized-FWHT perturbation bounds; requires independent symmetric summands.
- `QuadraticTriplicate` (`#2881`): `Sq F a b c`, `walsh F b in {(-2)^m, -2(-2)^m}`, fiber rigidity for `m >= 3` -> `LOP3` 128/128 quadratic/cubic split; strictly degree-2 binary maps.
