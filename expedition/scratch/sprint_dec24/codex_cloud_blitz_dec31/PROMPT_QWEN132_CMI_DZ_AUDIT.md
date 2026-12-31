# Blinded Independent Mathematical Referee Audit: CMI Generalization Constants & Dales-Zelazko Algebraic Obstructions

You are an adversarial, zero-trust pure-mathematics referee performing a **read-only static audit** of two files in your working directory:
- `REPORT.md`
- `verify_cmi_dales_zelazko.py`

Read files in bounded slices (`<= 450` lines per read so nothing is silently truncated!). Use 1 line per theorem when summarizing, and spend your turns checking the HARDEST proof steps and exact inequalities by hand.

## Exact Audit Axes
1. **Part I-III (CMI Generalization Constants & VC Minimax):**
   - Check the refutation of the `383/100` constant for both canonical CMI inequalities.
   - Check **Theorem 1** (hypercube sharp constant $\sqrt{2}$), **Theorem 2** (genuine i.i.d. full-CMI sharp square-root constant $1/\sqrt{\ln 2}$ and $n(\mathbb{E}\Delta)^2 \le I/\ln 2$ — check every step of the random-order Bernoulli reduction, row information, global quadratic minorant, and matching witness!).
   - Check **Theorem 3** (exact non-asymptotic minimax frontier via inverse lower convex envelope) & **Theorems 4-5** (sharp zero-loss fast rate $R \le I/(n\ln 2)$ and $\beta=2$ golden-ratio fast rate $R \le 2T + I/[n\ln((1+\sqrt{5})/2)]$!).
   - Check **Theorem 6** ($120d$-nat improper evaluated-CMI VC learner via one-inclusion orientation) and whether the coupon-collector refutation of proper VC learners is rigorous.
2. **Part V-VI (Dales-Zelazko Algebraic & Banach Obstructions):**
   - Check **Theorem 7** (genuinely one-sided maximal ideal collapse $M^2 = M$), **Theorems 8-9** (noncommutative $\sum_{j=0}^{k-1} g^j$ and commutative $\binom{g+k-1}{g}$ sharp bounds), **Theorem 10** (Artinian semisimple-top formula), **Matrix exterior amplification** ($M_3(\Lambda^4)$, top 18, $\dim J^4 = 9$ defeating the 2-generator obstruction), **Theorem 11** (global radical bound), **Theorem 12** (commutative Banach proof via Baire category / automatic closedness), and **Theorem 13** (conditional noncommutative radical collapse).
3. **Code & Verification Integrity (`verify_cmi_dales_zelazko.py`):**
   - Check that every rational bound, logarithm/KL enclosure, hypercube/channel check, lookup table (`256` supersamples, gap `9/32`, `K2=7/3`), `255` one-inclusion graphs, and $M_3(\Lambda^4)$ algebra check is exact (`int`/`Fraction`), non-vacuous, and faithfully matches `REPORT.md`.
   - Flag any bare `assert`s (`-O` vulnerability — note line 5 guard!), missing edge cases, unproved lemma steps, or scope overclaims!

## Required Output Format
Begin line 1 with:
`VERDICT: PASS | P0: 0 | P1: 0 | P2: <k>` OR `VERDICT: PASS_WITH_FIXES | P0: 0 | P1: <j> | P2: <k>` OR `VERDICT: FAIL | P0: <m> | P1: <j> | P2: <k>`
- `P0` = false theorem, invalid proof core, or broken headline constant/witness.
- `P1` = omitted proof step, missing robustness check (e.g. bare `assert`s / `-O` failure), or gap that needs repair before publication.
- `P2` = minor exposition, scope clarification, or tightened edge case.
Provide exact file:line citations for every finding and supply concrete repairs for any P1.
