# Wave 2 Cross-Portal Operator Braid W2-4 (Strictly Non-Claude H4): Lattice Dither, Sphere Isolation & Covering-Avoidance Transfer to SiliQuant / Incentre-Lattices / Point-Charges

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_lattice_dither_braid/`. Create the directory if needed.
Prior Turn-0 excavations on disk:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/REPORT.md`

## Mission (Aletheia Law 5 Stage A->B, SOP-22b Braiding, SOP-25 — ZERO Vocabulary Smuggling!)
Three independent December 2026 portals surfaced three crisp discrete-lattice / rounding / packing operators that intersect our `Moissanite-Labs/siliquant` (and `Weft` / `transverse-interp`), `Foundation-0/incentre-lattices`, and `Foundation-0/point-charges` repos. Run an exact-$\mathbb{Q}$ & empirical audit of ALL THREE transfers, explicitly testing BOTH genuine unlocks AND exact obstructions (kill clashes honestly!):

1. **OPH Fair-Coin Spare Allocation <-> Schuchman Dithered Quantization (`Moissanite-Labs/siliquant`):**
   - Locate OPH's exact fair-coin spare-allocation code/proof and its `0.003`-nat entropy ceiling inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo/`.
   - Derive the exact mathematical equivalence (or gap!) between OPH's fair-coin gate and classical **Schuchman's Theorem** (characteristic-function condition $\Phi_d(2\pi k/\Delta) = 0$ for all $k \neq 0$ ensuring quantization error independence from input).
   - Test on OPH's actual settled records AND synthetic correlated-noise / heavy-tailed activation distributions (matching low-bit LLM quantization regimes in `SiliQuant`, e.g., 2-bit / 3-bit / 4-bit block-quantized weights & activations — CPU exact/numpy test in `python3 -I -B`, zero GPU needed!):
     * Does OPH's `0.003`-nat bound hold under correlated inputs, or does it break (and at what exact correlation threshold)?
     * Does Schuchman-optimal subtractive vs non-subtractive triangular (TPDF) / uniform (RPDF) dither yield a strictly better exact error-decorrelation certificate for `SiliQuant` (`H_a = H + a I` / covering-radius rounding)?

2. **Hexagon Lemma 4.1 (Sphere Isolation, Norm Gap >= 2) + Lemma 6.1 (Common Weights $\sum c_j a_j(z) = 1$) <-> `incentre-lattices` / `point-charges` / `SiliQuant`:**
   - Read exact statements of Lemma 4.1, Lemma 6.1, and Example 6.2 (`c_66 = 1/3`) from `portal_hexagon_2612_02490/REPORT.md` / `raw_paper.txt`.
   - Test our Turn-0 obstruction diagnosis: Example 6.2 has $p$-divisible denominators ($1/3$), obstructing exact dyadic ($2^{-k}$) hardware realization.
   - **Key question:** Over binary/dyadic lattices ($D_n, E_8, \Lambda_{24}$, or low-dim quantization blocks $d \in \{2, 4, 8\}$), do dyadic-only ($c_j \in \mathbb{Z}[1/2]$) common-weight identities exist, OR is there a clean **exact arithmetic obstruction theorem** ($3 \mid \det$ / modular-form / theta-series congruence forcing odd primes in denominators)? Prove or disprove in exact $\mathbb{Q}$ (`fractions.Fraction`)!

3. **Three-Way Bare-Operator Braid Check (`SOP-22b`):**
   - Check `Moissanite-Labs/siliquant` and `Foundation-0/{incentre-lattices,point-charges}` (via local checkouts if in `[REDACTED_SECRET:unix_home_path]/Projects/` or read-only `gh pr list` / `gh api` per SOP-9) to verify exact operator alignment with:
     (a) Erdős #361's forbidden-target additive-monoid avoidance polytope ($V_G(\nu; d)$) vs codebook packing avoiding a single catastrophic zero/overflow codeword,
     (b) OPH's Schuchman dither ceiling, and
     (c) Hexagon's sphere-isolation / common-weight identities.
   - Kill any transfer that collapses to surface analogy; promote ONLY transfers that pass an exact-$\mathbb{Q}$ calculation + matched null!

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_lattice_dither_braid/verify_lattice_dither_braid.py` (3x R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_lattice_dither_braid/REPORT.md` (verbatim equations, exact theorems/obstructions, matched-null comparison tables, and concrete PR candidates for `siliquant` / `incentre-lattices` / `point-charges` / upstream OPH)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_lattice_dither_braid/FINDINGS.md` (**strictly <=35 lines**: crisp PASS/OBSTRUCTED/KILLED verdict on each of the 3 transfers, verbatim exact equations, verification receipt, and top actionable PR target)

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
