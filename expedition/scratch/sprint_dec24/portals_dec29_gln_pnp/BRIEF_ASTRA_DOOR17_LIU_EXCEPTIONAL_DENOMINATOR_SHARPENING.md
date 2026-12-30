# Door 17 — Prime-by-Prime Sharpness Audit & Denominator Elimination for Jihao Liu `arXiv:2612.0205`'s Exceptional-Group Langlands $e(G_2), e(F_4), e(E_6), e(E_7), e(E_8)$

**Scope:** Pure frontier mathematics (`gpt-6.3-astra xhigh`, ZERO Lean — Lean pool is held by other workers; ZERO GPU; stdlib Python + `fractions.Fraction` / exact integer prime factorizations, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical).

## Grounding Inputs (Read-Only, Bounded Slices — Zero Clones)
- Jihao Liu `arXiv:2612.0205` local PDF/extracted text (check where Door 12 read it — look in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/` and `door12_liu_exceptional_sheaf_audit/`!).
- Door 12 report & oracle (just certified `O1, O2, O3 = PROVED_IN_PAPER` and independently reproduced $e(G_2) = 2^{28}\cdot 3^7\cdot 5^4\cdot 7\cdot 11 = 28{,}252{,}663{,}971{,}840{,}000$):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door12_liu_exceptional_sheaf_audit/DOOR12_LIU_2612_0205_SHEAF_AUDIT_REPORT.md`
  - All scripts inside `door12_liu_exceptional_sheaf_audit/`

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door17_liu_exceptional_denominators/`

## The High-Impact Frontier Question
In Liu `arXiv:2612.0205`, Theorem 10.13 / Corollary 10.14 / Main Theorem yields an explicit integer denominator $e(G)$ (for $G = G_2$, $e(G_2) = 2^{28}\cdot 3^7\cdot 5^4\cdot 7\cdot 11$) such that every prime $p \mid e(G)$ is **excluded** (or inverted in the coefficient ring / trace-formula denominator).
Yet the classical bad/torsion primes of $G_2$ are ONLY `{2, 3}` (since $|W(G_2)| = 12 = 2^2\cdot 3$ and Coxeter number $h(G_2) = 6$), while $e(G_2)$ carries primes **`5`, `7`, and `11`** — and huge powers `2^28, 3^7, 5^4`!

**Can we trace EVERY SINGLE prime factor and exponent entering $e(G)$ in Liu `arXiv:2612.0205` across ALL five exceptional groups ($G_2, F_4, E_6, E_7, E_8$), separate GENUINE structural/obstruction primes from COARSE/ARTIFACT primes, and prove a strictly sharper denominator $e_{\text{sharp}}(G) \mid e(G)$ that eliminates excluded primes (e.g., `p=11`, `p=7`, or `p=5` for $G_2$, and newly unlocked primes for $F_4, E_6, E_7, E_8$)?**

## Exact Required Work (Adversarial Law-3/4/5 Rigor — Zero Hand-Waving, Honest Obstructions!)

### Step 1 — Exact Line-by-Line Extraction of $e(G)$ for ALL 5 Exceptional Groups ($G_2, F_4, E_6, E_7, E_8$)
1. Read EVERY definition, lemma, and table in `2612.0205` where $e(G)$, $c(G)$, $N(G)$, or any rational-to-integral denominator / Weyl / Steinberg / invariant-polynomial / Schubert / Hecke / excursion-operator constant is defined!
2. Compute the EXACT prime factorization of Liu's published/implied $e(G)$ for **ALL FIVE** exceptional simple groups:
   - $G_2$ (confirming Door 12's $2^{28}\cdot 3^7\cdot 5^4\cdot 7\cdot 11$),
   - $F_4$,
   - $E_6$,
   - $E_7$,
   - $E_8$!
   (Verify every intermediate factor with an exact integer Python oracle — ZERO floating-point approximations, exact `math.gcd` / `math.lcm` / prime-factor tables!)

### Step 2 — Prime-by-Prime Provenance & Necessity Audit (SOP-27 Recursive "Why?" Peel on EVERY Prime!)
For EACH factor entering $e(G)$ (starting with `5`, `7`, `11` and the exponents `28, 7, 4` in $G_2$, then scaling to $F_4, E_6, E_7, E_8$):
1. Trace **the exact lemma & equation number in `2612.0205`** where that prime enters!
2. Classify each prime-power factor cleanly into one of three verified classes:
   - **`ELIMINABLE_BY_TIGHTENING`**: enters ONLY because of a coarse bound (e.g. using a factorial / product instead of an LCM, using an ambient $\mathrm{GL}_n$ / $\mathrm{SO}_n$ representation bound instead of the intrinsic $G$-invariant degree, using a loose Vandermonde/Lagrange interpolation denominator instead of the exact Newton/Chevalley-Steinberg discriminant, or repeating a denominator across steps that only needs to be inverted once!).
   - **`REDUCIBLE_BY_METHOD_SWAP`**: forced by Liu's chosen auxiliary representation or excursion polynomial, but eliminated by an explicit alternate representation / basis / exact integral identity that we construct and verify!
   - **`STRUCTURALLY_FORCED_OBSTRUCTION`**: genuinely forced by the geometry/representation theory of $G$ (e.g., torsion primes of $G$, $|W(G)|$, bad primes of $G$, Frobenius eigenvalues / Lafforgue excursion trace obstruction, or characteristic-$p$ non-semisimplicity of the relevant tilting/representation modules — prove the exact minimal obstruction!).

### Step 3 — Construct & Certify the Sharpest Possible $e_{\text{sharp}}(G)$ (With Exact Rational Proofs!)
1. For EVERY `ELIMINABLE_BY_TIGHTENING` or `REDUCIBLE_BY_METHOD_SWAP` factor, prove the exact tightened replacement lemma (with explicit exact-$\mathbb{Q}$ / integer verification on $G_2$ — and $F_4, E_6, E_7, E_8$ where exact Weyl/root-system calculations run cleanly in Python!) and check whether ANY **entire excluded prime** (such as `p = 11`, `p = 7`, or `p = 5` for $G_2$, or higher primes for $F_4..E_8$) drops completely out of the radical $\operatorname{rad}(e_{\text{sharp}}(G))$!
2. **Radical vs. Exponent Accounting:** Report BOTH:
   - **Newly unlocked primes:** $\operatorname{Prime}(e(G)) \setminus \operatorname{Prime}(e_{\text{sharp}}(G))$ (the headline mathematical payoff — brand-new characteristics where exceptional-group Langlands holds!).
   - **Exponent / magnitude sharpening:** exact ratio $e(G) / e_{\text{sharp}}(G)$ (for every group $G_2, F_4, E_6, E_7, E_8$).
   - **Honest Null Case:** If a prime like `11` or `7` for $G_2$ turns out to be genuinely forced by an unbreakable geometric obstruction (e.g., Coxeter/Kostant/regular-unipotent order or an unavoidable representation dimension/discriminant), **report that obstruction honestly with zero bluffing!**
3. Also check if our **Door 8A** sharp complementary-saturation inequality or **Door 9/14** intrinsic $G_2$ 3-form $\varphi$ (stabilizer over $\mathbb{Z}[1/2]$ or $\mathbb{Z}[1/6]$ vs ambient $\mathrm{SO}_7$ / $\mathrm{GL}_7$!) plays a genuine Law-5 non-smuggled role in eliminating ambient-embedding primes — or state cleanly if it does not!

## Verification & Deliverables
1. `verify_door17_exceptional_denominators.py` (stdlib Python, exact `int` / `fractions.Fraction` only, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`, plus `verify.sh` with AST lint).
2. `DOOR17_LIU_EXCEPTIONAL_DENOMINATORS_REPORT.md` containing:
   - Crisp top table comparing $e_{\text{Liu}}(G)$ vs. $e_{\text{sharp}}(G)$, exact prime sets, newly unlocked primes, and sharpening ratio for ALL FIVE exceptional groups ($G_2, F_4, E_6, E_7, E_8$).
   - Exact lemma-by-lemma provenance of every prime factor in $e(G_2)$ (`2^28, 3^7, 5^4, 7, 11`) and $F_4..E_8$.
   - Complete proof of every tightening lemma + honest obstruction proofs for every unremovable prime.
   - R4 3/3 receipt + SHA-256 digests + honest scope/limits section.
   - Final line: `# VERDICT: DOOR17_EXCEPTIONAL_DENOMINATORS_SHARPENED` (or `# VERDICT: DOOR17_DENOMINATORS_SHARP_OR_OBSTRUCTED` if zero primes drop!).
