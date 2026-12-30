ALETHEIA-SCOPE: pure-lean

# Blinded Adversarial Pure-Mathematics Audit — Exact-Rational 3-Point SDP & Putinar/Schmüdgen SOS Spherical Code Certificates

## Audit Mandate

You are performing an independent, adversarial, zero-shared-code mathematical and software-integrity audit of a candidate research package claiming **18 exact-rational three-point Bachoc–Vallentin SDP + Putinar/Schmüdgen SOS upper-bound certificates** for spherical codes $A(d, s)$ ($d \in \{3, 4, 5, 6, 7, 8\}$), plus **11 infinite-degree Delsarte LP obstruction witnesses**.

- **Read-only blinded candidate snapshot:** `$HOME/.cache/aletheia-snaps/spherical_codes_blinded_r1/`
- **Your writable working directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spherical_codes_blinded_audit_r1/`
- **Required verdict file:** `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spherical_codes_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
- **Optional hardening patch (ONLY if defects found):** `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spherical_codes_blinded_audit_r1/candidate_hardening.patch`

---

## Six Mandatory Adversarial Audit Checks

### 1. First-Principles Mathematical Proof Audit (Zero Unchecked Steps)
Re-derive and stress-test EVERY mathematical claim in `REPORT.md` and `verify_spherical_codes.py` from scratch:
- **Gegenbauer & Bachoc–Vallentin Theorem 4.2 Normalization:** Verify the recurrence $(j+n-3)P_j^{(n)} = (2j+n-4)x P_{j-1}^{(n)} - (j-1)P_{j-2}^{(n)}$, the exact $S_k$ 3-point positive-semidefinite kernel construction with $X = t - uv$, $Y = (1-u^2)(1-v^2)$, $Q_k$, and permutation averaging $\mathcal{R}$.
- **Repeated-Vertex Accounting ($3H(x,x,1)$ and $H(1,1,1)$):** Verify by hand (and symbolically on explicit $M$-point codes!) that for ANY nonempty code $C \subset S^{d-1}$ of size $M$ with off-diagonal inner products in $[-1, s]$:
  $$U - M + \frac{1}{M}\sum_{i \neq j} f_2(t_{ij}) + \frac{1}{M}\sum_{i,j,k \text{ distinct}} f_3(t_{ij}, t_{ik}, t_{jk}) \ge 0,$$
  including every $k = 0$ and $k \ge 1$ term in $3H(x, x, 1)$, every $b_{11}, b_{12}, b_{22}$ term, and the $M = 1$ / $M = 2$ degenerate cases!
- **Polynomial SOS Identities in $\mathbb{Q}[u, v, t]$:** Verify that:
  - The Chebyshev tensor basis + orbit-sum implementation of $\mathcal{R}$ is exact and has no missing multiplicity / stabilizer bug!
  - The Markov–Lukács pair identity $-f_2 = z_r^T P[0] z_r + (s-x)(1+x) z_{r-1}^T P[1] z_{r-1}$ proves $f_2(x) \le 0$ on ALL of $[-1, s]$.
  - The triangle Putinar/Schmüdgen localizers $(1, \sum h_i, \sum_{i<j} h_i h_j, h_1 h_2 h_3, g)$ + symmetry-reduced bases (Modes 0, 1, 2) + elementary repair identity $|w| + w A B' C = \frac{|w|}{4}\sum_{\epsilon,\eta=\pm 1}(1+\epsilon A)(1+\eta B')(1+\epsilon\eta\operatorname{sgn}(w)C)$ + contact-style $(s-u)$ telescoping rigorously prove $f_3(u,v,t) \le 0$ on EVERY triple in $[-1, s]^3$ with $g(u,v,t) = 1 + 2uvt - u^2 - v^2 - t^2 \ge 0$!
- **Exact Matrix PSD Criterion (Bareiss / Fraction-Free $LDL^T$):** Audit the exact zero-pivot / singular-matrix handling (`p == 0` with nonzero row -> fail; wholly zero row/col discarded; retention of `p_previous` across zero rows; exact divisibility check). Could ANY non-PSD matrix slip past this exact-integer Bareiss algorithm? Test edge cases (singular PSD, indefinite with zero diagonal pivot, rank-deficient blocks, tiny negative eigenvalues)!
- **Infinite-Degree Delsarte LP Obstruction Proof:** Rigorously verify the monotone Gegenbauer energy inequality $E_{k+1} \le E_k$ for $E_k = b^2 + (a - xb)^2/(1-x^2)$ ($|x|<1$, $d \ge 3$) AND check that the outward integer-`isqrt` tail bound rigorously certifies $1 + \sum_i w_i P_k^{(d)}(x_i) \ge 0$ for ALL integers $k \ge 1$!

### 2. Zero-Shared-Code Independent Re-Verification
Write your OWN completely independent pure-stdlib Python script (`independent_audit_recheck.py` in your writable dir — **importing ZERO code from the candidate!**) that:
- Parses all `18` JSON certificates in `$HOME/.cache/aletheia-snaps/spherical_codes_blinded_r1/certificates/` directly using exact `int` / `fractions.Fraction` (ZERO floats!).
- Independently expands every polynomial into a DIFFERENT basis (e.g., direct rational monomials $u^a v^b t^c$ or independently implemented Chebyshev products) and checks exact coefficient-by-coefficient equality of $-f_2$ and $-f_3$ for ALL `18/18` certificates!
- Independently checks PSDness of EVERY matrix block in ALL `18/18` certificates using an independent exact rational $LDL^T$ / Sylvester pivot routine!
- Independently checks ALL `11/11` infinite-degree LP obstruction witnesses in `lp_obstructions.json`!
- Independently evaluates the exact candidate polynomials $f_2, f_3$ on explicit known spherical codes (icosahedron, 24-cell, $E_8$, rational stereographic codes in `charts.json`, plus adversarial boundary points $(s, s, s)$, $(-1, -1, 1)$, $(s, s, 2s^2-1)$, and near-degenerate Gram-zero triples $g = 0$) verifying zero sign violations and exact objective bounds!

### 3. Adversarial Code, Schema, & Mutation Audit
- Inspect `verify_spherical_codes.py`, `mutate_spherical_codes.py`, and `check_known_codes.py` line-by-line for:
  - Any float usage, `/` true division, bare `assert`s, non-stdlib imports, or silent exception swallowing.
  - Any schema loophole (e.g., asymmetric lower-triangle injection, missing blocks, malformed rational strings, duplicate JSON keys, skipped `patch` or `contact` checks, unverified objective formula).
  - Run the candidate's own scripts in 3x R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) from a temporary copy if needed (keeping the snapshot read-only) and test **additional** adversarial mutant certificates of your own invention (`>= 10` novel attack vectors beyond the candidate's 75 families)!

### 4. Brutally Honest Prior-Art & Novelty Audit (`N0` / `N1` / `N2` Calibration — CRITICAL!)
Critically audit `PRIOR_ART_SPHERICAL_CODES.md` and EVERY ONE of the **11 claimed `N2` bounds**:
- `s13`: $A(4, 27/100) \le 12$
- `s16`: $A(4, 9/25) \le 15$
- `s19`: $A(4, 81/200) \le 18$ (and $A(4, 2/5) \le 18$)
- `s21`: $A(4, 89/200) \le 20$
- `b4`: $A(4, 12/25) \le 22$
- `b5`: $A(5, 9/20) \le 35$
- `b52`: $A(5, 12/25) \le 40$
- `b6`: $A(6, 9/20) \le 59$
- `b62`: $A(6, 12/25) \le 70$
- `b7`: $A(7, 9/20) \le 97$
- `b72`: $A(7, 12/25) \le 118$

Check rigorously against the literature on 3-point SDP spherical-code bounds:
- Bachoc & Vallentin (2008, JAMS; 2009, *J. Combin. Theory Ser. A* / *Discrete Comput. Geom.* — "Semidefinite programming bounds for spherical codes" / "Optimality and uniqueness of the (4,10,1/6) spherical code" / tables for $\cos\theta = 0.45, 0.48$, etc.!),
- Mittelmann & Vallentin (2010), Musin (2008, 2014), Barg & Yu (2013), Cohn & Zhao (2014), de Laat, Oliveira & Vallentin (2014), Machado & de Oliveira Filho (2018), Sloane/Cohn tables (`spherical-codes.org`).
- **Key Questions:**
  1. Are ANY of the 11 claimed `N2` bounds ALREADY matched or beaten in published numerical/floating-point 3-point SDP tables (e.g., Bachoc–Vallentin 2009 Tables at $s = 0.45, 0.48$, or Mittelmann–Vallentin, or Barg–Yu, or Cohn–Zhao)?
  2. If a bound matches a published floating-point 3-point SDP integer bound (without strictly beating it), its honest tag is **`N1`** (first exact-rational zero-float machine-verified proof of a bound previously known only numerically — or `N0` if an exact proof was already published!), NOT `N2`!
  3. Conversely, if a bound genuinely beats every published upper bound (including numerical 3-point SDP tables at or near that $(d, s)$) — or if the prior-art search could not check a specific paper and thus requires `N2_provisional` vs `N1` — specify the exact recommended tag for EVERY SINGLE ONE of the `18` rows!
  4. Verify that NONE of the 18 upper bounds contradicts ANY known spherical code construction in Cohn's / Sloane's / Ericson–Zinoviev's tables!

### 5. Verdict Format
Write **`BLINDED_AUDIT_VERDICT.md`** starting with an explicit one-word/one-phrase verdict on Line 1:
- `VERDICT: PASS` (zero mathematical, code, or novelty-tagging defects)
- `VERDICT: PASS_WITH_FIXES` (soundness holds, but specific novelty downgrades, guard hardenings, or documentation fixes are required — enumerate `B1, B2, ...` clearly and supply `candidate_hardening.patch` if code/metadata fixes are needed)
- `VERDICT: FAIL` (soundness bug or falsified bound — give exact minimal counterexample!)

Include: exact mathematical derivation check results, your zero-shared-code recheck output + SHA-256 (`18/18` certs, `11/11` LP obstructions), novel mutation test results, row-by-row `18`-certificate novelty calibration table (`N0`/`N1`/`N2_provisional`/`N2`), and exact 3x R4 parity digests.
