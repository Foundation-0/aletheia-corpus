ALETHEIA-SCOPE: pure-lean

# Independent Blinded Mathematical & Soundness Audit: Exact-Rational Flag-Algebra Certificates for Small Tournaments

## Scope & Mandate
You are performing a rigorous, independent, zero-shared-code mathematical and software-soundness audit of a candidate exact-rational Razborov flag-algebra certificate package stored read-only at:

`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/flag_algebras_blinded_r1/`

Write ALL your outputs, independent verification code, test logs, optional hardening patch, and final verdict inside your working directory:

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/flag_algebras_blinded_audit_r1/`

Do NOT modify any file inside the read-only snapshot directory. First verify snapshot integrity via `(cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/flag_algebras_blinded_r1 && sha256sum -c SHA256SUMS)`.

## Audit Pillars (All 4 Required)

### 1. Soundness & Boundary-Condition Audit of the Candidate Verifiers
Inspect `verify_flag_algebras.py`, `mutate_flag_algebras.py`, and `CANDIDATE_REPORT.md` line by line for any mathematical, algebraic, or parsing weakness:
- **Exact arithmetic & AST hygiene:** Check for any floating-point leakage, true division `/`, bare `assert`s, implicit `bool`-as-`int` acceptance (`isinstance(x, int) and not isinstance(x, bool)`), integer overflow / bit-packing bounds, or silent rounding.
- **Strict JSON / schema validation:** Check duplicate JSON keys (`object_pairs_hook`), unknown/extra keys, negative or zero denominators, out-of-range vertex indices, duplicate edges/arcs, asymmetric matrices, missing $N$-vertex models, bad canonicalization, and target-pattern mismatches.
- **Mathematical soundness of the flag-algebra identity:** Verify from first principles that:
  1. The candidate's orbit-stabilizer enumeration covers ALL non-isomorphic admissible unlabeled $N$-vertex models ($\sum_M N!/|\mathrm{Aut}(M)| = 2^{\binom{N}{2}}$ for tournaments, etc.) with zero omissions or duplicates.
  2. Every flag averaging product $\llbracket F_a \cdot F_b \rrbracket_M$ is computed with exact combinatorial normalization (ordered vs unordered root embeddings, disjoint extension subsets, exact denominator $(N-t)!/\dots$ or binomial factors) so that $\sum_\sigma \langle Q_\sigma, \llbracket \mathbf{v}_\sigma \mathbf{v}_\sigma^\top \rrbracket_M \rangle \ge 0$ genuinely holds in the Razborov flag algebra (up to $o(1)$ as host order $n \to \infty$) for every PSD $Q_\sigma \succeq 0$.
  3. The exact rational PSD check (LDL^T / Sylvester / Gram factorization) cannot accept an indefinite matrix (including zero-diagonal with nonzero off-diagonal, rank-deficient blocks, or sign bugs).
  4. **Crucially for Theorem 1 ($I(G_3) = 7/64$ + quantitative stability & carousel uniqueness):** Audit the exact definition of the 7-vertex pivot tournament $G_3$ against Sikora–Kuc (`arXiv:2612.14000v3`, §5.5), verify that ALL 10 tight models of order 7 are precisely the 10 locally transitive 7-tournaments, audit the quantitative stability inequality (`rank-one weight = 1/1000`, `diamond penalty = 1/125`) and the exact invocation of Coregliano's characterization (Lemma 3.2 of `arXiv:1503.04124v2`) for uniqueness of the carousel limit, AND audit the explicit lower-bound witnesses ($L = 7/64$ for $G_3$, $5/817$ for $P_7$ and `other7`, $L_5, L_7, L_S, L_T, L_D$).
- Write a dedicated boundary-condition test script `check_boundaries.py` exercising edge cases (indefinite PSD perturbation, zero-diagonal nonzero off-diagonal, duplicate JSON keys, bool indices, missing model, tightened $U - \epsilon$, asymmetric matrix, swapped orientation, corrupted lower bound witness, etc.) against the candidate verifier and record exact pass/fail behavior for every test.

### 2. Zero-Shared-Code Independent Recheck (`independent_flag_algebras_recheck.py`)
Write a completely standalone, pure-Python-stdlib (`int`, `fractions.Fraction`, `json`, `itertools`, `math`) verifier `independent_flag_algebras_recheck.py` from first principles — importing ZERO code from the candidate scripts:
- Independently enumerate canonical unlabeled $N$-vertex models directly from raw adjacency matrices / arc lists (confirming exact orbit-stabilizer sums: `456` unlabeled 7-tournaments summing to `2,097,152` labeled 7-tournaments, etc.).
- Independently parse the raw JSON certificates in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/flag_algebras_blinded_r1/certificates/*.json` (all 12 certificates: `G3`, `E7`, `P7`, `other7`, `E5`, `sandwich`, `twotop`, `cone`, `Reg7`, `C3`, `Mantel`, `two_triples`).
- Independently compute every target density $d_H(M)$, every typed-flag multiplication averaging matrix $\llbracket F_a \cdot F_b \rrbracket_M$, exact rational PSD check of every block $Q_\sigma$ directly in `Fraction` / exact integers, exact non-negativity of every model slack $U - d_H(M) - \sum_\sigma \langle Q_\sigma, \llbracket \mathbf{v}_\sigma \mathbf{v}_\sigma^\top \rrbracket_M \rangle \ge 0$, exact count of tight models (especially verifying `tight=10` for `G3` and that those 10 are precisely the locally transitive 7-tournaments!), AND exact verification of the `G3` stability certificate (`rank-one weight = 1/1000`, `diamond penalty = 1/125`) and every explicit lower-bound witness $L \le U$.
- Run `independent_flag_algebras_recheck.py` under all three strict Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout and empty stderr (`3x R4` parity).

### 3. Independent Literature & Novelty-Tag Audit (`N0` / `N1` / `N2`)
Audit `PRIOR_ART_FLAG_ALGEBRAS.md` and `CANDIDATE_REPORT.md` rigorously:
- Independently check the cited papers/preprints (`Sikora–Kuc` `arXiv:2612.14000v3/v4`, `Schubr` Zenodo `25640335`, `Besevic` `2612.01058v1`, `AFTD OP-3410`, `BLPP` `arXiv:2103.07047v2`, `Coregliano` `arXiv:1503.04124v2`, `Coregliano–Razborov` `arXiv:1501.04074`, `Falgas-Ravry–Vaughan` `arXiv:1201.4326`), verifying:
  1. Exact definition of $G_3$ in Sikora–Kuc §5.5 (orientation convention, vertex count, symmetry, carousel density $7/64$).
  2. Exact comparison formulas ($7/32$ rooting bound, $C_m = \frac{m!}{(2m)^m}(e^m - e^{-m} - 2m)$ from SK eq. (11), $1.5668/16$ in SK Appendix B, Cauchy bound $I(P_7) \le I(P_7 - v)/7 = 120/19607$, regular-set $1/64$ bound).
  3. Whether any stronger published/preprint bound exists as of 30 Dec 2026 that would downgrade any of the `4× N2` (`G3`, `E7`, `P7`, `other7`) or `1× N1` (`E5`) claims to `N0`.
  4. Verify all exact `Fraction` inequality comparisons and rounded-up 9-decimal upper bounds independently!

### 4. Structured Verdict & Optional Hardening Patch
- If you discover ANY soundness bug, missing guard, mathematical gap (e.g. in the stability/uniqueness proof or lower-bound witness verification), documentation error, or novelty-tag overclaim (`F1`, `F2`, ...), document every finding precisely with a minimal concrete reproduction AND produce a clean unified diff `candidate_hardening.patch` (applicable cleanly with `patch -p1` to a writable copy of the candidate files).
- Write `BLINDED_AUDIT_VERDICT.md` in your working directory containing:
  1. **Executive Verdict:** `PASS`, `PASS_WITH_FIXES`, or `FAIL` (with exact finding count `F1..Fk`).
  2. **Snapshot Integrity & Independent Recheck Summary:** Exact `12/12` table of `(certificate, exact L, exact U, tight models, independent verdict, candidate match)` + `G3` stability & uniqueness audit + `3x R4` SHA-256 digests.
  3. **Verifier Soundness & Boundary Audit Table:** Every edge case tested in `check_boundaries.py` and every finding `F1..Fk` (severity, line reference, minimal failing input, fix).
  4. **Literature & Novelty-Tag Audit Table:** Per-target verification of every `N2` / `N1` / `N0` tag and exact comparison inequalities.
  5. **Patch Verification (if `PASS_WITH_FIXES`):** Confirmation that applying `candidate_hardening.patch` to a temporary copy passes all `12/12` certificates, all boundary tests, and `3x R4`.

## Strict Rules
- Pure CPU, pure mathematical/software verification (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).
- Zero bare `assert`s, zero floating-point arithmetic in `independent_flag_algebras_recheck.py`.
- Delete any temporary scratch copies before exit; leave your working directory clean with `BLINDED_AUDIT_VERDICT.md`, `independent_flag_algebras_recheck.py`, `check_boundaries.py`, verification logs, and (if applicable) `candidate_hardening.patch`.
