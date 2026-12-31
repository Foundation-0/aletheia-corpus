# Independent Blinded Technical Review: Spin(3) Polynomial Irreps, Chirality Invariants, and F2 CSS Homology

You are performing a rigorous, independent, blinded mathematical and software-verification audit of a read-only pure-mathematics bundle in your current working directory (`.`).

**Output File (REQUIRED):** Write your complete verdict report to:
`../spin3_homology_audit_verdict.md`

**Strict Rules:**
- **CPU ONLY.** Keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
- **Do NOT modify any file inside the read-only snapshot.** Run any perturbation or reseal experiments strictly on temporary copies under `/tmp/audit_spin3_hom/` and **delete `/tmp/audit_spin3_hom/` completely** before writing your verdict.
- **Zero shared code for independent mathematical verification.** Re-derive and verify every core theorem (Theorems 1 through 15) from scratch using pure Python (`int`, `fractions.Fraction`, exact polynomial / $\mathbb{F}_2$ linear algebra) without importing any module from the bundle.
- **Line 1 of `../spin3_homology_audit_verdict.md` MUST follow the exact format:**
  `VERDICT: <PASS | PASS_WITH_FIXES | FAIL> | P0:<int> | P1:<int> | P2:<int>`

## Audit Checklist

1. **Custody & Replay Integrity:**
   - Run `sha256sum -c SHA256SUMS.txt` and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`.
   - Confirm `7/7 SHA OK`, `PYCACHE=0`, zero bare `assert`s, zero float/complex literals or runtime floats in exact arithmetic, and zero personal account names / host paths / non-public identifiers across ALL 7 shipped files (including `.py` scripts).

2. **Independent Mathematical Audit (Zero Shared Code, Theorems 1–15):**
   - **Pillar 1 (`Spin(3) -> SO(3)` Wigner `D^l(q)`):**
     - Independently verify Theorems 1–3: polynomial form of degree `2l` on `R^4`, existence of a rational basis with NO square roots in which `D^l(q)^T D^l(q) = |q|^(4l) I` in `Q[w,x,y,z]` (check written all-`l` proof + explicit recomputation for `l = 0, 1, 2, 3, 4`!), AND the uniform Jacobian frame identity `sum |partial D^l|^2 = 4l(2l+1) |q|^(4l-2) I` (check written proof + exact symbolic/rational check!).
     - Independently verify Theorem 4 (exact order-1 pole of the angle derivative at `R = I`, plus honesty of the distinction that `D^l(R)` itself is already polynomial in `R`).
     - Independently verify Theorem 5 & 5(c): coupling equivariance on `R^4` with factor `|q|^(2(l1+l2-L))`, Racah cross-check, and the square-class norm invariant (confirming `12` of `65` triples are rational isometries!).
   - **Pillar 2 (`SO(3)` vs `O(3)` Chirality Invariants):**
     - Independently verify Theorems 6–9: parity annihilation under `O(3)` averaging, vanishing of repeated-degree single-channel / single-shell contractions and `(2,3,4)` as the minimal distinct odd triple, the ladder `(1,1,1), (1,2,2), (2,2,3), (2,3,4), (3,4,6)`, and the disphenoid order-3 (degree 4) vs order-4 (degree 3) trade-off.
     - **Highest-stakes Pillar 2 claim (Theorem 10):** Independently verify both the written proof AND exact-`Q` polynomial basis calculations showing that the least degree of a permutation-invariant `SO(3)`-invariant chirality-detecting pseudoscalar polynomial is **`7`** (and **`9`** if also translation-invariant), and that both bounds are attained at **`n = 4`** points! Try actively to construct a lower-degree counterexample (degree 5 or 6 without translation invariance; degree 7 or 8 with translation invariance)!
     - Independently verify Theorem 11 (written proof via spherical designs + explicit `B = 2` witness that no finite band limit detects all chiral clouds).
   - **Pillar 3 (`F_2` Surface & Color CSS Homology):**
     - Independently rebuild the `d = 3, 5, 7` surface codes, triangular color codes, and `k = 2` toric control from scratch over `F_2`, verifying Theorem 12 (two-sided homological equivalence certificates & ranks), Theorem 13 (color-code restriction is a chain map inducing an isomorphism on `H_1`), Theorem 14 (exact sequences coupling two or three restricted codes), and **Theorem 15** (restriction does NOT preserve code distance: verify the explicit weight-1 nontrivial cycle for `d = 3, 5, 7`!).

3. **Software, Verifier & Resealing Audit (on temp copies under `/tmp/audit_spin3_hom/`):**
   - Inspect `verify_spin3_homology.py`, `mutate_spin3_homology.py`, and `run_r4.py` for hardcoded constants, vacuous/tautological checks, silent exception handling, or skipped checks in mutation routing.
   - Test **fresh perturbations NOT in `mutate_spin3_homology.py`** on disposable copies:
     a) Single prose edits in `MANUSCRIPT.md` / `STUDY_REPORT.md` (changing `7` -> `5`, `9` -> `7`, `4l(2l+1)` -> `4l(2l+2)`, `12` -> `13`, `weight-1` -> `weight-3`) BOTH under `--check` AND under a fresh `--write` reseal!
     b) Source-code edits inside `verify_spin3_homology.py` (altering formulas, ranks, or degree bounds) BOTH under `--check` AND under a fresh `--write` reseal!
     c) Certificate JSON edits (`spin3_chirality_homology_certificates.json`).

4. **Honesty, Scope & Clean-Room Hygiene:**
   - Verify novelty tags (`N0` vs `N1_prov`, zero overclaimed `N2_prov`), clear disclosure of limits (all-`l` written proof vs `l <= 4` explicit checks; `d = 7` sampling vs exact ranks; `B = 2` vs general spherical designs), and complete absence of copied upstream code or leaked identifiers.

Delete `/tmp/audit_spin3_hom/` before writing `../spin3_homology_audit_verdict.md`.
